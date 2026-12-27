import Maths.Reaction.IntermittentBrouwer.UnitCube
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Brouwer's theorem for a compact convex concentration set

The cubical theorem in the imported modules is adapted from harfe's MIT-licensed
formalization of Kuhn's cubical Sperner argument. Here we reduce even a
lower-dimensional compact convex set to the cube by nearest-point projection.
-/

namespace Maths.Reaction

open Set
open scoped BigOperators

namespace IntermittentBrouwer

variable {d : ℕ}

private noncomputable def sqDist (x y : Fin d → ℝ) := ∑ i, (x i - y i)^2

/-- Strict convexity of squared Euclidean distance gives uniqueness of
the minimizer over a convex set. The ambient norm on functions is the sup norm. -/
private theorem nearest_unique {K : Set (Fin d → ℝ)} (hcv : Convex ℝ K)
    {x y z : Fin d → ℝ} (hy : y ∈ K) (hz : z ∈ K)
    (hmin : ∀ w ∈ K, sqDist x y ≤ sqDist x w)
    (hle : sqDist x z ≤ sqDist x y) : y = z := by
  let m := (1/2 : ℝ) • y + (1/2 : ℝ) • z
  have hm : m ∈ K := hcv hy hz (by norm_num) (by norm_num) (by norm_num)
  have hmid : 4 * sqDist x m + sqDist y z = 2 * sqDist x y + 2 * sqDist x z := by
    simp only [sqDist, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hzero : sqDist y z ≤ 0 := by linarith [hmin m hm]
  funext i
  have hsq : (y i - z i)^2 ≤ sqDist y z :=
    Finset.single_le_sum (fun j _ => sq_nonneg (y j - z j)) (Finset.mem_univ i)
  nlinarith

/-- The nearest-point projection has a closed graph and compact range. -/
private theorem projection {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hcv : Convex ℝ K) (hne : K.Nonempty) :
    ∃ p : (Fin d → ℝ) → K, Continuous p ∧ ∀ x ∈ K, (p x).val = x := by
  have hex (x : Fin d → ℝ) : ∃ y : K, ∀ w ∈ K, sqDist x y ≤ sqDist x w := by
    have hcont : Continuous (sqDist x) := by unfold sqDist; fun_prop
    obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
    exact ⟨⟨y, hy⟩, fun w hw => hmin hw⟩
  choose p hp using hex
  refine ⟨p, ?_, ?_⟩
  · let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    apply continuous_of_isClosed_graph
    have heq : Function.graph p =
        ⋂ w : K, {q : (Fin d → ℝ) × K | sqDist q.1 q.2 ≤ sqDist q.1 w} := by
      ext ⟨x, y⟩
      rw [Function.mem_graph, mem_iInter]
      constructor
      · rintro rfl w
        exact hp x w w.property
      · intro h
        exact Subtype.ext (nearest_unique hcv (p x).property y.property (hp x) (h (p x)))
    rw [heq]
    apply isClosed_iInter
    intro w
    apply isClosed_le
    · apply continuous_finsetSum
      intro i _
      exact (((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).pow 2
    · apply continuous_finsetSum
      intro i _
      exact (((continuous_apply i).comp continuous_fst).sub continuous_const).pow 2
  · intro x hx
    apply nearest_unique hcv (p x).property hx (hp x)
    simp only [sqDist, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end IntermittentBrouwer

open IntermittentBrouwer

/-- Brouwer's fixed-point theorem for continuous self-maps of nonempty
compact convex sets. Only continuity on the given set is required. -/
theorem intermittent_brouwer {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hcv : Convex ℝ K) (hne : K.Nonempty)
    {f : (Fin d → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K) (hm : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  obtain ⟨p, hp, hfix⟩ := projection hK hcv hne
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := max 1 B
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let encode (x : Fin d → ℝ) := fun i => (x i + R) / (2 * R)
  let decode (y : @unit_cube d) := fun i => 2 * R * y.val i - R
  have hin (x : Fin d → ℝ) (hx : x ∈ K) : encode x ∈ unit_cube := by
    have hb (i : Fin d) : |x i| ≤ R :=
      (norm_le_pi_norm x i).trans ((hB x hx).trans (le_max_right _ _))
    constructor
    · intro i
      exact div_nonneg (by linarith [(abs_le.mp (hb i)).1]) (by positivity)
    · intro i
      exact (div_le_one (by positivity : 0 < 2 * R)).mpr (by linarith [(abs_le.mp (hb i)).2])
  have hdecode : Continuous decode := by
    apply continuous_pi
    intro i
    exact (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).sub
      continuous_const
  have hencode : Continuous encode := by unfold encode; fun_prop
  let g := fun y => f (p (decode y))
  have hg (y : @unit_cube d) : g y ∈ K := hm (p (decode y)).property
  have hgc : Continuous g := hf.comp_continuous
    (continuous_subtype_val.comp (hp.comp hdecode)) (fun y => (p (decode y)).property)
  let F : C(@unit_cube d, @unit_cube d) :=
    ⟨fun y => ⟨encode (g y), hin _ (hg y)⟩, (hencode.comp hgc).subtype_mk _⟩
  obtain ⟨y, hy⟩ := fixed_point_unit_cube F
  have hxy : decode y = g y := by
    calc
      decode y = decode (F y) := congrArg decode hy.symm
      _ = g y := by
        funext i
        change 2 * R * ((g y i + R) / (2 * R)) - R = g y i
        rw [mul_div_cancel₀ _ (by positivity : 2 * R ≠ 0), add_sub_cancel_right]
  have hx : decode y ∈ K := hxy.symm ▸ hg y
  refine ⟨decode y, hx, ?_⟩
  calc
    f (decode y) = f (p (decode y)) := congrArg f (hfix _ hx).symm
    _ = decode y := hxy.symm

end Maths.Reaction
