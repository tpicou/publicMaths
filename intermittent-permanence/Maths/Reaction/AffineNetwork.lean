import Maths.Reaction.Endotactic
import OAI.Analysis.MassAction.AffineExistence
import OAI.Analysis.MassAction.UniformAffineData
import OAI.Analysis.MassAction.NetworkBarrier
import OAI.Analysis.MassAction.ReciprocalBox

namespace Maths.Reaction

open Set Filter
open scoped BigOperators Topology
open OAI.Problem326 (dot)

/-- Raw affine data valid at every sufficiently small scale. These fields
describe activity and monomial order only; no trapping, compactness,
invariance, or absorption assertion is assumed. -/
structure NetworkAffineData {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (lo hi : Fin m → ℝ) (c : Fin d → ℝ) where
  n : ℕ
  n_pos : 0 < n
  slope : Fin n → Fin d → ℝ
  offset : Fin n → ℝ → ℝ
  H : ℝ
  H_pos : 0 < H
  H_le_one : H ≤ 1
  h₀ : ℝ
  h₀_pos : 0 < h₀
  h₀_lt_one : h₀ < 1
  reference_pos : ∀ i, 0 < c i
  reference_small : ∀ h, 0 < h → h ≤ h₀ → ∀ i, |Real.log (c i)/Real.log h| < H
  projected_gap : ∀ h, 0 < h → h ≤ h₀ → ∀ j,
    ProjectedGap lo hi (projectedEdge source target (slope j)) (h^H)
  activity : ∀ h, 0 < h → h ≤ h₀ → ∀ p : Fin d → ℝ,
    (∀ i, |p i| ≤ 1) → ∀ j : Fin n,
    OAI.Problem326.AffineActive slope (fun j => offset j h) (fun i => h^p i) j →
      (∀ i, slope j i ≠ 0 → H < |p i|) ∧
      (slope j = 0 → ∀ i, |p i| < 1/2) ∧
      (∀ e f,
        dot (slope j) (fun i => (source e i : ℝ)) <
        dot (slope j) (fun i => (source f i : ℝ)) →
        (∏ i, (h^p i)^source f i) ≤ h^H*(∏ i, (h^p i)^source e i))

/-- The arbitrary-tolerance affine construction is imported as proved Lean
code. A single positive cutoff works at every smaller scale and throughout
the positive rate box. There is no unproved affine-certificate hypothesis. -/
theorem exists_networkAffineData {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ)
    (hlo : ∀ e, 0 < lo e) (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) :
    Nonempty (NetworkAffineData source target lo hi c) := by
  classical
  let D : Finset (Fin d → ℝ) :=
    (Finset.univ.image OAI.Problem326.BarrierConstruction.coordinateDirection) ∪
    ((Finset.univ.product Finset.univ).image (fun ef : Fin m × Fin m =>
      OAI.Problem326.BarrierConstruction.complexDifference (source ef.1) (source ef.2)))
  obtain ⟨E, hE, hcontrol⟩ := OAI.Problem326.exists_sign_tolerance_function D
  obtain ⟨C⟩ := OAI.Problem326.Affine.exists_fullCertificate d (-1) 1 E
    (by norm_num) (fun r _ => (hE r).1)
  obtain ⟨n, hn, r, b, a, ha, happ⟩ := C.uniform_affine_data (fun r => (hE r).1)
  obtain ⟨H, hH, hHone, hHgap⟩ :=
    OAI.Problem326.exists_uniform_dot_gap (Finset.univ.image r) D
  have hcoords : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, |Real.log (c i)/Real.log h| < H := by
    apply Filter.eventually_all.mpr
    intro i
    have ht : Tendsto (fun h : ℝ => |Real.log (c i)/Real.log h|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (OAI.Problem326.tendsto_log_coordinate_div_log (c i)).abs
    exact ht.eventually_lt_const hH
  -- The finitely many slope directions are now fixed. Choose the cutoff
  -- small enough for their weighted margins simultaneously.
  have hrates : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j,
      ProjectedGap lo hi (projectedEdge source target (r j)) (h^H) :=
    Filter.eventually_all.mpr fun _ => eventually_projectedGap lo hi _ hlo hH
  have hall : ∀ᶠ h : ℝ in 𝓝[>] 0,
      h < a ∧ h < 1 ∧ (∀ i, |Real.log (c i)/Real.log h| < H) ∧
      (∀ j, ProjectedGap lo hi (projectedEdge source target (r j)) (h^H)) := by
    have hlt : ∀ᶠ h : ℝ in 𝓝[>] 0, h < a := nhdsWithin_le_nhds (Iio_mem_nhds ha)
    have hone : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    exact hlt.and (hone.and (hcoords.and hrates))
  obtain ⟨h₀, hh₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hall
  have hdata (h : ℝ) (hh : 0 < h) (hle : h ≤ h₀) := hsmall ⟨hh, hle⟩
  refine ⟨{
    n := n
    n_pos := hn
    slope := r
    offset := b
    H := H
    H_pos := hH
    H_le_one := hHone
    h₀ := h₀
    h₀_pos := hh₀
    h₀_lt_one := (hdata h₀ hh₀ le_rfl).2.1
    reference_pos := hc
    reference_small := fun h hh hle => (hdata h hh hle).2.2.1
    projected_gap := fun h hh hle => (hdata h hh hle).2.2.2
    activity := ?_ }⟩
  intro h hh hle p hp j hj
  have hap := happ h hh (hdata h hh hle).1 p hp j hj
  have hcmp (v : Fin d → ℝ) (hv : v ∈ D) (hne : dot (r j) v ≠ 0) :
      (0 < dot p v ↔ 0 < dot (r j) v) ∧ H < |dot p v| := by
    have hc' := hcontrol (r j) p hap v hv hne
    exact ⟨hc'.1, lt_of_le_of_lt
      (hHgap (r j) (Finset.mem_image_of_mem r (Finset.mem_univ j)) v hv hne) hc'.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hne
    have hd : OAI.Problem326.BarrierConstruction.coordinateDirection i ∈ D :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simpa using (hcmp _ hd (by simpa using hne)).2
  · intro hz i
    have ht := hap i
    rw [hz] at ht
    simpa using ht.trans_le (hE 0).2
  · intro e f hef
    let v := OAI.Problem326.BarrierConstruction.complexDifference (source e) (source f)
    have hv : v ∈ D := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(e,f), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
    have hrv : 0 < dot (r j) v := by
      dsimp [v]
      rw [OAI.Problem326.BarrierConstruction.dot_complexDifference]
      exact sub_pos.mpr hef
    have hpv := (hcmp v hv (ne_of_gt hrv)).1.mpr hrv
    have hg : H ≤ dot p v := by simpa only [abs_of_pos hpv] using
      (hcmp v hv (ne_of_gt hrv)).2.le
    exact OAI.Problem326Aux.prod_rpow_pow_le_of_gap hh (hdata h hh hle).2.1.le
      p (source e) (source f) hg

namespace NetworkAffineData

variable {d m : ℕ} {source target : Fin m → Fin d → ℕ}
  {lo hi : Fin m → ℝ} {c : Fin d → ℝ}
  (A : NetworkAffineData source target lo hi c)

noncomputable def value (h : ℝ) : (Fin d → ℝ) → ℝ :=
  affineMin A.n_pos (fun j => dotLinear (A.slope j)) (fun j => A.offset j h)

def plateau (h : ℝ) : Set (Fin d → ℝ) := {x | A.value h x = A.value h c}

def box (_A : NetworkAffineData source target lo hi c) (h : ℝ) : Set (Fin d → ℝ) :=
  Icc (fun _ => h) (fun _ => h⁻¹)

theorem active_iff (h : ℝ) (x : Fin d → ℝ) (j : Fin A.n) :
    dotLinear (A.slope j) x+A.offset j h=A.value h x ↔
    OAI.Problem326.AffineActive A.slope (fun j => A.offset j h) x j := by
  constructor
  · intro hj k
    rw [← dotLinear_apply, hj]
    simpa only [value, dotLinear_apply] using affineMin_le A.n_pos
      (fun j => dotLinear (A.slope j)) (fun j => A.offset j h) x k
  · intro hj
    apply le_antisymm
    · obtain ⟨k, hk⟩ := affineMin_attained A.n_pos
        (fun j => dotLinear (A.slope j)) (fun j => A.offset j h) x
      change _ ≤ affineMin A.n_pos (fun j => dotLinear (A.slope j)) (fun j => A.offset j h) x
      rw [← hk]
      simpa using hj k
    · exact affineMin_le A.n_pos _ _ x j

theorem active_zero_of_small_log {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀)
    (x : Fin d → ℝ) (hx : ∀ i, 0 < x i)
    (hsmall : ∀ i, |Real.log (x i)/Real.log h| < A.H)
    (j : Fin A.n) (hj : dotLinear (A.slope j) x+A.offset j h=A.value h x) :
    A.slope j = 0 := by
  let p (i : Fin d) := Real.log (x i)/Real.log h
  have hpow : (fun i => h^p i) = x := funext (fun i =>
    OAI.Problem326.rpow_log_coordinate hh (hle.trans_lt A.h₀_lt_one) (hx i))
  have hp : ∀ i, |p i| ≤ 1 := fun i => (hsmall i).le.trans A.H_le_one
  have ha := (A.active_iff h x j).mp hj
  rw [← hpow] at ha
  have hg := (A.activity h hh hle p hp j ha).1
  funext i
  by_contra hn
  have ht := hg i hn
  exact (not_lt_of_ge (hsmall i).le) ht

theorem exists_constant_branch {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀) :
    ∃ j : Fin A.n, A.slope j = 0 ∧ A.offset j h = A.value h c := by
  obtain ⟨j, hj⟩ := affineMin_attained A.n_pos
    (fun j => dotLinear (A.slope j)) (fun j => A.offset j h) c
  have hz := A.active_zero_of_small_log hh hle c A.reference_pos
    (A.reference_small h hh hle) j hj
  exact ⟨j, hz, by simpa [hz, value] using hj⟩

theorem below_ceiling {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀)
    (x : Fin d → ℝ) : A.value h x ≤ A.value h c := by
  obtain ⟨j, hz, hj⟩ := A.exists_constant_branch hh hle
  have ht := affineMin_le A.n_pos (fun j => dotLinear (A.slope j))
    (fun j => A.offset j h) x j
  simpa [value, hz, hj] using ht

theorem plateau_log_bound {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀)
    {x : Fin d → ℝ} (hx : x ∈ A.box h) (hK : x ∈ A.plateau h) :
    ∀ i, |Real.log (x i)/Real.log h| < 1/2 := by
  obtain ⟨j, hz, hj⟩ := A.exists_constant_branch hh hle
  obtain ⟨_, hp, hrec⟩ := OAI.Problem326.reciprocal_box_log_coordinates
    hh (hle.trans_lt A.h₀_lt_one) hx
  have ha : dotLinear (A.slope j) x+A.offset j h = A.value h x := by
    simpa [hz, hj] using (show A.value h x=A.value h c from hK).symm
  have ha' := (A.active_iff h x j).mp ha
  have hpow : (fun i => h^(Real.log (x i)/Real.log h)) = x := funext hrec
  rw [← hpow] at ha'
  exact (A.activity h hh hle _ hp j ha').2.1 hz

end NetworkAffineData

end Maths.Reaction
