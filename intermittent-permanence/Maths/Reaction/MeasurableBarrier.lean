import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import OAI.Analysis.MassAction.PlateauGeometry

/-!
# Absolutely continuous finite-affine barriers

The analytic extension to measurable coefficients. No continuity in time of
the vector field is required. Certificate construction and existence of a
global Carathéodory solution are separate hypotheses, not hidden axioms.
-/

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace Maths.Reaction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def affineMin {n : ℕ} (hn : 0 < n)
    (L : Fin n → X →L[ℝ] ℝ) (b : Fin n → ℝ) (x : X) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i => L i x + b i)

theorem affineMin_le {n : ℕ} (hn : 0 < n) (L : Fin n → X →L[ℝ] ℝ)
    (b : Fin n → ℝ) (x : X) (i : Fin n) : affineMin hn L b x ≤ L i x + b i := by
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem affineMin_attained {n : ℕ} (hn : 0 < n) (L : Fin n → X →L[ℝ] ℝ)
    (b : Fin n → ℝ) (x : X) : ∃ i, L i x + b i = affineMin hn L b x := by
  classical
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (show Nonempty (Fin n) from ⟨⟨0, hn⟩⟩))
    (fun i => L i x + b i)
  exact ⟨i, h.symm⟩

theorem affineMin_lipschitz {n : ℕ} (hn : 0 < n)
    (L : Fin n → X →L[ℝ] ℝ) (b : Fin n → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (affineMin hn L b) := by
  classical
  let K : ℝ≥0 := ∑ i, ‖L i‖₊
  refine ⟨K, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  obtain ⟨i, hi⟩ := affineMin_attained hn L b x
  obtain ⟨j, hj⟩ := affineMin_attained hn L b y
  have hKi : ‖L i‖₊ ≤ K := Finset.single_le_sum
    (f := fun k : Fin n => ‖L k‖₊) (fun _ _ => by positivity) (Finset.mem_univ i)
  have hKj : ‖L j‖₊ ≤ K := Finset.single_le_sum
    (f := fun k : Fin n => ‖L k‖₊) (fun _ _ => by positivity) (Finset.mem_univ j)
  have hLi := (L i).lipschitzWith.dist_le_mul x y
  have hLj := (L j).lipschitzWith.dist_le_mul x y
  have hi' := affineMin_le hn L b y i
  have hj' := affineMin_le hn L b x j
  have hKi' : (‖L i‖₊ : ℝ) ≤ K := hKi
  have hKj' : (‖L j‖₊ : ℝ) ≤ K := hKj
  rw [Real.dist_eq] at hLi hLj ⊢
  apply abs_le.mpr
  have h1 := (abs_le.mp hLi).1
  have h2 := (abs_le.mp hLj).2
  have h3 := mul_le_mul_of_nonneg_right hKi' (dist_nonneg (x := x) (y := y))
  have h4 := mul_le_mul_of_nonneg_right hKj' (dist_nonneg (x := x) (y := y))
  constructor <;> linarith

theorem affineMin_ac {n : ℕ} (hn : 0 < n)
    (L : Fin n → X →L[ℝ] ℝ) (b : Fin n → ℝ)
    {x : ℝ → X} {a c : ℝ} (hx : AbsolutelyContinuousOnInterval x a c) :
    AbsolutelyContinuousOnInterval (fun t => affineMin hn L b (x t)) a c := by
  obtain ⟨K, hK⟩ := affineMin_lipschitz hn L b
  exact hK.comp_absolutelyContinuousOnInterval hx

/-- At a differentiability point of the minimum, every active branch has
the same derivative. This handles ties without choosing a smooth branch. -/
theorem active_deriv_eq {n : ℕ} (hn : 0 < n)
    (L : Fin n → X →L[ℝ] ℝ) (b : Fin n → ℝ)
    {x : ℝ → X} {t : ℝ} {v : X}
    (hx : HasDerivAt x v t)
    (hF : DifferentiableAt ℝ (fun s => affineMin hn L b (x s)) t)
    (i : Fin n) (hi : L i (x t) + b i = affineMin hn L b (x t)) :
    deriv (fun s => affineMin hn L b (x s)) t = L i v := by
  have hmin : IsLocalMin
      (fun s => L i (x s) + b i - affineMin hn L b (x s)) t := by
    apply Filter.Eventually.of_forall
    intro s
    dsimp
    have := affineMin_le hn L b (x s) i
    linarith
  have hd := (((L i).hasFDerivAt.comp_hasDerivAt t hx).add_const (b i)).sub hF.hasDerivAt
  have hz := hmin.hasDerivAt_eq_zero hd
  linarith

/-- A.e. inward-pointing inequalities integrate to a finite-time barrier
estimate. The vector field and its rate schedule may be discontinuous. -/
theorem affineMin_growth {n : ℕ} (hn : 0 < n)
    (L : Fin n → X →L[ℝ] ℝ) (b : Fin n → ℝ)
    {x v : ℝ → X} {a c δ : ℝ} (hac : a ≤ c)
    (hx : AbsolutelyContinuousOnInterval x a c)
    (hode : ∀ᵐ t, t ∈ Icc a c → HasDerivAt x (v t) t)
    (hin : ∀ᵐ t, t ∈ Icc a c → ∀ i,
      L i (x t) + b i = affineMin hn L b (x t) → δ ≤ L i (v t)) :
    δ * (c-a) ≤ affineMin hn L b (x c) - affineMin hn L b (x a) := by
  have hF := affineMin_ac hn L b hx
  have hderiv : ∀ᵐ t, t ∈ Icc a c →
      δ ≤ deriv (fun s => affineMin hn L b (x s)) t := by
    filter_upwards [hode, hin, hF.ae_differentiableAt] with t ht hi hd htc
    obtain ⟨i, hai⟩ := affineMin_attained hn L b (x t)
    rw [active_deriv_eq hn L b (ht htc) (hd (by simpa [uIcc_of_le hac] using htc)) i hai]
    exact hi htc i hai
  have hle := intervalIntegral.integral_mono_ae_restrict hac
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => δ) volume a c)
    hF.intervalIntegrable_deriv
    ((ae_restrict_iff' measurableSet_Icc).mpr hderiv)
  rw [hF.integral_deriv_eq_sub] at hle
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle

/-- Spatial certificate for one scale. No invariance or absorption conclusion
is included as a field. Those conclusions must be proved from the inequalities. -/
structure BarrierScale (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  n : ℕ
  n_pos : 0 < n
  linear : Fin n → X →L[ℝ] ℝ
  offset : Fin n → ℝ
  box : Set X
  box_closed : IsClosed box
  ceiling : ℝ
  lower : ℝ
  gap : ℝ
  gap_pos : 0 < gap
  below_ceiling : ∀ z, affineMin n_pos linear offset z ≤ ceiling
  above_lower : ∀ z ∈ box, lower ≤ affineMin n_pos linear offset z
  plateau_inside : ∀ z, affineMin n_pos linear offset z = ceiling → z ∈ interior box
  boundary_excluded : ∀ z ∈ frontier box, affineMin n_pos linear offset z ≠ ceiling

namespace BarrierScale

noncomputable def value (C : BarrierScale X) : X → ℝ := affineMin C.n_pos C.linear C.offset
def plateau (C : BarrierScale X) : Set X := {z | C.value z = C.ceiling}
noncomputable def entryBudget (C : BarrierScale X) : ℝ := (C.ceiling-C.lower)/C.gap+1

/-- The exact hypotheses checked along a Carathéodory trajectory. -/
def Inward (C : BarrierScale X) (x v : ℝ → X) : Prop :=
  ∀ᵐ t, 0 ≤ t → x t ∈ C.box → ∀ i,
    C.linear i (x t) + C.offset i = C.value (x t) →
    0 ≤ C.linear i (v t) ∧
      (C.value (x t) < C.ceiling → C.gap ≤ C.linear i (v t))

/-- Forward invariance is derived from a.e. inequalities, absolute continuity,
and a first-exit argument, on the given finite interval only. Global
existence is not needed for this invariance statement. -/
theorem invariant_on (C : BarrierScale X) {x v : ℝ → X} {a c : ℝ}
    (hac' : a ≤ c) (hac : AbsolutelyContinuousOnInterval x a c)
    (hode : ∀ᵐ t, t ∈ Icc a c → HasDerivAt x (v t) t)
    (hin : ∀ᵐ t, t ∈ Icc a c → x t ∈ C.box → ∀ i,
      C.linear i (x t) + C.offset i = C.value (x t) → 0 ≤ C.linear i (v t))
    (hstart : x a ∈ C.plateau) :
    x c ∈ C.plateau := by
  let g : ℝ → X := fun s => x (a+s)
  have hT : 0 ≤ c-a := sub_nonneg.mpr hac'
  have hcont : ContinuousOn g (Icc 0 (c-a)) := by
    have hxcont := hac.continuousOn
    rw [uIcc_of_le hac'] at hxcont
    exact hxcont.comp (continuous_const.add continuous_id).continuousOn (by
      intro s hs
      constructor <;> linarith [hs.1, hs.2])
  have hstart' : C.value (g 0) = C.ceiling := by simpa [g, plateau] using hstart
  have hinside : g 0 ∈ interior C.box := C.plateau_inside _ hstart'
  have hresult := OAI.Problem326.Geometry.mapsTo_plateau_of_monotone_on_box
    hT C.box_closed hcont hinside C.below_ceiling hstart' C.boundary_excluded (F := C.value)
  have hm : ∀ τ ∈ Icc 0 (c-a), MapsTo g (Icc 0 τ) C.box →
      MonotoneOn (C.value ∘ g) (Icc 0 τ) := by
    intro τ hτ hseg u hu w hw huw
    have huw' : a+u ≤ a+w := by linarith
    have hgrowth := affineMin_growth C.n_pos C.linear C.offset (δ := 0)
      huw' (hac.mono (by
        rw [uIcc_of_le huw', uIcc_of_le hac']
        intro t ht; constructor <;> linarith [ht.1, ht.2, hu.1, hw.2, hτ.2]))
      (by
        filter_upwards [hode] with t ht htu
        exact ht (by constructor <;> linarith [htu.1, htu.2, hu.1, hw.2, hτ.2]))
      (by
        filter_upwards [hin] with t ht htu i hi
        have htb : x t ∈ C.box := by
          have hh := hseg (show t-a ∈ Icc 0 τ by
            constructor <;> linarith [htu.1, htu.2, hu.1, hw.2])
          simpa [g] using hh
        exact ht (by constructor <;> linarith [htu.1, htu.2, hu.1, hw.2, hτ.2]) htb i hi)
    change C.value (x (a+u)) ≤ C.value (x (a+w))
    dsimp [value] at *
    linarith
  have h := hresult hm (show c-a ∈ Icc 0 (c-a) from ⟨hT, le_rfl⟩)
  simpa [g, plateau] using h.2

/-- Global-trajectory convenience wrapper around finite-horizon invariance. -/
theorem invariant (C : BarrierScale X) {x v : ℝ → X}
    (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (v t) t) (hin : C.Inward x v)
    {a c : ℝ} (ha : 0 ≤ a) (hac' : a ≤ c) (hstart : x a ∈ C.plateau) :
    x c ∈ C.plateau := by
  apply C.invariant_on hac' (hac a c ha hac')
    (by filter_upwards [hode] with t ht hmem; exact ht (ha.trans hmem.1))
    (by
      filter_upwards [hin] with t ht hmem hbox i hi
      exact (ht (ha.trans hmem.1) hbox i hi).1) hstart

/-- Uniform finite entry at one scale, provided the trajectory remains in
its box. The invariant plateau is reached by a budget independent of rates. -/
theorem enters (C : BarrierScale X) {x v : ℝ → X}
    (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (v t) t) (hin : C.Inward x v)
    {a : ℝ} (ha : 0 ≤ a) (hbox : ∀ t, a ≤ t → x t ∈ C.box) :
    0 < C.entryBudget ∧ x (a+C.entryBudget) ∈ C.plateau := by
  have hl : C.lower ≤ C.ceiling :=
    (C.above_lower _ (hbox a le_rfl)).trans (C.below_ceiling _)
  have hbudget : 0 < C.entryBudget := by
    dsimp [entryBudget]
    have := div_nonneg (sub_nonneg.mpr hl) C.gap_pos.le
    linarith
  refine ⟨hbudget, ?_⟩
  have hab : a ≤ a+C.entryBudget := by linarith
  have hhit : ∃ t ∈ Icc a (a+C.entryBudget), x t ∈ C.plateau := by
    by_contra hnone
    push Not at hnone
    have hgrowth := affineMin_growth C.n_pos C.linear C.offset hab
      (hac a (a+C.entryBudget) ha hab)
      (by filter_upwards [hode] with t ht hti; exact ht (ha.trans hti.1))
      (by
        filter_upwards [hin] with t ht hti i hi
        have hlt : C.value (x t) < C.ceiling :=
          lt_of_le_of_ne (C.below_ceiling _) (hnone t hti)
        exact (ht (ha.trans hti.1) (hbox t hti.1) i hi).2 hlt)
    have hlow := C.above_lower _ (hbox a le_rfl)
    have hupp := C.below_ceiling (x (a+C.entryBudget))
    have heq : C.gap * C.entryBudget = C.ceiling-C.lower+C.gap := by
      dsimp [entryBudget]
      field_simp [ne_of_gt C.gap_pos]
    change C.gap * (a+C.entryBudget-a) ≤ C.value (x (a+C.entryBudget))-C.value (x a) at hgrowth
    change C.lower ≤ C.value (x a) at hlow
    change C.value (x (a+C.entryBudget)) ≤ C.ceiling at hupp
    have : C.gap * C.entryBudget ≤ C.ceiling-C.lower := by nlinarith
    linarith [C.gap_pos]
  obtain ⟨t, ht, hp⟩ := hhit
  exact C.invariant hac hode hin (ha.trans ht.1) ht.2 hp

end BarrierScale

/-- A discrete sequence of spatial affine certificates. `cross` replaces any
unjustified assumption that the plateaus themselves are nested. -/
structure CommonCertificate (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Set X) where
  scale : ℕ → BarrierScale X
  compact : ∀ n, IsCompact (scale n).plateau
  convex : ∀ n, Convex ℝ (scale n).plateau
  nonempty : ∀ n, (scale n).plateau.Nonempty
  cross : ∀ n, (scale (n+1)).plateau ⊆ (scale n).box
  cover : ∀ z ∈ P, ∃ n, z ∈ (scale n).plateau

namespace CommonCertificate

noncomputable def budget {P : Set X} (C : CommonCertificate X P) : ℕ → ℝ
  | 0 => 0
  | n+1 => (C.scale n).entryBudget + C.budget n

theorem budget_nonneg {P : Set X} (C : CommonCertificate X P) : ∀ n, 0 ≤ C.budget n := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      obtain ⟨z,hz⟩ := C.nonempty n
      have hbox : z ∈ (C.scale n).box := interior_subset ((C.scale n).plateau_inside z hz)
      have hl := (C.scale n).above_lower z hbox
      have hu := (C.scale n).below_ceiling z
      have hq : 0 ≤ ((C.scale n).ceiling-(C.scale n).lower)/(C.scale n).gap :=
        div_nonneg (by linarith) (C.scale n).gap_pos.le
      dsimp [budget,BarrierScale.entryBudget]
      linarith

/-- Every globally absolutely continuous trajectory satisfying the a.e.
certificate inequalities enters the same compact convex plateau. This is
the measurable-time extension, conditional only on spatial certificate data
and the existence of the specified global trajectory. -/
theorem common_absorption {P : Set X} (C : CommonCertificate X P)
    {x v : ℝ → X}
    (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (v t) t)
    (hin : ∀ n, (C.scale n).Inward x v) :
    ∀ n a, 0 ≤ a → x a ∈ (C.scale n).plateau →
      0 ≤ C.budget n ∧ ∀ t, a+C.budget n ≤ t → x t ∈ (C.scale 0).plateau := by
  intro n
  induction n with
  | zero =>
      intro a ha hstart
      refine ⟨le_rfl, ?_⟩
      intro t ht
      exact (C.scale 0).invariant hac hode (hin 0) ha (by simpa [budget] using ht) hstart
  | succ n ih =>
      intro a ha hstart
      have hbox : ∀ t, a ≤ t → x t ∈ (C.scale n).box := by
        intro t ht
        exact C.cross n ((C.scale (n+1)).invariant hac hode (hin (n+1)) ha ht hstart)
      obtain ⟨hb, he⟩ := (C.scale n).enters hac hode (hin n) ha hbox
      obtain ⟨hbn, hend⟩ := ih (a+(C.scale n).entryBudget) (by linarith) he
      refine ⟨?_, ?_⟩
      · dsimp [budget]
        linarith
      · intro t ht
        apply hend t
        simpa [budget, add_assoc] using ht

theorem eventually_common_plateau {P : Set X} (C : CommonCertificate X P)
    {x v : ℝ → X} (hx0 : x 0 ∈ P)
    (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (v t) t)
    (hin : ∀ n, (C.scale n).Inward x v) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → x t ∈ (C.scale 0).plateau := by
  obtain ⟨n, hn⟩ := C.cover (x 0) hx0
  obtain ⟨hb, he⟩ := C.common_absorption hac hode hin n 0 le_rfl hn
  exact ⟨C.budget n, hb, by simpa using he⟩

/-- Uniformity over an entire initial set and all admissible schedules.
For a compact initial set, the manuscript's uniform small-scale containment
must supply `hQ`; a pointwise union of closed plateaus would not suffice. -/
theorem uniform_absorption {P Q : Set X} (C : CommonCertificate X P)
    (hQ : ∃ n, Q ⊆ (C.scale n).plateau) :
    ∃ T, 0 ≤ T ∧ ∀ x v : ℝ → X, x 0 ∈ Q →
      (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) →
      (∀ᵐ t, 0 ≤ t → HasDerivAt x (v t) t) →
      (∀ n, (C.scale n).Inward x v) →
      ∀ t, T ≤ t → x t ∈ (C.scale 0).plateau := by
  obtain ⟨n,hn⟩ := hQ
  refine ⟨C.budget n,C.budget_nonneg n,?_⟩
  intro x v hx hac hode hin t ht
  have h := (C.common_absorption hac hode hin n 0 le_rfl (hn hx)).2 t
  exact h (by simpa using ht)

end CommonCertificate

end Maths.Reaction
