import Maths.Reaction.MassActionUniqueness
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

namespace Maths.Reaction

open Set Filter MeasureTheory Metric Function intervalIntegral
open scoped BigOperators Topology NNReal

/-- Analytic hypotheses for a short-time Picard construction. All pointwise
field bounds are only a.e. in time. Integrability is required along arbitrary
continuous paths in the ball, not along an assumed ODE solution. -/
structure AePicardData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (a b : ℝ) (x₀ : E) (radius L K : ℝ≥0) : Prop where
  ordered : a ≤ b
  time_bound : (L : ℝ)*(b-a) ≤ radius
  norm_bound : ∀ᵐ t, t ∈ Icc a b → ∀ x ∈ closedBall x₀ radius, ‖f t x‖ ≤ L
  spatial_lipschitz : ∀ᵐ t, t ∈ Icc a b →
    LipschitzOnWith K (f t) (closedBall x₀ radius)
  integrable_path : ∀ x : ℝ → E, ContinuousOn x (Icc a b) →
    MapsTo x (Icc a b) (closedBall x₀ radius) →
    IntervalIntegrable (fun t => f t (x t)) volume a b

namespace AePicardData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {a b : ℝ} {x₀ : E} {radius L K : ℝ≥0}
  (D : AePicardData f a b x₀ radius L K)

def start : Icc a b := ⟨a, le_rfl, D.ordered⟩

abbrev Curves := ODE.FunSpace D.start x₀ 0 L

theorem curve_mem (α : D.Curves) (t : ℝ) :
    α.compProj t ∈ closedBall x₀ radius := by
  apply α.compProj_mem_closedBall
  simpa [start, max_eq_left (sub_nonneg.mpr D.ordered)] using D.time_bound

theorem curve_integrable (α : D.Curves) :
    IntervalIntegrable (fun t => f t (α.compProj t)) volume a b :=
  D.integrable_path α.compProj α.continuous_compProj.continuousOn
    (fun t _ => D.curve_mem α t)

theorem curve_integrable_to (α : D.Curves) (t : Icc a b) :
    IntervalIntegrable (fun s => f s (α.compProj s)) volume a t :=
  (D.curve_integrable α).mono_set (by
    rw [uIcc_of_le D.ordered]
    exact uIcc_subset_Icc ⟨le_rfl, D.ordered⟩ t.property)

/-- Picard's integral operator preserves the complete space of bounded-speed
curves even when the vector field is discontinuous in time. -/
noncomputable def next (α : D.Curves) : D.Curves where
  toFun t := x₀ + ∫ s in a..t, f s (α.compProj s)
  lipschitzWith := LipschitzWith.of_dist_le_mul fun t₁ t₂ => by
    rw [dist_eq_norm, add_sub_add_left_eq_sub,
      integral_interval_sub_left (D.curve_integrable_to α t₁)
        (D.curve_integrable_to α t₂), Subtype.dist_eq, Real.dist_eq]
    apply norm_integral_le_of_norm_le_const_ae
    filter_upwards [D.norm_bound] with s hs hmem
    have hI : s ∈ Icc a b :=
      (uIcc_subset_Icc t₂.property t₁.property) (uIoc_subset_uIcc hmem)
    exact hs hI _ (D.curve_mem α s)
  mem_closedBall₀ := by simp [start]

theorem curve_dist_le (α β : D.Curves) (s : ℝ) :
    dist (α.compProj s) (β.compProj s) ≤ dist α β := by
  exact ContinuousMap.dist_apply_le_dist (f := α.toContinuousMap) (g := β.toContinuousMap)
    (projIcc a b D.ordered s)

theorem next_dist_apply_le (α β : D.Curves) (t : Icc a b) :
    dist (D.next α t) (D.next β t) ≤ ((K : ℝ)*(b-a))*dist α β := by
  change dist (x₀ + ∫ s in a..t, f s (α.compProj s))
    (x₀ + ∫ s in a..t, f s (β.compProj s)) ≤ _
  rw [dist_eq_norm, add_sub_add_left_eq_sub,
    ← integral_sub (D.curve_integrable_to α t) (D.curve_integrable_to β t)]
  have hbound : ∀ᵐ s, s ∈ uIoc a t → ‖f s (α.compProj s)-f s (β.compProj s)‖ ≤
      (K : ℝ)*dist α β := by
    filter_upwards [D.spatial_lipschitz] with s hs hmem
    have hI : s ∈ Icc a b :=
      (uIcc_subset_Icc ⟨le_rfl, D.ordered⟩ t.property) (uIoc_subset_uIcc hmem)
    have h := (hs hI).dist_le_mul _ (D.curve_mem α s) _ (D.curve_mem β s)
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (D.curve_dist_le α β s) K.coe_nonneg)
  calc
    _ ≤ ((K : ℝ)*dist α β)*|t.1-a| := norm_integral_le_of_norm_le_const_ae hbound
    _ ≤ ((K : ℝ)*dist α β)*(b-a) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg K.coe_nonneg dist_nonneg)
      rw [abs_of_nonneg (sub_nonneg.mpr t.property.1)]
      exact sub_le_sub_right t.property.2 a
    _ = ((K : ℝ)*(b-a))*dist α β := by ring

theorem next_dist_le (α β : D.Curves) :
    dist (D.next α) (D.next β) ≤ ((K : ℝ)*(b-a))*dist α β := by
  rw [← MetricSpace.isometry_induced ODE.FunSpace.toContinuousMap
    ODE.FunSpace.toContinuousMap.injective |>.dist_eq, ContinuousMap.dist_le]
  · exact fun t => D.next_dist_apply_le α β t
  · exact mul_nonneg (mul_nonneg K.coe_nonneg (sub_nonneg.mpr D.ordered)) dist_nonneg

include D in
/-- Local Carathéodory existence by a genuine contraction. No solution is
assumed in the hypotheses; the a.e. equation follows from vector-valued
Lebesgue differentiation of the fixed-point integral equation. -/
theorem exists_solution [CompleteSpace E] (hsmall : (K : ℝ)*(b-a) < 1) :
    ∃ x : ℝ → E, x a = x₀ ∧
      LipschitzOnWith L x (Icc a b) ∧ AbsolutelyContinuousOnInterval x a b ∧
      (∀ t ∈ Icc a b, x t ∈ closedBall x₀ radius) ∧
      (∀ᵐ t, t ∈ Icc a b → HasDerivAt x (f t (x t)) t) := by
  let q : ℝ≥0 := ⟨(K : ℝ)*(b-a), mul_nonneg K.coe_nonneg (sub_nonneg.mpr D.ordered)⟩
  have hc : ContractingWith q D.next :=
    ⟨by exact_mod_cast hsmall, LipschitzWith.of_dist_le_mul (D.next_dist_le)⟩
  let α : D.Curves := hc.fixedPoint
  have hfix : D.next α = α := hc.fixedPoint_isFixedPt
  let x : ℝ → E := fun t => x₀ + ∫ s in a..t, f s (α.compProj s)
  have heq (t : ℝ) (ht : t ∈ Icc a b) : x t = α.compProj t := by
    rw [ODE.FunSpace.compProj_of_mem ht]
    exact congrArg (fun β : D.Curves => β ⟨t, ht⟩) hfix
  have hlip : LipschitzOnWith L x (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [heq s hs, heq t ht, ODE.FunSpace.compProj_of_mem hs, ODE.FunSpace.compProj_of_mem ht]
    exact α.lipschitzWith.dist_le_mul ⟨s, hs⟩ ⟨t, ht⟩
  refine ⟨x, by simp [x], hlip, ?_, ?_, ?_⟩
  · exact (show LipschitzOnWith L x (uIcc a b) by
      simpa [uIcc_of_le D.ordered] using hlip).absolutelyContinuousOnInterval
  · intro t ht
    rw [heq t ht]
    exact D.curve_mem α t
  · have hd := _root_.IntervalIntegrable.ae_hasDerivAt_integral (D.curve_integrable α)
    filter_upwards [hd] with t ht hmem
    have hI : t ∈ uIcc a b := by simpa [uIcc_of_le D.ordered] using hmem
    have ha : a ∈ uIcc a b := left_mem_uIcc
    simpa only [← heq t hmem] using (ht hI a ha).const_add x₀

end AePicardData

/-- A common positive existence time for every bounded initial state and
every measurable rate schedule in the prescribed norm bound. The start time
is arbitrary. The solution is constructed, not postulated. -/
theorem massAction_uniform_local_existence {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (B R : ℝ≥0) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ≥0, ∀ (a : ℝ) (k : ℝ → Fin m → ℝ),
      AEStronglyMeasurable k volume →
      (∀ᵐ t, t ∈ Icc a (a+τ) → ‖k t‖ ≤ B) →
      ∀ x₀ : Fin d → ℝ, ‖x₀‖ ≤ R →
      ∃ x : ℝ → Fin d → ℝ, x a = x₀ ∧
        LipschitzOnWith L x (Icc a (a+τ)) ∧
        AbsolutelyContinuousOnInterval x a (a+τ) ∧
        (∀ t ∈ Icc a (a+τ), x t ∈ closedBall x₀ 1) ∧
        (∀ᵐ t, t ∈ Icc a (a+τ) →
          HasDerivAt x (massAction source target (k t) (x t)) t) := by
  let S : ℝ := max (B : ℝ) ((R : ℝ)+1)
  obtain ⟨K, hK⟩ := massAction_uniform_lipschitz source target S
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin m → ℝ) × (Fin d → ℝ)) S).exists_bound_of_continuousOn
    (contDiff_massAction_joint source target).continuous.continuousOn
  let L : ℝ≥0 := ⟨max 1 C, le_trans (by norm_num) (le_max_left _ _)⟩
  let τ : ℝ := 1/(2*((L : ℝ)+(K : ℝ)+1))
  have hden : 0 < 2*((L : ℝ)+(K : ℝ)+1) := by positivity
  have hτ : 0 < τ := one_div_pos.mpr hden
  have hLτ : (L : ℝ)*τ ≤ 1 := by
    dsimp [τ]
    rw [mul_one_div, div_le_iff₀ hden]
    linarith [L.coe_nonneg, K.coe_nonneg]
  have hKτ : (K : ℝ)*τ < 1 := by
    dsimp [τ]
    rw [mul_one_div, div_lt_iff₀ hden]
    linarith [L.coe_nonneg, K.coe_nonneg]
  refine ⟨τ, hτ, L, ?_⟩
  intro a k hk hkb x₀ hx₀
  have hstate : ∀ x ∈ closedBall x₀ (1 : ℝ), ‖x‖ ≤ S := by
    intro x hx
    have hn : ‖x-x₀‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hx
    calc
      ‖x‖ ≤ ‖x-x₀‖+‖x₀‖ := norm_le_norm_sub_add x x₀
      _ ≤ 1+(R : ℝ) := add_le_add hn hx₀
      _ ≤ S := by dsimp [S]; simpa [add_comm] using le_max_right (B : ℝ) ((R : ℝ)+1)
  have D : AePicardData (fun t x => massAction source target (k t) x)
      a (a+τ) x₀ 1 L K := {
    ordered := by linarith
    time_bound := by simpa using hLτ
    norm_bound := by
      filter_upwards [hkb] with t ht hmem x hx
      have hp : (k t,x) ∈ closedBall (0 : (Fin m → ℝ) × (Fin d → ℝ)) S := by
        simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
        exact ⟨(ht hmem).trans (le_max_left _ _), hstate x hx⟩
      exact (hC (k t,x) hp).trans (le_max_right 1 C)
    spatial_lipschitz := by
      filter_upwards [hkb] with t ht hmem
      apply (hK (k t) ((ht hmem).trans (le_max_left _ _))).mono
      intro x hx
      simpa [mem_closedBall, dist_zero_right] using hstate x hx
    integrable_path := by
      intro x hx _
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : a ≤ a+τ)).mpr
      exact massAction_integrableOn_comp source target hk hkb hx
  }
  exact D.exists_solution (by simpa using hKτ)

/-- Fully constructed local well-posedness in a nonnegative rate box:
existence, positivity, and uniqueness for the actual nonlinear polynomial
mass-action equation. One time works for all schedules and all positive
initial states with the specified upper norm bound. -/
theorem measurable_massAction_local_wellposed {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ)
    (hlo : ∀ e, 0 ≤ lo e) (R : ℝ≥0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ k : ℝ → Fin m → ℝ,
      AEStronglyMeasurable k volume →
      (∀ᵐ t, t ∈ Icc 0 τ → InRateBox lo hi (k t)) →
      ∀ x₀ : Fin d → ℝ, ‖x₀‖ ≤ R → (∀ i, 0 < x₀ i) →
      ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
        AbsolutelyContinuousOnInterval x 0 τ ∧
        (∀ᵐ t, t ∈ Icc 0 τ → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
        (∀ t ∈ Icc 0 τ, ∀ i, 0 < x t i) ∧
        (∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
          AbsolutelyContinuousOnInterval y 0 τ →
          (∀ᵐ t, t ∈ Icc 0 τ → HasDerivAt y (massAction source target (k t) (y t)) t) →
          ∀ t ∈ Icc 0 τ, y t = x t) := by
  obtain ⟨τ, hτ, L, hex⟩ := massAction_uniform_local_existence source target ‖hi‖₊ R
  refine ⟨τ, hτ, ?_⟩
  intro k hk hbox x₀ hx₀ hpos
  have hkb : ∀ᵐ t, t ∈ Icc 0 τ → ‖k t‖ ≤ ‖hi‖ := by
    filter_upwards [hbox] with t ht hmem
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg hi)).mpr
    intro e
    have hp : 0 ≤ k t e := (hlo e).trans (ht hmem e).1
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact (ht hmem e).2.trans ((le_abs_self _).trans (norm_le_pi_norm hi e))
  obtain ⟨x, hxinit, _, hxac, _, hxode⟩ := hex 0 k hk (by simpa using hkb) x₀ hx₀
  simp only [zero_add] at hxac hxode
  refine ⟨x, hxinit, hxac, hxode, ?_, ?_⟩
  · apply massAction_positive_on source target hi hτ.le hxac hxode
    · filter_upwards [hbox] with t ht hmem e
      exact ⟨(hlo e).trans (ht hmem e).1, (ht hmem e).2⟩
    · simpa [hxinit] using hpos
  · intro y hyinit hyac hyode
    exact massAction_unique_ae_rates source target hτ.le hkb
      (Filter.Eventually.of_forall (fun _ _ => rfl)) hyac hxac hyode hxode
      (hyinit.trans hxinit.symm)

end Maths.Reaction
