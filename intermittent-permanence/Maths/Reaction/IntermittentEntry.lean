import Maths.Reaction.IntermittentClockData
import Maths.Reaction.MassActionUniqueness
import Maths.Reaction.StrictFlux
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-!
## The entry time must be allowed to depend on the compact initial set

In the unit-mass class of A + B ⇌ 2B with constant unit rates, the
concentration of B satisfies the logistic equation. Translating an explicit
solution in time keeps B below any prescribed floor up to any finite deadline.
-/

namespace Maths.Reaction.IntermittentEntry

open Set Filter MeasureTheory
open scoped BigOperators

def source : Fin 2 → Fin 2 → ℕ := ![![1, 1], ![0, 2]]

def target : Fin 2 → Fin 2 → ℕ := ![source 1, source 0]

noncomputable def center : Fin 2 → ℝ := fun _ => 1 / 2

theorem return_paths : WeaklyReversible source target := by
  intro e
  fin_cases e
  · exact .single ⟨1, rfl, rfl⟩
  · exact .single ⟨0, rfl, rfl⟩

theorem conserves_total (e : Fin 2) : (∑ i, reactionVector source target e i) = 0 := by
  fin_cases e <;> norm_num [reactionVector, source, target, Fin.sum_univ_two]

theorem unit_activity : ActivityRates 1 1 1 (fun _ => (1 : Fin 2 → ℝ)) := by
  constructor
  · exact Eventually.of_forall (fun _ _ _ => zero_le_one)
  · intro s _ e
    simp
  · intro s _ e
    simp

/-- The full positive class is the open unit-mass segment. -/
theorem class_eq_segment :
    positiveStoichiometricClass source target center =
      {x | (∀ i, 0 < x i) ∧ x 0 + x 1 = 1} := by
  ext x
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro hx
    have h : (∑ i, (x - center) i) = 0 := by
      refine Submodule.span_induction (p := fun z _ => (∑ i, z i) = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨e, rfl⟩
        exact conserves_total e
      · simp
      · intro u v _ _ hu hv
        simp only [Pi.add_apply, Finset.sum_add_distrib, hu, hv, add_zero]
      · intro r z _ hz
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hz, mul_zero]
    simp only [Fin.sum_univ_two, Pi.sub_apply, center] at h
    linarith
  · intro hx
    have heq : x - center = (x 1 - 1 / 2) • reactionVector source target 0 := by
      funext i
      fin_cases i <;> norm_num [center, reactionVector, target, source]
      linarith
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

noncomputable def b (θ t : ℝ) : ℝ := (2 + 2 * Real.exp (θ - t))⁻¹

noncomputable def path (θ t : ℝ) : Fin 2 → ℝ := ![1 - b θ t, b θ t]

theorem path_mem (θ t : ℝ) : path θ t ∈ positiveStoichiometricClass source target center := by
  have hb : 0 < b θ t := by unfold b; positivity
  have hlt : b θ t < 1 := by
    unfold b
    exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (θ - t)])
  rw [class_eq_segment]
  refine ⟨?_, by simp [path]⟩
  intro i
  fin_cases i
  · exact sub_pos.mpr hlt
  · exact hb

private theorem b_deriv (θ t : ℝ) :
    HasDerivAt (b θ) (b θ t - 2 * b θ t ^ 2) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (θ - s)) (-Real.exp (θ - t)) t := by
    simpa using ((hasDerivAt_const t θ).sub (hasDerivAt_id t)).exp
  have hd : HasDerivAt (fun s : ℝ => 2 + 2 * Real.exp (θ - s))
      (-2 * Real.exp (θ - t)) t := by
    convert! (he.const_mul 2).const_add 2 using 1
    ring
  have hn : 2 + 2 * Real.exp (θ - t) ≠ 0 := ne_of_gt (by positivity)
  convert! hd.inv hn using 1
  dsimp [b]
  field_simp
  ring

theorem path_ode (θ t : ℝ) :
    HasDerivAt (path θ) (massAction source target 1 (path θ t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert! (hasDerivAt_const t (1 : ℝ)).sub (b_deriv θ t) using 1
    norm_num [massAction, path, source, target, Fin.sum_univ_two, Fin.prod_univ_two]
    ring
  · convert! b_deriv θ t using 1
    norm_num [massAction, path, source, target, Fin.sum_univ_two, Fin.prod_univ_two]
    ring

theorem path_ac (θ s t : ℝ) : AbsolutelyContinuousOnInterval (path θ) s t := by
  have hd : ContDiff ℝ 1 (path θ) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun r => (path_ode θ r).differentiableAt, ?_⟩
    have h : Continuous (path θ) := continuous_iff_continuousAt.mpr
      (fun r => (path_ode θ r).continuousAt)
    rw [show deriv (path θ) = fun r => massAction source target 1 (path θ r)
      from funext (fun r => (path_ode θ r).deriv)]
    unfold massAction
    fun_prop
  exact hd.contDiffOn.absolutelyContinuousOnInterval

/-- Moving the initial point toward the boundary delays the rise of B
past any finite deadline. All these paths are in the same positive class. -/
theorem path_below {ε T : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ≤ T) :
    path (T + ε⁻¹) t 1 < ε := by
  change (2 + 2 * Real.exp (T + ε⁻¹ - t))⁻¹ < ε
  have h : ε⁻¹ < 2 + 2 * Real.exp (T + ε⁻¹ - t) := by
    linarith [Real.add_one_le_exp (T + ε⁻¹ - t), Real.exp_pos (T + ε⁻¹ - t)]
  simpa using one_div_lt_one_div_of_lt (inv_pos.mpr hε) h

/-- A concrete witness for every proposed pair of a floor and a deadline.
Even on the whole interval through the deadline the second coordinate is
strictly smaller than the floor. -/
theorem arbitrarily_late_entry (ε T : ℝ) (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ x : ℝ → Fin 2 → ℝ,
      (∀ t, x t ∈ positiveStoichiometricClass source target center) ∧
      (∀ a b, AbsolutelyContinuousOnInterval x a b) ∧
      (∀ t, HasDerivAt x (massAction source target 1 (x t)) t) ∧
      x T 1 < ε ∧
      (∀ y : ℝ → Fin 2 → ℝ, y 0 = x 0 → AbsolutelyContinuousOnInterval y 0 T →
        (∀ᵐ t, t ∈ Icc 0 T → HasDerivAt y (massAction source target 1 (y t)) t) →
        ∀ t ∈ Icc 0 T, y t 1 < ε) := by
  let θ := T + ε⁻¹
  refine ⟨path θ, path_mem θ, path_ac θ, path_ode θ, path_below hε le_rfl, ?_⟩
  intro y hy hac hode t ht
  have heq : y t = path θ t :=
    massAction_unique_ae_rates source target (k := fun _ => 1) (l := fun _ => 1)
      (B := ‖(1 : Fin 2 → ℝ)‖) hT
      (Eventually.of_forall fun _ _ => le_rfl) (Eventually.of_forall fun _ _ => rfl)
      hac (path_ac θ 0 T) hode (Eventually.of_forall fun r _ => path_ode θ r) hy t ht
  rw [heq]
  exact path_below hε ht.2

/-- The class-wide entry deadline fails already for a fixed admissible
schedule. The compact-initial-set quantifier in permanence is essential. -/
theorem no_uniform_entry :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∀ x₀ ∈ positiveStoichiometricClass source target center,
        ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
          (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
          (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target 1 (x t)) t) ∧
          (∀ t, T ≤ t → ε ≤ x t 1) := by
  rintro ⟨ε, hε, T, hT, h⟩
  obtain ⟨x, hx, _, _, _, hsmall⟩ := arbitrarily_late_entry ε T hε hT
  obtain ⟨y, hy, hac, hode, hlarge⟩ := h (x 0) (hx 0)
  exact (hsmall y hy (hac 0 T le_rfl hT)
    (by filter_upwards [hode] with t ht hmem; exact ht hmem.1)
    T ⟨hT, le_rfl⟩).not_ge (hlarge T le_rfl)

end Maths.Reaction.IntermittentEntry
