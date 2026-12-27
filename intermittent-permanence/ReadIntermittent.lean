import Maths.Reaction.IntermittentPeriodic

/-! Reader for *Permanence of mass-action systems with intermittent reaction rates*.
Run from the repository root as described in README.md. -/

open Set Filter MeasureTheory Maths.Reaction
open scoped BigOperators
namespace IntermittentPaper

/-- Theorem 1 with closed intervals and the activity assumptions written out. -/
theorem theorem_one {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (hweak : WeaklyReversible source target)
    (c w : Fin d → ℝ) (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i)
    (hcons : ∀ e, (∑ i, w i * ((target e i : ℝ) - (source e i : ℝ))) = 0)
    (U η : Fin m → ℝ) (τ : ℝ) (hη : ∀ e, 0 < η e)
    (hηU : ∀ e, η e ≤ U e) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Q : Set (Fin d → ℝ), IsCompact Q → Q ⊆ positiveStoichiometricClass source target c →
        ∃ T : ℝ, 0 ≤ T ∧
          ∀ k : ℝ → Fin m → ℝ, (∀ᵐ t, 0 ≤ t → ∀ e, 0 ≤ k t e) →
          (∀ t, 0 ≤ t → ∀ e, (∫ r in Icc t (t + τ), k r e) ∈ Icc (η e) (U e)) →
          ∀ x₀ ∈ Q, ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
            (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
            (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
            (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
            (∀ t, T ≤ t → ∀ i, ε ≤ x t i) ∧
            (∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
              (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
              (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
              ∀ t, 0 ≤ t → y t = x t) := by
  obtain ⟨ε, he, h⟩ := weaklyReversible_integrated_permanence
    source target hweak c w hc hw hcons U η τ hη hηU hτ
  refine ⟨ε, he, ?_⟩
  intro Q hQ hP
  obtain ⟨T, hT, hsol⟩ := h Q hQ hP
  refine ⟨T, hT, ?_⟩
  intro k hn hi
  have hwin (s : ℝ) (hs : 0 ≤ s) (e : Fin m) :
      (∫ r in s..s + τ, k r e) ∈ Icc (η e) (U e) := by
    rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hτ.le),
      ← integral_Icc_eq_integral_Ioc]
    exact hi s hs e
  exact hsol k ⟨hn, fun s hs e => (hwin s hs e).1, fun s hs e => (hwin s hs e).2⟩

/-- Admissibility is nonvacuous even when every lower and upper bound agrees. -/
theorem constant_schedule {m : ℕ} (τ : ℝ) (η U : Fin m → ℝ) (hτ : 0 < τ)
    (hη : ∀ e, 0 < η e) (hU : ∀ e, η e ≤ U e) :
    ActivityRates U η τ (fun _ e => η e / τ) := by
  have h (t : ℝ) (e : Fin m) : (∫ _r in t..t + τ, η e / τ) = η e := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    field_simp
  exact ⟨Eventually.of_forall (fun _ _ e => (div_pos (hη e) hτ).le),
    fun t _ e => (h t e).ge, fun t _ e => (h t e).le.trans (hU e)⟩

#print axioms theorem_one
#print axioms constant_schedule
#print axioms weaklyReversible_intermittent_permanence
#print axioms weaklyReversible_integrated_permanence
#print axioms window_absorption
#print axioms window_comparison
#print axioms window_average
#print axioms activity_clock
#print axioms activity_pullback
#print axioms activity_unique
#print axioms window_average_exact
#print axioms WeaklyReversible.endotactic
#print axioms endotactic_measurable_common_absorber
#print axioms endotactic_intermittent_permanence
#print axioms endotactic_integrated_permanence
#print axioms intermittent_brouwer
#print axioms weaklyReversible_periodic_solution
#print axioms endotactic_periodic_solution

end IntermittentPaper
