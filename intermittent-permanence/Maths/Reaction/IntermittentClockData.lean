import Maths.Reaction.IntermittentData

/-! Removing pointwise rate caps by changing the time variable. -/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators

variable {m : ℕ}

/-- Integrated activity on all sliding windows. Rates can have arbitrarily
high peaks. Only forward values matter. -/
structure ActivityRates (U η : Fin m → ℝ) (τ : ℝ) (k : ℝ → Fin m → ℝ) : Prop where
  nonneg : ∀ᵐ t, 0 ≤ t → ∀ e, 0 ≤ k t e
  lower : ∀ t, 0 ≤ t → ∀ e, η e ≤ ∫ r in t..t + τ, k r e
  upper : ∀ t, 0 ≤ t → ∀ e, (∫ r in t..t + τ, k r e) ≤ U e

/-- In the new time coordinate each cumulative activity is 1-Lipschitz. -/
structure ActivityPrimitives (k : ℝ → Fin m → ℝ) (U η : Fin m → ℝ) (τ : ℝ)
    (u : ℝ ≃o ℝ) (v : ℝ → ℝ) (p : Fin m → ℝ → ℝ) : Prop where
  zero : u 0 = 0
  ge : ∀ t, 0 ≤ t → t ≤ u t
  lip : LipschitzWith 1 u.symm
  ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b
  deriv : ∀ᵐ t, 0 ≤ t → HasDerivAt u (v t) t ∧ 0 ≤ v t ∧ ∀ e, HasDerivAt (p e) (k t e) t
  mono : ∀ e, Monotone (p e)
  inc : ∀ a b, a ≤ b → ∀ e, p e b - p e a ≤ u b - u a
  lower : ∀ a, 0 ≤ a → ∀ e, η e ≤ p e (a + τ) - p e a
  upper : ∀ a, 0 ≤ a → u (a + τ) ≤ u a + (τ + ∑ e, U e)

/-- Relates the original rates to a new bounded schedule and records
the hypotheses needed to transport differential equations back. -/
structure ActivityClock (k k' : ℝ → Fin m → ℝ) (u v : ℝ → ℝ) : Prop where
  zero : u 0 = 0
  ge : ∀ t, 0 ≤ t → t ≤ u t
  ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b
  pull : ∀ P : ℝ → Prop, (∀ᵐ s, P s) → ∀ᵐ t, P (u t)
  deriv : ∀ᵐ t, 0 ≤ t → HasDerivAt u (v t) t ∧ 0 ≤ v t ∧ k t = v t • k' (u t)

theorem massAction_rate_smul {d : ℕ} (source target : Fin m → Fin d → ℕ)
    (k : Fin m → ℝ) (v : ℝ) (x : Fin d → ℝ) :
    massAction source target (v • k) x = v • massAction source target k x := by
  funext i
  simp only [massAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end Maths.Reaction
