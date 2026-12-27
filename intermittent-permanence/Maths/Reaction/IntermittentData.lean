import Maths.Reaction.Conservation

/-! Shared hypotheses for the intermittent-rate argument. -/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators

variable {d m : ℕ}

/-- Each reaction may be switched off independently. -/
structure WindowRates (M η : Fin m → ℝ) (τ : ℝ) (k : ℝ → Fin m → ℝ) : Prop where
  meas : AEStronglyMeasurable k volume
  box : ∀ᵐ t, 0 ≤ t → InRateBox 0 M (k t)
  lower : ∀ t, 0 ≤ t → ∀ e, η e ≤ ∫ r in t..t + τ, k r e

/-- A bounded trajectory on forward time. -/
structure WindowPath (source target : Fin m → Fin d → ℕ) (B : ℝ)
    (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ) : Prop where
  ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b
  ode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t
  pos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i
  bound : ∀ t, 0 ≤ t → ∀ i, x t i ≤ B

def Retains (x : ℝ → Fin d → ℝ) (τ G : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ s + ((d : ℝ) + 1) * τ →
    ∀ i, x s i ≤ G * x t i

def Produces (source target : Fin m → Fin d → ℕ) (x : ℝ → Fin d → ℝ) (τ G : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ e i, source e i < target e i →
    (∏ j, x s j ^ source e j) ≤ G * x (s + τ) i

def TailBound (source target : Fin m → Fin d → ℕ) (x : ℝ → Fin d → ℝ) (τ G : ℝ) : Prop :=
  ∀ (s : ℝ), 0 ≤ s → ∀ (S : Finset (Fin d)) (L : ℝ), 0 ≤ L →
    (∀ r ∈ Icc s (s + ((d : ℝ) + 1) * τ), ∀ i ∈ S, ∀ e, source e i < target e i →
      (∀ j ∈ S, source e j = 0) → (∏ j, x r j ^ source e j) ≤ L) →
    ∀ r ∈ Icc s (s + ((d : ℝ) + 1) * τ), (∑ i ∈ S, x r i) ≤ G * ((∑ i ∈ S, x s i) + L)

def WindowRatio (x : ℝ → Fin d → ℝ) (τ R : ℝ) : Prop :=
  ∀ t : ℝ, (d : ℝ) * τ ≤ t → ∀ r ∈ Icc t (t + τ), ∀ s ∈ Icc t (t + τ),
    ∀ i, x r i ≤ R * x s i

end Maths.Reaction
