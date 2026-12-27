import Maths.Reaction.IntermittentClock
import Maths.Reaction.IntermittentPermanence
import Maths.Reaction.IntermittentPrimitives
import Maths.Reaction.IntermittentTransport
import Maths.Reaction.IntermittentUniqueness

/-! # Permanence with only integrated activity bounds

Use the clock u(t) = t + ∑ e, ∫ r in 0..t, k r e on forward time.
Every transformed rate lies in [0,1] almost everywhere. Every transformed
window of length τ + ∑ e, U e contains the image of a full original window.
Since t ≤ u(t), the common entry deadline in this clock also works in
the original time coordinate.
-/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators

/-- A positive lower and a finite upper bound on each edge's activity over
every sliding window suffice, even for unbounded instantaneous rates. -/
theorem endotactic_integrated_permanence {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (hendo : Endotactic source target)
    (c w : Fin d → ℝ) (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i)
    (hcons : ∀ e, (∑ i, w i * reactionVector source target e i) = 0)
    (U η : Fin m → ℝ) (τ : ℝ) (hη : ∀ e, 0 < η e)
    (hηU : ∀ e, η e ≤ U e) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Q : Set (Fin d → ℝ), IsCompact Q → Q ⊆ positiveStoichiometricClass source target c →
        ∃ T : ℝ, 0 ≤ T ∧
          ∀ k : ℝ → Fin m → ℝ, ActivityRates U η τ k →
          ∀ x₀ ∈ Q, ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
            (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
            (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
            (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
            (∀ t, T ≤ t → ∀ i, ε ≤ x t i) ∧
            (∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
              (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
              (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
              ∀ t, 0 ≤ t → y t = x t) := by
  have hU (e : Fin m) := (hη e).trans_le (hηU e)
  let W := τ + ∑ e, U e
  have hW : 0 < W := add_pos_of_pos_of_nonneg hτ (Finset.sum_nonneg fun e _ => (hU e).le)
  have hηW (e : Fin m) : η e ≤ (1 : Fin m → ℝ) e * W := by
    rw [Pi.one_apply, one_mul]
    exact (hηU e).trans ((Finset.single_le_sum (fun j _ => (hU j).le)
      (Finset.mem_univ e)).trans (le_add_of_nonneg_left hτ.le))
  obtain ⟨ε, he, hentry⟩ := endotactic_intermittent_permanence
    source target hendo c w hc hw hcons 1 η W (fun _ => zero_lt_one) hη hηW hW
  refine ⟨ε, he, ?_⟩
  intro Q hQ hQP
  obtain ⟨T, hT, hsolve⟩ := hentry Q hQ hQP
  refine ⟨T, hT, ?_⟩
  intro k hk x₀ hx₀
  obtain ⟨u, v, p, hp⟩ := activity_primitives U η τ k hη hτ hk
  obtain ⟨k', hk', hu⟩ := activity_clock U η τ k hU hτ u v p hp
  obtain ⟨y, hy₀, hy, hdy, hclass, hwithin, _⟩ := hsolve k' hk' x₀ hx₀
  obtain ⟨hx, hdx⟩ := activity_pullback source target hu hk'.box hy hdy
  have hinit : (y ∘ u) 0 = x₀ := by rw [Function.comp_apply, hu.zero, hy₀]
  refine ⟨y ∘ u, hinit, hx, hdx, ?_, ?_, ?_⟩
  · exact fun t ht => hclass _ (ht.trans (hu.ge t ht))
  · exact fun t ht => hwithin _ (ht.trans (hu.ge t (hT.trans ht)))
  · intro z hz₀ hz hdz t ht
    exact activity_unique source target hu hk'.box ht (hz _ _ le_rfl ht) (hx _ _ le_rfl ht)
      hdz hdx (hz₀.trans hinit.symm)

/-- The weakly reversible specialization follows by taking a return path. -/
theorem weaklyReversible_integrated_permanence {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (hweak : WeaklyReversible source target)
    (c w : Fin d → ℝ) (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i)
    (hcons : ∀ e, (∑ i, w i * reactionVector source target e i) = 0)
    (U η : Fin m → ℝ) (τ : ℝ) (hη : ∀ e, 0 < η e)
    (hηU : ∀ e, η e ≤ U e) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Q : Set (Fin d → ℝ), IsCompact Q → Q ⊆ positiveStoichiometricClass source target c →
        ∃ T : ℝ, 0 ≤ T ∧
          ∀ k : ℝ → Fin m → ℝ, ActivityRates U η τ k →
          ∀ x₀ ∈ Q, ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
            (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
            (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
            (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
            (∀ t, T ≤ t → ∀ i, ε ≤ x t i) ∧
            (∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
              (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
              (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
              ∀ t, 0 ≤ t → y t = x t) :=
  endotactic_integrated_permanence source target hweak.endotactic
    c w hc hw hcons U η τ hη hηU hτ

end Maths.Reaction
