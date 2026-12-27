import Maths.Reaction.IntermittentAbsorption
import Maths.Reaction.IntermittentAverage
import Maths.Reaction.IntermittentComparison
import Maths.Reaction.IntermittentGlobal
import Maths.Reaction.IntermittentProduction
import Maths.Reaction.IntermittentTail

/-! # Permanence with independently intermittent rates

After a delay of d windows, the concentrations throughout one window
are comparable. Averaging the actual fluxes then gives a trajectory of
the same network with uniformly positive effective rates.
-/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators

variable {d m : ℕ}

/-- The delayed comparison needs boundedness but no graph hypothesis. -/
theorem window_comparison (source target : Fin m → Fin d → ℕ)
    (M η : Fin m → ℝ) (τ B : ℝ) (hM : ∀ e, 0 < M e) (hη : ∀ e, 0 < η e)
    (hτ : 0 < τ) (hB : 1 ≤ B) :
    ∃ G R : ℝ, 1 ≤ G ∧ 1 ≤ R ∧ ∀ (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ),
      WindowRates M η τ k → WindowPath source target B k x → Retains x τ G ∧ WindowRatio x τ R := by
  obtain ⟨A, hA, hp⟩ := window_production source target M η τ B hM hη hτ hB
  obtain ⟨C, _, ht⟩ := window_tail source target M η τ B hM hB
  let G := max A C
  have hAG : A ≤ G := le_max_left _ _
  have hCG : C ≤ G := le_max_right _ _
  obtain ⟨R, hR, hratio⟩ := windowRatio_of_bounds source target τ G hτ (hA.trans hAG)
  refine ⟨A, R, hA, hR, ?_⟩
  intro k x hk hx
  obtain ⟨hret, hprod⟩ := hp k x hk hx
  refine ⟨hret, hratio x hx.pos ?_ ?_ ?_⟩
  · intro s t hs hst hend i
    exact (hret s t hs hst hend i).trans
      (mul_le_mul_of_nonneg_right hAG (hx.pos t (hs.trans hst) i).le)
  · intro s hs e i he
    exact (hprod s hs e i he).trans
      (mul_le_mul_of_nonneg_right hAG (hx.pos _ (add_nonneg hs hτ.le) i).le)
  · intro s hs S L hL hin r hr
    exact (ht k x hk hx s hs S L hL hin r hr).trans
      (mul_le_mul_of_nonneg_right hCG
        (add_nonneg (Finset.sum_nonneg (fun i _ => (hx.pos s hs i).le)) hL))

/-- The intermittent-rate question (IP). Fix the network, a positive
conservation vector, a positive class, the rate caps, and the minimum
activity of each edge on each sliding window. A single positive floor
works for every compact set of initial conditions. Entry time can depend
on that set and is uniform over schedules and points of the set.
Existence, class preservation and forward uniqueness are conclusions. -/
theorem endotactic_intermittent_permanence
    (source target : Fin m → Fin d → ℕ) (hendo : Endotactic source target)
    (c w : Fin d → ℝ) (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i)
    (hcons : ∀ e, (∑ i, w i * reactionVector source target e i) = 0)
    (M η : Fin m → ℝ) (τ : ℝ) (hM : ∀ e, 0 < M e) (hη : ∀ e, 0 < η e)
    (hηM : ∀ e, η e ≤ M e * τ) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Q : Set (Fin d → ℝ), IsCompact Q → Q ⊆ positiveStoichiometricClass source target c →
        ∃ T : ℝ, 0 ≤ T ∧
          ∀ k : ℝ → Fin m → ℝ, WindowRates M η τ k →
          ∀ x₀ ∈ Q, ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
            (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
            (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
            (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
            (∀ t, T ≤ t → ∀ i, ε ≤ x t i) ∧
            (∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
              (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
              (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
              ∀ t, 0 ≤ t → y t = x t) := by
  obtain ⟨B, hB, hglobal⟩ := window_global source target M η τ c w hc hw hcons hM
  obtain ⟨G, R, hG, hR, hcmp⟩ := window_comparison source target M η τ B hM hη hτ hB
  obtain ⟨lo, hi, hlo, hbox, havg⟩ :=
    window_average source target M η τ B R hM hη hηM hτ hB hR
  obtain ⟨ε, he, habs⟩ := endotactic_window_absorption source target hendo lo hi hlo hbox c hc
  have hG0 := zero_lt_one.trans_le hG
  have hR0 := zero_lt_one.trans_le hR
  refine ⟨ε / R, div_pos he hR0, ?_⟩
  intro Q hQ hQP
  -- Enclose all initial averages before selecting a schedule or initial point.
  obtain ⟨δ, hδ, _, hQδ⟩ := compact_positive_coordinate_bounds hQ (fun _ hz => (hQP hz).1)
  let L : Fin d → ℝ := fun _ => δ / (G * R)
  let U : Fin d → ℝ := fun _ => R * B
  obtain ⟨T, hT, hbound⟩ := habs (Icc L U) isCompact_Icc
    (fun _ hz i => (div_pos hδ (mul_pos hG0 hR0)).trans_le (hz.1 i))
  let D := (d : ℝ) * τ
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) hτ.le
  refine ⟨D + T, add_nonneg hD hT, ?_⟩
  intro k hk x₀ hx₀
  obtain ⟨x, hinit, hx, hclass, huniq⟩ := hglobal k hk x₀ (hQP hx₀)
  refine ⟨x, hinit, hx.ac, hx.ode, hclass, ?_, huniq⟩
  obtain ⟨hret, hratio⟩ := hcmp k x hk hx
  obtain ⟨k', z, hk', hac, hode, hz, hzx⟩ := havg c k x hk hx hclass hratio
  have hstart (i : Fin d) : z 0 i ≤ R * x D i ∧ x D i ≤ R * z 0 i := by
    simpa only [D, add_zero] using hzx 0 le_rfl i
  have hI : z 0 ∈ Icc L U := by
    constructor
    · intro i
      have htime : D ≤ 0 + ((d : ℝ) + 1) * τ := by
        rw [add_mul, zero_add, one_mul]
        exact le_add_of_nonneg_right hτ.le
      apply (div_le_iff₀' (mul_pos hG0 hR0)).mpr
      rw [mul_assoc]
      calc
        δ ≤ x 0 i := by rw [hinit]; exact (hQδ _ hx₀ i).1
        _ ≤ G * x D i := hret 0 D le_rfl hD htime i
        _ ≤ G * (R * z 0 i) := mul_le_mul_of_nonneg_left (hstart i).2 hG0.le
    · intro i
      exact (hstart i).1.trans (mul_le_mul_of_nonneg_left (hx.bound D hD i) hR0.le)
  intro t ht i
  have htD : T ≤ t - D := by linarith
  have hlow := hbound k' z hk' hac hode hz hI (t-D) htD i
  apply (div_le_iff₀' hR0).mpr
  have hcomp := (hzx (t-D) (hT.trans htD) i).1
  rw [show (d : ℝ)*τ + (t-D) = t from add_sub_cancel _ _] at hcomp
  exact hlow.trans hcomp

/-- The weakly reversible specialization follows by taking a return path. -/
theorem weaklyReversible_intermittent_permanence
    (source target : Fin m → Fin d → ℕ) (hweak : WeaklyReversible source target)
    (c w : Fin d → ℝ) (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i)
    (hcons : ∀ e, (∑ i, w i * reactionVector source target e i) = 0)
    (M η : Fin m → ℝ) (τ : ℝ) (hM : ∀ e, 0 < M e) (hη : ∀ e, 0 < η e)
    (hηM : ∀ e, η e ≤ M e * τ) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Q : Set (Fin d → ℝ), IsCompact Q → Q ⊆ positiveStoichiometricClass source target c →
        ∃ T : ℝ, 0 ≤ T ∧
          ∀ k : ℝ → Fin m → ℝ, WindowRates M η τ k →
          ∀ x₀ ∈ Q, ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
            (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
            (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
            (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
            (∀ t, T ≤ t → ∀ i, ε ≤ x t i) ∧
            (∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
              (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
              (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
              ∀ t, 0 ≤ t → y t = x t) :=
  endotactic_intermittent_permanence source target hweak.endotactic
    c w hc hw hcons M η τ hM hη hηM hτ

end Maths.Reaction
