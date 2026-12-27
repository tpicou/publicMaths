import Maths.Reaction.IntermittentClockData
import Maths.Reaction.MassActionContinuation

/-! Transport a bounded-rate solution back to the original time variable. -/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators NNReal

variable {d m : ℕ}

/-- A bounded-rate solution is Lipschitz on each compact forward interval.
This justifies absolute continuity after composing with the clock. -/
theorem activity_pullback_bound (source target : Fin m → Fin d → ℕ)
    {k k' : ℝ → Fin m → ℝ} {u : ℝ ≃o ℝ} {v : ℝ → ℝ}
    {C₀ : ℝ≥0} (hc : ActivityClock k k' u v) (hb : ∀ᵐ t, 0 ≤ t → InRateBox 0 (fun _ => (C₀ : ℝ)) (k' t))
    {y : ℝ → Fin d → ℝ}
    (hy : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b)
    (hdy : ∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k' t) (y t)) t) :
    (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval (y ∘ u) a b) ∧
    (∀ᵐ t, 0 ≤ t → HasDerivAt (y ∘ u)
      (massAction source target (k t) (y (u t))) t) := by
  constructor
  · intro a b ha hab
    let T := u b + 1
    have hbt : u b < T := lt_add_one _
    have hT : 0 < T := ((ha.trans hab).trans (hc.ge b (ha.trans hab))).trans_lt hbt
    have hcont : ContinuousOn y (Icc 0 T) := by
      simpa only [uIcc_of_le hT.le] using (hy 0 T le_rfl hT.le).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    let R : ℝ≥0 := ⟨max 0 C, le_max_left _ _⟩
    have hbound (s : ℝ) (hs : s ∈ Ico 0 T) : ‖y s‖ ≤ R :=
      (hC s ⟨hs.1, hs.2.le⟩).trans (le_max_right _ _)
    have hk : ∀ᵐ t, t ∈ Ico 0 T → ‖k' t‖ ≤ (C₀ : ℝ) := by
      filter_upwards [hb] with t ht hmem
      apply (pi_norm_le_iff_of_nonneg C₀.coe_nonneg).mpr
      intro e
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ k' t e from (ht hmem.1 e).1)]
      exact (ht hmem.1 e).2
    obtain ⟨z, L, hz, heq, _⟩ := massAction_bounded_endpoint source target hT C₀ R hk hbound
      (fun s t hs hst _ => hy _ _ hs hst)
      (by filter_upwards [hdy] with t ht hmem; exact ht hmem.1)
    have hlip : LipschitzOnWith L y (Ico 0 T) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro r hr s hs
      rw [heq hr, heq hs]
      exact hz.dist_le_mul _ _
    apply hlip.comp_absolutelyContinuousOnInterval _ (hc.ac a b ha hab)
    rw [uIcc_of_le hab]
    intro t ht
    have ht0 := ha.trans ht.1
    exact ⟨ht0.trans (hc.ge t ht0), (u.monotone ht.2).trans_lt hbt⟩
  · filter_upwards [hc.deriv, hc.pull _ hdy] with t ht hu ht0
    obtain ⟨hd, _, heq⟩ := ht ht0
    rw [heq, massAction_rate_smul]
    exact (hu (ht0.trans (hc.ge t ht0))).scomp t hd

theorem activity_pullback (source target : Fin m → Fin d → ℕ)
    {k k' : ℝ → Fin m → ℝ} {u : ℝ ≃o ℝ} {v : ℝ → ℝ}
    (hc : ActivityClock k k' u v) (hb : ∀ᵐ t, 0 ≤ t → InRateBox 0 1 (k' t))
    {y : ℝ → Fin d → ℝ}
    (hy : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b)
    (hdy : ∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k' t) (y t)) t) :
    (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval (y ∘ u) a b) ∧
    (∀ᵐ t, 0 ≤ t → HasDerivAt (y ∘ u)
      (massAction source target (k t) (y (u t))) t) :=
  activity_pullback_bound source target (C₀ := 1) hc hb hy hdy

end Maths.Reaction
