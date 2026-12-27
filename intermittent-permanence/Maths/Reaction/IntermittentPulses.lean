import Maths.Reaction.IntermittentPeriod

/-! In each unit period the four edges run separately in reverse order. -/

namespace Maths.Reaction

open Set Filter MeasureTheory

/-- Edge 3 is active during the first quarter and edge 0 during the last.
The half-open slots choose a single edge even at switching times. -/
noncomputable def reversePulses (t : ℝ) (e : Fin 4) : ℝ :=
  if Int.fract t ∈ Ico ((3 - (e.val : ℝ)) / 4) ((4 - (e.val : ℝ)) / 4) then 1 else 0

theorem reversePulses_periodic : Function.Periodic reversePulses 1 := by
  intro t
  funext e
  unfold reversePulses
  rw [Int.fract_add_one]

theorem reversePulses_box (t : ℝ) : InRateBox 0 1 (reversePulses t) := by
  intro e
  simp only [reversePulses, Pi.zero_apply, Pi.one_apply]
  split <;> norm_num

theorem reversePulses_measurable : Measurable reversePulses := by
  have hfract : Measurable (Int.fract : ℝ → ℝ) := by
    intro S hS
    rw [Int.preimage_fract]
    exact MeasurableSet.iUnion fun _ => measurable_id.sub_const _ (hS.inter measurableSet_Ico)
  apply Measurable.of_eval
  intro e
  exact Measurable.ite (hfract measurableSet_Ico) measurable_const measurable_const

/-- The integral on the first period is the length of the active slot. -/
theorem reversePulses_integral (e : Fin 4) :
    (∫ t in (0 : ℝ)..1, reversePulses t e) = 1 / 4 := by
  let a := (3 - (e.val : ℝ)) / 4
  let b := (4 - (e.val : ℝ)) / 4
  have he : (e.val : ℝ) ≤ 3 := by exact_mod_cast (show e.val ≤ 3 by omega)
  have hsub : Ico a b ⊆ Ico (0 : ℝ) 1 := by
    apply Ico_subset_Ico
    · unfold a
      linarith
    · unfold b
      linarith [Nat.cast_nonneg (α := ℝ) e.val]
  have heq : EqOn (fun t => reversePulses t e)
      ((Ico a b).indicator (fun _ => (1 : ℝ))) (Ico 0 1) := by
    intro t ht
    simp only [reversePulses, Int.fract_eq_self.mpr ht, Set.indicator, a, b]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico heq, setIntegral_indicator measurableSet_Ico,
    inter_eq_self_of_subset_right hsub, setIntegral_const, Real.volume_real_Ico,
    smul_eq_mul, mul_one, show b - a = 1 / 4 by unfold b a; ring]
  norm_num

theorem reversePulses_activity :
    ActivityRates (fun _ => 1 / 4) (fun _ => 1 / 4) 1 reversePulses :=
  periodic_activity_rates zero_lt_one
    (Eventually.of_forall fun t _ e => (reversePulses_box t e).1)
    (Eventually.of_forall fun t _ => reversePulses_periodic t)
    (fun _ => by norm_num) reversePulses_integral

theorem reversePulses_window :
    WindowRates 1 (fun _ => 1 / 4) 1 reversePulses :=
  ⟨reversePulses_measurable.aestronglyMeasurable,
    Eventually.of_forall fun t _ => reversePulses_box t, reversePulses_activity.lower⟩

/-- Every translated unit window has the same activity, including windows
whose endpoints fall inside a pulse. -/
theorem reversePulses_sliding (s : ℝ) (e : Fin 4) :
    (∫ t in s..s + 1, reversePulses t e) = 1 / 4 := by
  have hs := Int.fract_nonneg s
  have h := le_antisymm (reversePulses_activity.upper _ hs e)
    (reversePulses_activity.lower _ hs e)
  have heq : (fun t => reversePulses t e) =
      (fun t => reversePulses (t + (⌊s⌋ : ℝ)) e) := by
    funext t
    simp only [reversePulses, Int.fract_add_intCast]
  rw [heq, intervalIntegral.integral_comp_add_right (f := fun t => reversePulses t e),
    Int.fract_add_floor, add_right_comm, Int.fract_add_floor] at h
  exact h

end Maths.Reaction
