import Maths.Reaction.IntermittentClockData
import Mathlib.Analysis.SpecificLimits.Basic

/-! Unit-area pulses with finite total active time. -/

namespace Maths.Reaction

open Set Filter MeasureTheory

/-- On the integer cell starting at `n ≥ 1`, the rate is `2^n` for the
first `(1/2)^n` units of time, and zero on the rest of the cell. -/
noncomputable def shortPulses (t : ℝ) : ℝ :=
  if 1 ≤ t ∧ t < (⌊t⌋₊ : ℝ) + (1 / 2 : ℝ) ^ ⌊t⌋₊ then (2 : ℝ) ^ ⌊t⌋₊ else 0

theorem shortPulses_nonneg (t : ℝ) : 0 ≤ shortPulses t := by
  unfold shortPulses
  split <;> positivity

private noncomputable def pulseInterval (n : ℕ) : Set ℝ := Ico (n : ℝ) (n + (1 / 2 : ℝ) ^ n)

private theorem pulse_subset_cell (n : ℕ) :
    pulseInterval n ⊆ Ico (n : ℝ) (n + 1) :=
  Ico_subset_Ico le_rfl (add_le_add_right
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) _)

private theorem pulse_floor {t : ℝ} {n : ℕ} (ht : t ∈ pulseInterval n) : ⌊t⌋₊ = n :=
  (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans ht.1)).mpr (pulse_subset_cell n ht)

theorem shortPulses_on {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Ico (n : ℝ) (n + (1 / 2 : ℝ) ^ n)) : shortPulses t = 2 ^ n := by
  have h1 : (1 : ℝ) ≤ t := le_trans (by exact_mod_cast hn) ht.1
  unfold shortPulses
  rw [pulse_floor ht, ite_eq_left ⟨h1, ht.2⟩]

theorem shortPulses_pos_set :
    {t | 0 < shortPulses t} =
      ⋃ n : ℕ, Ico ((n + 1 : ℕ) : ℝ) (↑(n + 1 : ℕ) + (1 / 2 : ℝ) ^ (n + 1)) := by
  ext t
  rw [mem_ofPred_eq, mem_iUnion]
  constructor
  · intro h
    unfold shortPulses at h
    split at h
    · rename_i ht
      have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht.1)
      obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      refine ⟨n, ?_⟩
      rw [show n + 1 = ⌊t⌋₊ from he.symm]
      exact ⟨Nat.floor_le (by linarith [ht.1]), ht.2⟩
    · exact (lt_irrefl _ h).elim
  · rintro ⟨n, ht⟩
    rw [shortPulses_on (Nat.succ_pos n) ht]
    positivity

theorem shortPulses_off {t : ℝ}
    (ht : ∀ n : ℕ, 1 ≤ n → t ∉ Ico (n : ℝ) (n + (1 / 2 : ℝ) ^ n)) :
    shortPulses t = 0 := by
  refine le_antisymm (not_lt.mp ?_) (shortPulses_nonneg t)
  intro h
  have hmem : t ∈ {s | 0 < shortPulses s} := h
  rw [shortPulses_pos_set, mem_iUnion] at hmem
  obtain ⟨n, hn⟩ := hmem
  exact ht (n + 1) (Nat.succ_pos n) hn

/-- The length of the entire active set is the sum of a geometric series. -/
theorem shortPulses_volume : volume {t | 0 < shortPulses t} = 1 := by
  have hd : Pairwise (fun i j : ℕ => Disjoint (pulseInterval (i + 1)) (pulseInterval (j + 1))) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun t hi hj =>
      hij (Nat.succ.inj ((pulse_floor hi).symm.trans (pulse_floor hj)))
  have hs : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    simpa [pow_succ] using hasSum_geometric_two.mul_right (1 / 2 : ℝ)
  rw [shortPulses_pos_set]
  change volume (⋃ n : ℕ, pulseInterval (n + 1)) = 1
  rw [measure_iUnion hd (fun _ => measurableSet_Ico)]
  simp only [pulseInterval, Real.volume_Ico, add_sub_cancel_left]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq,
    ENNReal.ofReal_one]

theorem shortPulses_measurable : Measurable shortPulses := by
  have hf : Measurable (fun t : ℝ => ⌊t⌋₊) := Nat.floor_mono.measurable
  unfold shortPulses
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hf).add
        ((measurable_of_countable (fun n : ℕ => (1 / 2 : ℝ) ^ n)).comp hf)))
  · exact (measurable_of_countable (fun n : ℕ => (2 : ℝ) ^ n)).comp hf

/-- Each unit cell from time one onwards carries one unit of activity. -/
theorem shortPulses_cell (n : ℕ) :
    IntervalIntegrable shortPulses volume (n : ℝ) (n + 1) ∧
      (∫ t in (n : ℝ)..(n + 1), shortPulses t) = if n = 0 then 0 else 1 := by
  let c := if n = 0 then (0 : ℝ) else (2 : ℝ) ^ n
  have he : EqOn shortPulses ((pulseInterval n).indicator (fun _ => c))
      (Ico (n : ℝ) (n + 1)) := by
    intro t ht
    by_cases hn : n = 0
    · subst n
      have ht' : t < 1 := by simpa using ht.2
      simp [shortPulses, ht'.not_ge, c]
    have h1 : (1 : ℝ) ≤ t := le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) ht.1
    have hf := (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans ht.1)).mpr ht
    simp [shortPulses, hf, h1, indicator, pulseInterval, ht.1, c, hn]
  have hle : (n : ℝ) ≤ n + 1 := by linarith
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle, IntegrableOn,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    have hc : IntegrableOn (fun _ => c) (Ico (n : ℝ) (n + 1)) volume :=
      integrableOn_const measure_Ico_lt_top.ne
    exact (hc.indicator (show MeasurableSet (pulseInterval n) from measurableSet_Ico)).congr_fun
      he.symm measurableSet_Ico
  · rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico he,
      setIntegral_indicator (show MeasurableSet (pulseInterval n) from measurableSet_Ico),
      inter_eq_self_of_subset_right (pulse_subset_cell n), setIntegral_const,
      pulseInterval, Real.volume_real_Ico_of_le (by simp), add_sub_cancel_left,
      smul_eq_mul]
    by_cases hn : n = 0
    · simp [hn, c]
    · simp [hn, c, one_div, inv_pow]

/-- Every forward window of length two contains a full occupied cell and
lies in three consecutive cells. -/
theorem shortPulses_window (s : ℝ) (hs : 0 ≤ s) :
    IntervalIntegrable shortPulses volume s (s + 2) ∧
      (∫ t in s..s + 2, shortPulses t) ∈ Icc (1 : ℝ) 3 := by
  let n := ⌊s⌋₊
  have hn : (n : ℝ) ≤ s := Nat.floor_le hs
  have hs' : s < (n : ℝ) + 1 := Nat.lt_floor_add_one s
  obtain ⟨h₀, h₀'⟩ := shortPulses_cell n
  have cells (j : ℕ) :
      IntervalIntegrable shortPulses volume ((j : ℝ) + 1) (j + 1 + 1) ∧
        (∫ t in ((j : ℝ) + 1)..(j + 1 + 1), shortPulses t) = 1 := by
    simpa using shortPulses_cell (j + 1)
  obtain ⟨h₁, h₁'⟩ := cells n
  have h₂ := cells (n + 1)
  rw [Nat.cast_add, Nat.cast_one] at h₂
  have hall := (h₀.trans h₁).trans h₂.1
  have hI : IntervalIntegrable shortPulses volume s (s + 2) := by
    apply hall.mono_set
    rw [uIcc_of_le (by linarith : s ≤ s + 2), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hn (by linarith)
  have hnn (a b : ℝ) : 0 ≤ᵐ[volume.restrict (Ioc a b)] shortPulses :=
    Eventually.of_forall shortPulses_nonneg
  refine ⟨hI, ?_, ?_⟩
  · rw [← h₁']
    exact intervalIntegral.integral_mono_interval hs'.le (by linarith) (by linarith) (hnn _ _) hI
  · refine (intervalIntegral.integral_mono_interval hn (by linarith) (by linarith)
      (hnn _ _) hall).trans ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (h₀.trans h₁) h₂.1,
      ← intervalIntegral.integral_add_adjacent_intervals h₀ h₁, h₀', h₁', h₂.2]
    split <;> norm_num

/-- Use the same rate on all reactions, in particular on both edges of a pair. -/
theorem shortPulses_activity {m : ℕ} :
    ActivityRates (fun _ : Fin m => 3) 1 2 (fun t _ => shortPulses t) where
  nonneg := Eventually.of_forall fun t _ _ => shortPulses_nonneg t
  lower := fun t ht _ => (shortPulses_window t ht).2.1
  upper := fun t ht _ => (shortPulses_window t ht).2.2

end Maths.Reaction
