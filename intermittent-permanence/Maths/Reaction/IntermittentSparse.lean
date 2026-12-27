import Maths.Reaction.IntermittentSwitch

/-! Unit pulses at the positive integer squares and the reversible pair. -/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators ENNReal

/-- Index zero denotes the first pulse, starting at time one. -/
def squareSlot (n : ℕ) : Set ℝ :=
  Ico (((n : ℝ) + 1)^2) (((n : ℝ) + 1)^2 + 1)

noncomputable def squarePulses : ℝ → ℝ :=
  (⋃ n : ℕ, squareSlot n).indicator (fun _ => 1)

theorem squarePulses_measurable : Measurable squarePulses :=
  measurable_const.indicator (MeasurableSet.iUnion fun _ => measurableSet_Ico)

theorem squarePulses_binary (t : ℝ) : squarePulses t = 0 ∨ squarePulses t = 1 := by
  unfold squarePulses Set.indicator
  split <;> simp

theorem squarePulses_one_iff (t : ℝ) :
    squarePulses t = 1 ↔ ∃ n : ℕ, 1 ≤ n ∧ t ∈ Ico ((n : ℝ)^2) ((n : ℝ)^2 + 1) := by
  constructor
  · intro ht
    have hm : t ∈ ⋃ n, squareSlot n := by
      by_contra hn
      simp [squarePulses, hn] at ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp hm
    exact ⟨n+1, Nat.succ_pos n, by simpa only [squareSlot, Nat.cast_succ] using hn⟩
  · rintro ⟨_ | n, hpos, hn⟩
    · omega
    · apply Set.indicator_of_mem
      exact mem_iUnion.mpr ⟨n, by simpa only [squareSlot, Nat.cast_succ] using hn⟩

private theorem squareSlot_disjoint {n m : ℕ} (h : n < m) :
    Disjoint (squareSlot n) (squareSlot m) := by
  have hm : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
  have hs : ((n : ℝ) + 1)^2 ≤ (m : ℝ)^2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hm
  apply Set.disjoint_left.mpr
  intro t ht ht'
  have hsep : ((n : ℝ) + 1)^2 + 1 ≤ ((m : ℝ) + 1)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact (ht.2.trans_le hsep).not_ge ht'.1

/-- Infinitely many disjoint intervals each contribute one unit of active time. -/
theorem squarePulses_positive_volume : volume {t : ℝ | 0 ≤ t ∧ 0 < squarePulses t} = ∞ := by
  have heq : {t : ℝ | 0 ≤ t ∧ 0 < squarePulses t} = ⋃ n, squareSlot n := by
    ext t
    constructor
    · intro ht
      by_contra hn
      have h := ht.2
      simp [squarePulses, hn] at h
    · intro ht
      have he : squarePulses t = 1 := Set.indicator_of_mem ht _
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      exact ⟨(sq_nonneg _).trans hn.1, he.symm ▸ zero_lt_one⟩
  have hd : Pairwise (Function.onFun Disjoint squareSlot) := by
    intro n m h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact squareSlot_disjoint hlt
    · exact (squareSlot_disjoint hgt).symm
  have hvol (n : ℕ) : volume (squareSlot n) = 1 := by
    simp [squareSlot, Real.volume_Ico]
  rw [heq, measure_iUnion hd (fun _ => measurableSet_Ico)]
  simp only [hvol]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- Past any prescribed time, a closed window of any specified length
fits strictly before the next pulse. -/
theorem squarePulses_gap (s : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ a : ℝ, 0 ≤ a ∧ s ≤ a ∧ (∀ t ∈ Icc a (a + τ), squarePulses t = 0) ∧
      (∫ t in a..a + τ, squarePulses t) = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max s τ)
  obtain ⟨hs, hlen⟩ := max_lt_iff.mp hn
  let a := ((n : ℝ) + 1)^2 + 1
  have hgap : ∀ t ∈ Icc a (a + τ), squarePulses t = 0 := by
    intro t ht
    apply Set.indicator_of_notMem
    rintro h
    obtain ⟨m, hm⟩ := mem_iUnion.mp h
    rcases le_or_gt m n with hmn | hnm
    · have hle : ((m : ℝ) + 1)^2 ≤ ((n : ℝ) + 1)^2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hmn)
      exact (hm.2.trans_le (add_le_add hle le_rfl)).not_ge ht.1
    · have hle : ((n : ℝ) + 2)^2 ≤ ((m : ℝ) + 1)^2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hnm)
      have hlt : a + τ < ((n : ℝ) + 2)^2 := by unfold a; nlinarith
      exact (ht.2.trans_lt (hlt.trans_le hle)).not_ge hm.1
  refine ⟨a, by unfold a; positivity, by unfold a; nlinarith, hgap, ?_⟩
  have heq : EqOn squarePulses (fun _ => 0) (uIcc a (a + τ)) := by
    rw [uIcc_of_le (le_add_of_nonneg_right hτ.le)]
    exact hgap
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

/-- No positive uniform lower bound works on sliding windows of fixed length. -/
theorem squarePulses_no_floor {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) :
    ¬ ∀ a : ℝ, 0 ≤ a → η ≤ ∫ t in a..a + τ, squarePulses t := by
  intro h
  obtain ⟨a, ha, _, _, hzero⟩ := squarePulses_gap 0 hτ
  exact hη.not_ge ((h a ha).trans hzero.le)

open IntermittentSwitch

/-- At unit concentrations the two fluxes equal the common rate.
They cancel pointwise, even at a switch. -/
theorem equal_rates_constant (k : ℝ → ℝ) :
    (∀ a b : ℝ, AbsolutelyContinuousOnInterval (fun _ => (1 : Fin 2 → ℝ)) a b) ∧
    (∀ t, HasDerivAt (fun _ => (1 : Fin 2 → ℝ))
      (massAction source target (fun _ => k t) 1) t) ∧
    (∀ t (e : Fin 2), k t * (∏ i, (1 : ℝ) ^ source e i) = k t) := by
  refine ⟨fun _ _ => contDiff_const.contDiffOn.absolutelyContinuousOnInterval, ?_, ?_⟩
  · intro t
    have h : massAction source target (fun _ => k t) 1 = 0 := by
      funext i
      fin_cases i <;> simp [massAction, source, target, Fin.sum_univ_two]
    rw [h]
    exact hasDerivAt_const t _
  · simp

end Maths.Reaction
