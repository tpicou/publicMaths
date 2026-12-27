import Maths.Reaction.IntermittentData
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
## A ⇌ B with disjoint morning and afternoon activity

One day suffices both for the lower bound on the reverse flux and for the
failure of forward invariance. Coordinate zero is A and coordinate one is B.
-/

namespace Maths.Reaction.IntermittentSwitch

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

def source : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]
def target : Fin 2 → Fin 2 → ℕ := ![![0, 1], ![1, 0]]

def morning (x : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![x 0 * Real.exp (-t), x 0 + x 1 - x 0 * Real.exp (-t)]

def afternoon (z : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![z 0 + z 1 - z 1 * Real.exp (1-t), z 1 * Real.exp (1-t)]

def day (x : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 1 then morning x t else afternoon (morning x 1) t

def rates (t : ℝ) : Fin 2 → ℝ := if t ≤ 1 then ![1, 0] else ![0, 1]

theorem morning_ode (x : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (morning x) (massAction source target ![1, 0] (morning x t)) t := by
  have h : HasDerivAt (fun s : ℝ => x 0 * Real.exp (-s)) (-(x 0 * Real.exp (-t))) t := by
    simpa using (hasDerivAt_id' t).neg.exp.const_mul (x 0)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [morning, massAction, source, target, Fin.sum_univ_two, Fin.prod_univ_two] using h
  · simpa [morning, massAction, source, target, Fin.sum_univ_two, Fin.prod_univ_two]
      using h.const_sub (x 0 + x 1)

theorem afternoon_ode (z : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (afternoon z) (massAction source target ![0, 1] (afternoon z t)) t := by
  have h : HasDerivAt (fun s : ℝ => z 1 * Real.exp (1-s)) (-(z 1 * Real.exp (1-t))) t := by
    simpa using ((hasDerivAt_id' t).const_sub 1).exp.const_mul (z 1)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [afternoon, massAction, source, target, Fin.sum_univ_two, Fin.prod_univ_two]
      using h.const_sub (z 0 + z 1)
  · simpa [afternoon, massAction, source, target, Fin.sum_univ_two, Fin.prod_univ_two] using h

theorem day_initial (x : Fin 2 → ℝ) : day x 0 = x := by
  funext i
  fin_cases i <;> simp [day, morning]

theorem afternoon_initial (z : Fin 2 → ℝ) : afternoon z 1 = z := by
  funext i
  fin_cases i <;> simp [afternoon]

theorem day_afternoon (x : Fin 2 → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    day x t = afternoon (morning x 1) t := by
  rcases ht.eq_or_lt with rfl | h
  · simp [day, afternoon_initial]
  · simp [day, not_le.mpr h]

theorem day_ode (x : Fin 2 → ℝ) :
    ∀ᵐ t, HasDerivAt (day x) (massAction source target (rates t) (day x t)) t := by
  have hn : ∀ᵐ t : ℝ, t ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · rw [show rates t = ![1, 0] by simp [rates, h.le],
      show day x t = morning x t by simp [day, h.le]]
    apply (morning_ode x t).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with s hs
    simp [day, le_of_lt (show s < 1 from hs)]
  · rw [show rates t = ![0, 1] by simp [rates, not_le.mpr h], day_afternoon x h.le]
    apply (afternoon_ode (morning x 1) t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact day_afternoon x (le_of_lt hs)

private theorem morning_smooth (x : Fin 2 → ℝ) : ContDiff ℝ 1 (morning x) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [morning] <;> fun_prop

private theorem afternoon_smooth (z : Fin 2 → ℝ) : ContDiff ℝ 1 (afternoon z) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [afternoon] <;> fun_prop

/-- Clamp the two smooth pieces at noon and subtract their common value. -/
theorem day_ac (x : Fin 2 → ℝ) : AbsolutelyContinuousOnInterval (day x) 0 2 := by
  let z := morning x 1
  have hcomp (f : ℝ → Fin 2 → ℝ) (hf : ContDiff ℝ 1 f) (g : ℝ → ℝ)
      (hg : LipschitzWith 1 g) (hm : MapsTo g (uIcc 0 2) (uIcc 0 2)) :
      AbsolutelyContinuousOnInterval (f ∘ g) 0 2 := by
    obtain ⟨L, hL⟩ := (hf.contDiffOn (s := uIcc 0 2)).exists_lipschitzOnWith
      (by decide) (convex_Icc _ _) isCompact_Icc
    exact hL.comp_absolutelyContinuousOnInterval hm
      hg.lipschitzOnWith.absolutelyContinuousOnInterval
  have hm := hcomp _ (morning_smooth x) (fun t => min t 1) (LipschitzWith.id.min_const 1)
    (by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
      exact fun t ht => ⟨le_min ht.1 zero_le_one, (min_le_left _ _).trans ht.2⟩)
  have ha := hcomp _ (afternoon_smooth z) (fun t => max t 1) (LipschitzWith.id.max_const 1)
    (by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
      exact fun t ht => ⟨ht.1.trans (le_max_left _ _), max_le ht.2 (by norm_num)⟩)
  have hz : AbsolutelyContinuousOnInterval (fun _ => z) 0 2 :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  apply ((hm.add ha).sub hz).congr
  intro t _
  change morning x (min t 1) + afternoon z (max t 1) - z = day x t
  rcases le_total t 1 with ht | ht
  · simp [afternoon_initial, day, ht]
  · rw [min_eq_right ht, max_eq_left ht, day_afternoon x ht]
    exact add_sub_cancel_left _ _

/-- Even one morning rules out forward invariance of a nonempty compact
positive set, independently of its shape and of the conserved total. -/
theorem leaves_compact {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hpos : ∀ x ∈ K, 0 < x 0) :
    ∃ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1, day x t ∉ K := by
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne (continuous_apply 0).continuousOn
  refine ⟨x, hx, ?_⟩
  intro t ht hmem
  have hle : x 0 ≤ day x t 0 := hmin hmem
  have hlt : x 0 * Real.exp (-t) < x 0 :=
    mul_lt_of_lt_one_right (hpos x hx) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1))
  exact hlt.not_ge (by simpa [day, ht.2, morning] using hle)

theorem no_invariant {c : Fin 2 → ℝ} {K : Set (Fin 2 → ℝ)}
    (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ positiveStoichiometricClass source target c) :
    ¬ ∀ x ∈ K, ∀ t ∈ Ioo (0 : ℝ) 1, morning x t ∈ K := by
  obtain ⟨x, hx, hleave⟩ := leaves_compact hK hne (fun x hx => (hsub hx).1 0)
  intro hinv
  have ht : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  apply hleave _ ⟨ht.1, ht.2.le⟩
  rw [show day x (1/2) = morning x (1/2) by norm_num [day]]
  exact hinv x hx _ ht

def start (δ : ℝ) : Fin 2 → ℝ := ![1-δ, δ]

theorem noon (δ : ℝ) :
    day (start δ) 1 1 = 1 - (1-δ) * Real.exp (-1) := by
  simp [day, morning, start]

/-- The actual reverse flux over the second half of the day. -/
theorem afternoon_integral (x : Fin 2 → ℝ) :
    (∫ t in (1:ℝ)..2, day x t 1) = day x 1 1 * (1 - Real.exp (-1)) := by
  let z := morning x 1
  have heq : (∫ t in (1:ℝ)..2, day x t 1) = ∫ t in (1:ℝ)..2, afternoon z t 1 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ht
    exact congrFun (day_afternoon x ht.1) 1
  have hd (t : ℝ) : HasDerivAt (fun s => afternoon z s 0) (afternoon z t 1) t := by
    simpa [massAction, source, target, Fin.sum_univ_two, Fin.prod_univ_two]
      using (hasDerivAt_pi.mp (afternoon_ode z t) 0)
  have hc : Continuous (fun t => afternoon z t 1) :=
    (continuous_apply 1).comp (afternoon_smooth z).continuous
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  rw [show day x 1 = z by simp [day, z], afternoon_initial]
  norm_num [afternoon]
  ring

theorem afternoon_lower {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 - Real.exp (-1)) ^ 2 ≤ ∫ t in (1:ℝ)..2, day (start δ) t 1 := by
  rw [afternoon_integral, noon, sq]
  have he : 0 < 1 - Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  apply mul_le_mul_of_nonneg_right _ he.le
  exact sub_le_sub_left (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)) _

/-- Freezing the reverse reactant at the initial value would predict
only δ units of reverse flux. The ratio diverges even within total one. -/
theorem reverse_ratio_tendsto :
    Tendsto (fun δ => (∫ t in (1:ℝ)..2, day (start δ) t 1) / δ) (𝓝[>] 0) atTop := by
  let c := (1 - Real.exp (-1)) ^ 2
  have hc : 0 < c := pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) _
  apply tendsto_atTop.mpr
  intro C
  have hM : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (div_pos hc hM))] with δ hδ hsmall
  have hd : 0 < δ := hδ
  have hlt : max C 1 * δ < c := (lt_div_iff₀' hM).mp hsmall
  exact (le_div_iff₀ hd).mpr (((mul_le_mul_of_nonneg_right
    (le_max_left _ _) hd.le).trans hlt.le).trans (afternoon_lower hd.le))

private theorem morning_positive {x : Fin 2 → ℝ} (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i, 0 < morning x t i := by
  have hle := mul_le_of_le_one_right (hx 0).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  intro i
  fin_cases i
  · exact mul_pos (hx 0) (Real.exp_pos _)
  · change 0 < x 0 + x 1 - x 0 * Real.exp (-t)
    linarith [hx 1]

theorem day_positive {x : Fin 2 → ℝ} (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i, 0 < day x t i := by
  rcases le_total t 1 with h | h
  · simpa [day, h] using morning_positive hx ht
  rw [day_afternoon x h]
  let z := morning x 1
  have hz : ∀ i, 0 < z i := morning_positive hx zero_le_one
  have hle := mul_le_of_le_one_right (hz 1).le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h))
  intro i
  fin_cases i
  · change 0 < z 0 + z 1 - z 1 * Real.exp (1-t)
    linarith [hz 0]
  · exact mul_pos (hz 1) (Real.exp_pos _)

theorem normalized_day {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) :
    (∀ i, 0 < day (start δ) t i) ∧ day (start δ) t 0 + day (start δ) t 1 = 1 := by
  constructor
  · apply day_positive _ ht.1
    intro i
    fin_cases i
    · exact sub_pos.mpr hδ.2
    · exact hδ.1
  · unfold day
    split <;> simp [morning, afternoon, start]

/-- All normalized positive starts belong to the same positive class
throughout the day. -/
theorem normalized_class {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) :
    day (start δ) t ∈ positiveStoichiometricClass source target (start (1/2)) := by
  obtain ⟨hpos, hsum⟩ := normalized_day hδ ht
  refine ⟨hpos, ?_⟩
  let y := day (start δ) t
  have heq : y - start (1/2) = (y 1 - 1/2) • reactionVector source target 0 := by
    change y 0 + y 1 = 1 at hsum
    funext i
    fin_cases i <;> simp [start, reactionVector, source, target]
    linarith
  rw [show day (start δ) t = y from rfl, heq]
  exact (stoichiometricSpace source target).smul_mem _
    (Submodule.subset_span (Set.mem_range_self _))

theorem reverse_integral (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..2, rates t 1 * f t) = ∫ t in (1:ℝ)..2, f t := by
  have heq : (fun t => rates t 1 * f t) = (Ioi 1).indicator f := by
    funext t
    rcases le_or_gt t 1 with ht | ht
    · simp [rates, ht]
    · simp [rates, not_le.mpr ht, indicator_of_mem (show t ∈ Ioi 1 from ht)]
  have hset : Ioi (1:ℝ) ∩ Ioc 0 2 = Ioc 1 2 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, zero_lt_one.trans h.1, h.2⟩⟩
  rw [heq, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),
    intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hset]

theorem daily_activity (e : Fin 2) : (∫ t in (0:ℝ)..2, rates t e) = 1 := by
  fin_cases e
  · have heq : (fun t => rates t 0) = Set.indicator {t : ℝ | t ≤ 1} (fun _ => (1:ℝ)) := by
      funext t
      by_cases ht : t ≤ 1 <;> simp [rates, indicator, ht]
    change (∫ t in (0:ℝ)..2, rates t 0) = 1
    rw [heq, intervalIntegral.integral_indicator (show (1:ℝ) ∈ Icc 0 2 from
      ⟨zero_le_one, by norm_num⟩)]
    norm_num
  · simpa [show (2:ℝ) - 1 = 1 by norm_num] using reverse_integral (fun _ => (1:ℝ))

/-- Compare the actual and frozen reverse fluxes over the entire day,
including the inactive morning. -/
theorem actual_to_frozen_flux :
    Tendsto (fun δ => (∫ t in (0:ℝ)..2, rates t 1 * day (start δ) t 1) /
      (∫ t in (0:ℝ)..2, rates t 1 * start δ 1)) (𝓝[>] 0) atTop := by
  simp_rw [reverse_integral, intervalIntegral.integral_const]
  simpa [start, show (2:ℝ) - 1 = 1 by norm_num] using reverse_ratio_tendsto

end

end Maths.Reaction.IntermittentSwitch
