import Maths.Reaction.IntermittentClockData
import Maths.Reaction.MassActionUniqueness

/-! Uniqueness in the original time variable via the integrated activity. -/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators NNReal

/-- The integrating factor uses the accumulated activity `u`. Its derivative
cancels the speed `v` in the spatial Lipschitz estimate. -/
private theorem activity_energy_nonpos {d : ℕ} {z w : ℝ → Fin d → ℝ}
    {u v : ℝ → ℝ} {K T : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hu : AbsolutelyContinuousOnInterval u 0 T)
    (hz : AbsolutelyContinuousOnInterval z 0 T) (hi : z 0 = 0)
    (hdu : ∀ᵐ t, 0 ≤ t → HasDerivAt u (v t) t ∧ 0 ≤ v t)
    (hdz : ∀ᵐ t, 0 ≤ t → HasDerivAt z (w t) t)
    (hw : ∀ᵐ t, t ∈ Icc 0 T → ‖w t‖ ≤ v t * K * ‖z t‖) :
    coordinateEnergy (z T) ≤ 0 := by
  let C := 2 * (d : ℝ) * K
  let F := fun t => Real.exp (-C * u t) * coordinateEnergy (z t)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => -C) 0 T :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hF : AbsolutelyContinuousOnInterval F 0 T :=
    (ac_exp (hconst.mul hu)).mul (ac_coordinateEnergy hz)
  have hdec : ∀ᵐ t, t ∈ Icc 0 T → deriv F t ≤ 0 := by
    filter_upwards [hdu, hdz, hw] with t htu htz htw ht
    obtain ⟨hder, hv⟩ := htu ht.1
    have hbound := coordinateEnergy_drift_bound (z t) (w t) (mul_nonneg hv hK) (htw ht)
    have hdF : HasDerivAt F (Real.exp (-C * u t) *
        ((∑ i, 2 * z t i * w t i) - (2 * d * (v t * K)) * coordinateEnergy (z t))) t := by
      convert! (hder.const_mul (-C)).exp.mul (hasDerivAt_coordinateEnergy (htz ht.1)) using 1
      dsimp [C]
      ring
    rw [hdF.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hbound)
  have hint := intervalIntegral.integral_mono_ae_restrict hT hF.intervalIntegrable_deriv
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 T)
    ((ae_restrict_iff' measurableSet_Icc).mpr hdec)
  rw [hF.integral_deriv_eq_sub] at hint
  have hmul : Real.exp (-C * u T) * coordinateEnergy (z T) ≤ 0 := by
    simpa [F, hi, coordinateEnergy] using hint
  by_contra! hpos
  exact (mul_pos (Real.exp_pos _) hpos).not_ge hmul

/-- A bounded schedule in the new time variable gives uniqueness of the
original absolutely continuous trajectories, even without a pointwise
upper bound on the original rates. -/
theorem activity_unique {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    {k k' : ℝ → Fin m → ℝ} {u v : ℝ → ℝ} (hc : ActivityClock k k' u v)
    (hb : ∀ᵐ t, 0 ≤ t → InRateBox 0 1 (k' t)) {x y : ℝ → Fin d → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hdx : ∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t)
    (hdy : ∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t)
    (hi : x 0 = y 0) : x T = y T := by
  obtain ⟨Cx, hCx⟩ := hx.exists_bound
  obtain ⟨Cy, hCy⟩ := hy.exists_bound
  rw [uIcc_of_le hT] at hCx hCy
  let R := max 1 (max Cx Cy)
  obtain ⟨K, hK⟩ := massAction_uniform_lipschitz source target R
  let w := fun t => massAction source target (k t) (x t) - massAction source target (k t) (y t)
  have hw : ∀ᵐ t, t ∈ Icc 0 T → ‖w t‖ ≤ v t * K * ‖x t - y t‖ := by
    filter_upwards [hc.pull _ hb, hc.deriv] with t hr hd ht
    obtain ⟨_, hv, hk⟩ := hd ht.1
    have hbox := hr (ht.1.trans (hc.ge t ht.1))
    have hk' : ‖k' (u t)‖ ≤ R := by
      apply le_trans _ (le_max_left (1 : ℝ) _)
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro e
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ k' (u t) e from (hbox e).1)]
      exact (hbox e).2
    have hxt : x t ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hCx t ht).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hyt : y t ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hCy t ht).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hdist := (hK _ hk').dist_le_mul (x t) hxt (y t) hyt
    rw [dist_eq_norm, dist_eq_norm] at hdist
    dsimp only [w]
    rw [hk, massAction_rate_smul, massAction_rate_smul, ← smul_sub,
      norm_smul_of_nonneg hv, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdist hv
  have hE := activity_energy_nonpos (z := x - y) (w := w) (v := v) hT K.coe_nonneg
    (hc.ac 0 T le_rfl hT) (hx.sub hy) (by simp [hi])
    (by
      filter_upwards [hc.deriv] with t ht ht0
      exact ⟨(ht ht0).1, (ht ht0).2.1⟩)
    (by
      filter_upwards [hdx, hdy] with t htx hty ht
      exact (htx ht).sub (hty ht)) hw
  funext i
  have hsq := (coordinate_sq_le_energy (x T - y T) i).trans hE
  simp only [Pi.sub_apply] at hsq
  nlinarith [sq_nonneg (x T i - y T i)]

end Maths.Reaction
