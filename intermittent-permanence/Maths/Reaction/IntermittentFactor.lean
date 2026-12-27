import Maths.Reaction.LinearCaratheodory

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- Integrate a lower bound on the derivative of an integrating factor
times an absolutely continuous coordinate, starting at an arbitrary time. -/
theorem intermittent_exp_comparison {x v f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, t ∈ Icc a b → HasDerivAt x (v t) t)
    (hf : IntervalIntegrable f volume a b)
    (hbound : ∀ᵐ t, t ∈ Icc a b → f t ≤ Real.exp (C*(t-a)) * (C*x t + v t)) :
    x a + (∫ t in a..b, f t) ≤ Real.exp (C*(b-a)) * x b := by
  let w := fun t => Real.exp (C*(t-a)) * x t
  have hE : AbsolutelyContinuousOnInterval (fun t : ℝ => Real.exp (C*(t-a))) a b :=
    ((Real.contDiff_exp (n := 1)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn.absolutelyContinuousOnInterval
  have hw : AbsolutelyContinuousOnInterval w a b := hE.mul hac
  have hd : ∀ᵐ t, t ∈ Icc a b → f t ≤ deriv w t := by
    filter_upwards [hode, hbound] with t ht hb hmem
    have hdw : HasDerivAt w (Real.exp (C*(t-a)) * (C*x t + v t)) t := by
      convert! ((((hasDerivAt_id t).sub_const a).const_mul C).exp.mul (ht hmem)) using 1
      simp only [id_eq]
      ring
    rw [hdw.deriv]
    exact hb hmem
  have hi := intervalIntegral.integral_mono_ae_restrict hab hf hw.intervalIntegrable_deriv
    ((ae_restrict_iff' measurableSet_Icc).mpr hd)
  rw [hw.integral_deriv_eq_sub] at hi
  simpa [w, add_comm] using (le_sub_iff_add_le.mp hi)

end Maths.Reaction
