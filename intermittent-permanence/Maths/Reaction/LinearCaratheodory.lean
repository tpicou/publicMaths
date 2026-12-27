import Maths.Reaction.Conservation
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
A constructive Carathéodory example with genuinely measurable coefficients:
the weakly reversible open network ∅ ⇌ A. Both inflow and degradation rates
may vary in time. Existence is proved by an integrating-factor formula.
-/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped Topology

theorem ac_exp {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b := by
  obtain ⟨B, hB⟩ := hf.exists_bound
  obtain ⟨K, hK⟩ := ((Real.contDiff_exp (n := 1)).contDiffOn (s := Icc (-B) B)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval
    (fun t ht => by simpa [Real.norm_eq_abs, abs_le] using hB t ht) hf

theorem locallyIntegrable_interval {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr
    ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

noncomputable def primitive (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, f s

theorem continuous_primitive_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) : Continuous (primitive f) :=
  intervalIntegral.continuous_primitive (locallyIntegrable_interval hf) 0

theorem primitive_ac {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) {T : ℝ}
    (_hT : 0 ≤ T) : AbsolutelyContinuousOnInterval (primitive f) 0 T :=
  (locallyIntegrable_interval hf 0 T).absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc

noncomputable def linearSolution (b c : ℝ → ℝ) (x₀ : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-primitive c t) * (x₀ + primitive (fun s => Real.exp (primitive c s) * b s) t)

theorem linearSolution_initial (b c : ℝ → ℝ) (x₀ : ℝ) : linearSolution b c x₀ 0 = x₀ := by
  simp [linearSolution, primitive]

theorem weighted_inflow_locallyIntegrable {b c : ℝ → ℝ}
    (hb : LocallyIntegrable b volume) (hc : LocallyIntegrable c volume) :
    LocallyIntegrable (fun s => Real.exp (primitive c s) * b s) volume :=
  hb.continuous_mul (Real.continuous_exp.comp (continuous_primitive_of_locallyIntegrable hc))

theorem linearSolution_ac {b c : ℝ → ℝ} (hb : LocallyIntegrable b volume)
    (hc : LocallyIntegrable c volume) (x₀ : ℝ) {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) :
    AbsolutelyContinuousOnInterval (linearSolution b c x₀) a z := by
  have hz := ha.trans haz
  have hA := ac_exp (primitive_ac hc hz).neg
  have hB := primitive_ac (weighted_inflow_locallyIntegrable hb hc) hz
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => x₀) 0 z :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  exact (hA.mul (hconst.add hB)).mono (by
    rw [uIcc_of_le haz, uIcc_of_le hz]
    exact Icc_subset_Icc ha le_rfl)

theorem linearSolution_ode {b c : ℝ → ℝ} (hb : LocallyIntegrable b volume)
    (hc : LocallyIntegrable c volume) (x₀ : ℝ) :
    ∀ᵐ t, HasDerivAt (linearSolution b c x₀) (b t - c t * linearSolution b c x₀ t) t := by
  have hw := weighted_inflow_locallyIntegrable hb hc
  filter_upwards [(_root_.LocallyIntegrable.ae_hasDerivAt_integral hc), (_root_.LocallyIntegrable.ae_hasDerivAt_integral hw)] with t ht hwt
  have hA : HasDerivAt (primitive c) (c t) t := ht 0
  have hB : HasDerivAt (primitive (fun s => Real.exp (primitive c s) * b s))
      (Real.exp (primitive c t) * b t) t := hwt 0
  have hd := hA.neg.exp.mul ((hasDerivAt_const t x₀).add hB)
  convert! hd using 1
  dsimp [linearSolution]
  have he : Real.exp (-primitive c t) * Real.exp (primitive c t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he' := congrArg (fun z : ℝ => z * b t) he
  linear_combination -he'

/-- Global existence for arbitrary locally integrable input/degradation
coefficients; neither continuity in time nor a pre-existing solution is assumed. -/
theorem linear_caratheodory_exists {b c : ℝ → ℝ}
    (hb : LocallyIntegrable b volume) (hc : LocallyIntegrable c volume) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, x 0 = x₀ ∧
      (∀ a z, 0 ≤ a → a ≤ z → AbsolutelyContinuousOnInterval x a z) ∧
      (∀ᵐ t, HasDerivAt x (b t - c t * x t) t) :=
  ⟨linearSolution b c x₀, linearSolution_initial b c x₀,
    fun _ _ ha haz => linearSolution_ac hb hc x₀ ha haz, linearSolution_ode hb hc x₀⟩

theorem linearSolution_positive {b c : ℝ → ℝ} {x₀ t : ℝ}
    (hx₀ : 0 < x₀) (hb : ∀ᵐ s, 0 ≤ b s) (ht : 0 ≤ t) :
    0 < linearSolution b c x₀ t := by
  have hI : 0 ≤ primitive (fun s => Real.exp (primitive c s) * b s) t := by
    apply intervalIntegral.integral_nonneg_of_ae ht
    filter_upwards [hb] with s hs
    exact mul_nonneg (Real.exp_pos _).le hs
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- Scalar a.e. differential inequalities integrate along AC curves. -/
theorem ac_growth {x v : ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, t ∈ Icc a b → HasDerivAt x (v t) t)
    (hv : ∀ᵐ t, t ∈ Icc a b → δ ≤ v t) : δ * (b-a) ≤ x b-x a := by
  have hderiv : ∀ᵐ t, t ∈ Icc a b → δ ≤ deriv x t := by
    filter_upwards [hode, hv] with t ht hv' hmem
    rw [(ht hmem).deriv]
    exact hv' hmem
  have hle := intervalIntegral.integral_mono_ae_restrict hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => δ) volume a b)
    hac.intervalIntegrable_deriv ((ae_restrict_iff' measurableSet_Icc).mpr hderiv)
  rw [hac.integral_deriv_eq_sub] at hle
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle

/-- An integrating-factor comparison valid for a.e. derivatives. -/
theorem exponential_lower_comparison {x v : ℝ → ℝ} {q C t : ℝ} (ht : 0 ≤ t)
    (hac : AbsolutelyContinuousOnInterval x 0 t)
    (hode : ∀ᵐ s, s ∈ Icc 0 t → HasDerivAt x (v s) s)
    (hv : ∀ᵐ s, s ∈ Icc 0 t → C*(q-x s) ≤ v s) :
    q + (x 0-q)*Real.exp (-C*t) ≤ x t := by
  let w : ℝ → ℝ := fun s => Real.exp (C*s)*(x s-q)
  have hE : AbsolutelyContinuousOnInterval (fun s : ℝ => Real.exp (C*s)) 0 t :=
    ((Real.contDiff_exp (n := 1)).comp (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => q) 0 t :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hw := hE.mul (hac.sub hconst)
  have hwd : ∀ᵐ s, s ∈ Icc 0 t → HasDerivAt w
      (Real.exp (C*s)*C*(x s-q)+Real.exp (C*s)*v s) s := by
    filter_upwards [hode] with s hs hmem
    convert! (((hasDerivAt_id s).const_mul C).exp.smul ((hs hmem).sub_const q)) using 1 <;> simp [smul_eq_mul, add_comm]
  have hnonneg : ∀ᵐ s, s ∈ Icc 0 t →
      0 ≤ Real.exp (C*s)*C*(x s-q)+Real.exp (C*s)*v s := by
    filter_upwards [hv] with s hs hmem
    have h := mul_nonneg (Real.exp_pos (C*s)).le
      (show 0 ≤ C*(x s-q)+v s by linarith [hs hmem])
    nlinarith only [h]
  have hg := ac_growth ht hw hwd hnonneg
  have hmono : x 0-q ≤ Real.exp (C*t)*(x t-q) := by
    simpa [w] using hg
  have hscaled := mul_le_mul_of_nonneg_right hmono (Real.exp_pos (-C*t)).le
  have he : Real.exp (C*t)*Real.exp (-C*t) = 1 := by
    rw [← Real.exp_add, show C*t + -C*t = 0 by ring, Real.exp_zero]
  have hc : (Real.exp (C*t)*(x t-q))*Real.exp (-C*t) = x t-q := by
    calc
      _ = (Real.exp (C*t)*Real.exp (-C*t))*(x t-q) := by ring
      _ = x t-q := by rw [he, one_mul]
  rw [hc] at hscaled
  linarith

/-- Uniqueness for the measurable linear problem, proved with an integrating
factor and absolute continuity. No uniqueness axiom is assumed. -/
theorem linear_caratheodory_unique {b c x y : ℝ → ℝ}
    (hc : LocallyIntegrable c volume) (hinit : x 0 = y 0)
    (hx : ∀ a z, 0 ≤ a → a ≤ z → AbsolutelyContinuousOnInterval x a z)
    (hy : ∀ a z, 0 ≤ a → a ≤ z → AbsolutelyContinuousOnInterval y a z)
    (hxode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (b t-c t*x t) t)
    (hyode : ∀ᵐ t, 0 ≤ t → HasDerivAt y (b t-c t*y t) t)
    {t : ℝ} (ht : 0 ≤ t) : x t = y t := by
  let w : ℝ → ℝ := fun s => Real.exp (primitive c s)*(x s-y s)
  have hw := (ac_exp (primitive_ac hc ht)).mul ((hx 0 t le_rfl ht).sub (hy 0 t le_rfl ht))
  obtain ⟨A, hA⟩ := hw.const_of_ae_hasDerivAt_zero (by
    filter_upwards [(_root_.LocallyIntegrable.ae_hasDerivAt_integral hc), hxode, hyode] with s hs hx' hy' hmem
    rw [uIcc_of_le ht] at hmem
    have hP : HasDerivAt (primitive c) (c s) s := hs 0
    convert hP.exp.mul ((hx' hmem.1).sub (hy' hmem.1)) using 1 <;> simp only [Pi.sub_apply] <;> ring)
  have he : Real.exp (primitive c t)*(x t-y t) = 0 := by
    have hh := (hA t right_mem_uIcc).trans (hA 0 left_mem_uIcc).symm
    simpa [primitive, hinit] using hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _))

/-- Changing either coefficient on a null set does not change the forward
solution. This is equality at every forward time, not merely a.e. equality. -/
theorem linearSolution_ae_rates_congr {b c b' c' : ℝ → ℝ}
    (hb : LocallyIntegrable b volume) (hc : LocallyIntegrable c volume)
    (hb' : LocallyIntegrable b' volume) (hc' : LocallyIntegrable c' volume)
    (hbb : b =ᵐ[volume] b') (hcc : c =ᵐ[volume] c') (x₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : linearSolution b c x₀ t = linearSolution b' c' x₀ t := by
  apply linear_caratheodory_unique hc (by simp only [linearSolution_initial])
    (fun _ _ ha haz => linearSolution_ac hb hc x₀ ha haz)
    (fun _ _ ha haz => linearSolution_ac hb' hc' x₀ ha haz)
    ((linearSolution_ode hb hc x₀).mono (fun _ h _ => h)) ?_ ht
  filter_upwards [linearSolution_ode hb' hc' x₀, hbb, hcc] with s hs hbs hcs _
  simpa only [hbs, hcs] using hs

end Maths.Reaction
