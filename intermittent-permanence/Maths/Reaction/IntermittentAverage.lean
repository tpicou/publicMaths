import Maths.Reaction.IntermittentData
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Sliding averages of Carathéodory trajectories.  We differentiate the moving
integral of the state, avoiding any pointwise evaluation of a rate at a
window endpoint.
-/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators Topology

variable {d m : ℕ}

private theorem continuous_forward_extension {x : ℝ → Fin d → ℝ}
    (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) :
    Continuous (fun r => x (max r 0)) := by
  have hc : ContinuousOn x (Ici 0) := by
    intro r hr
    have hr' : 0 ≤ r := hr
    have h := (hac 0 (r+1) le_rfl (by linarith)).continuousOn
    rw [uIcc_of_le (by linarith : 0 ≤ r+1)] at h
    apply (h r ⟨hr', by linarith⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show r < r+1 by linarith))] with s hs hs'
    exact ⟨hs, hs'.le⟩
  exact hc.comp_continuous (continuous_id.max continuous_const) (fun r => le_max_right r 0)

private noncomputable def windowMean (x : ℝ → Fin d → ℝ) (a τ : ℝ) : Fin d → ℝ :=
  τ⁻¹ • (∫ r in a..a+τ, x r)

private theorem windowMean_apply {x : ℝ → Fin d → ℝ} {a τ : ℝ}
    (hx : IntervalIntegrable x volume a (a+τ)) (i : Fin d) :
    windowMean x a τ i = τ⁻¹ * ∫ r in a..a+τ, x r i := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact congrArg (fun b => τ⁻¹ * b) (L.intervalIntegral_comp_comm hx).symm

private theorem windowMean_hasDerivAt {x : ℝ → Fin d → ℝ}
    (hx : Continuous x) (h τ t : ℝ) :
    HasDerivAt (fun s => windowMean x (h+s) τ)
      (τ⁻¹ • (x (h+t+τ) - x (h+t))) t := by
  let F (u : ℝ) := ∫ r in (0:ℝ)..u, x r
  have hF (u : ℝ) : HasDerivAt F (x u) u :=
    intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable 0 u)
      hx.aestronglyMeasurable.stronglyMeasurableAtFilter hx.continuousAt
  have heq : (fun s => windowMean x (h+s) τ) =
      fun s => τ⁻¹ • (F (h+s+τ) - F (h+s)) := by
    funext s
    unfold windowMean F
    rw [intervalIntegral.integral_interval_sub_left
      (hx.intervalIntegrable _ _) (hx.intervalIntegrable _ _)]
  rw [heq]
  have ha : HasDerivAt (fun s => h+s) 1 t := (hasDerivAt_id' t).const_add h
  have hb := ha.add_const τ
  have hu := (hF (h+t+τ)).scomp t hb
  have hl := (hF (h+t)).scomp t ha
  rw [one_smul] at hu hl
  exact (hu.sub hl).const_smul τ⁻¹

private theorem windowMean_contDiff {x : ℝ → Fin d → ℝ}
    (hx : Continuous x) (h τ : ℝ) :
    ContDiff ℝ 1 (fun s => windowMean x (h+s) τ) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun t => (windowMean_hasDerivAt hx h τ t).differentiableAt, ?_⟩
  rw [show deriv (fun s => windowMean x (h+s) τ) =
      fun t => τ⁻¹ • (x (h+t+τ) - x (h+t)) from
      funext (fun t => (windowMean_hasDerivAt hx h τ t).deriv)]
  fun_prop

private theorem windowMean_affine {x : ℝ → Fin d → ℝ} {a τ : ℝ}
    (hτ : 0 < τ) (hx : IntervalIntegrable x volume a (a+τ))
    {S : Submodule ℝ (Fin d → ℝ)} {c : Fin d → ℝ}
    (hclass : ∀ r ∈ Icc a (a+τ), x r - c ∈ S) :
    windowMean x a τ - c ∈ S := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  let L : (Fin d → ℝ) →L[ℝ] ℝ := φ.toContinuousLinearMap
  have hzero : ∀ z ∈ S, L z = 0 := (Submodule.mem_dualAnnihilator φ).mp hφ
  have heq : (∫ r in a..a+τ, L (x r)) = ∫ _ in a..a+τ, L c := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (le_add_of_nonneg_right hτ.le)] at hr
    exact sub_eq_zero.mp ((map_sub L _ _).symm.trans (hzero _ (hclass r hr)))
  change L (τ⁻¹ • (∫ r in a..a+τ, x r) - c) = 0
  rw [map_sub, map_smul, ← L.intervalIntegral_comp_comm hx, heq,
    intervalIntegral.integral_const, add_sub_cancel_left, inv_smul_smul₀ hτ.ne', sub_self]

private theorem windowMean_compare {x : ℝ → Fin d → ℝ} {a τ R : ℝ}
    (hτ : 0 < τ) (hx : ContinuousOn x (uIcc a (a+τ)))
    (hratio : ∀ r ∈ Icc a (a+τ), ∀ s ∈ Icc a (a+τ), ∀ i, x r i ≤ R * x s i)
    (r : ℝ) (hr : r ∈ Icc a (a+τ)) (i : Fin d) :
    windowMean x a τ i ≤ R * x r i ∧ x r i ≤ R * windowMean x a τ i := by
  have hab : a ≤ a+τ := le_add_of_nonneg_right hτ.le
  have hi : IntervalIntegrable (fun s => x s i) volume a (a+τ) :=
    ((continuous_apply i).comp_continuousOn hx).intervalIntegrable
  have hu := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
    (fun s hs => hratio s hs r hr i)
  have hl := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hi.const_mul R)
    (fun s hs => hratio r hr s hs i)
  rw [windowMean_apply hx.intervalIntegrable]
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hu
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
    intervalIntegral.integral_const_mul] at hl
  constructor
  · exact (inv_mul_le_iff₀ hτ).mpr hu
  · rw [mul_left_comm, le_inv_mul_iff₀ hτ]
    exact hl

private theorem monomial_scale_le {u v : Fin d → ℝ} {R : ℝ}
    (hu : ∀ i, 0 < u i) (hle : ∀ i, u i ≤ R * v i) (y : Fin d → ℕ) :
    (∏ i, u i ^ y i) ≤ (∏ i, R ^ y i) * (∏ i, v i ^ y i) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hu i).le _)
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hu i).le (hle i) _

private noncomputable def windowFlux (x : ℝ → Fin d → ℝ) (a τ : ℝ)
    (k : ℝ → ℝ) (y : Fin d → ℕ) : ℝ :=
  ∫ r in a..a+τ, k r * (∏ i, x r i ^ y i)

private theorem windowFlux_integrable {x : ℝ → Fin d → ℝ} {a τ : ℝ}
    (hx : ContinuousOn x (uIcc a (a+τ))) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume a (a+τ)) (y : Fin d → ℕ) :
    IntervalIntegrable (fun r => k r * (∏ i, x r i ^ y i)) volume a (a+τ) := by
  apply hk.mul_continuousOn
  exact continuousOn_finsetProd _ fun i _ => ((continuous_apply i).comp_continuousOn hx).pow _

/-- The integrand need only be integrable on each forward window. Extend
it by zero so both endpoints can be evaluated in one continuous primitive. -/
private theorem window_integral_continuous {f : ℝ → ℝ} {τ h : ℝ}
    (hτ : 0 < τ) (hh : 0 ≤ h)
    (hf : ∀ a, 0 ≤ a → IntervalIntegrable f volume a (a+τ)) :
    ContinuousOn (fun t => ∫ r in h+t..h+t+τ, f r) (Ici 0) := by
  let g := (Ici 0).indicator f
  have hg : LocallyIntegrable g volume := by
    intro x
    let a := max 0 (x - τ/2)
    have hI : IntegrableOn f (Icc a (a+τ)) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right hτ.le)).mp
        (hf a (le_max_left _ _))
    refine ⟨Ioo (x - τ/2) (x + τ/2), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    apply (integrableOn_indicator_iff measurableSet_Ici).mpr
    apply hI.mono_set
    intro y hy
    have hy' : y < x + τ/2 := hy.2.2
    exact ⟨max_le hy.1 hy.2.1.le, by linarith [show x - τ/2 ≤ a from le_max_right _ _]⟩
  have hgi (a b : ℝ) : IntervalIntegrable g volume a b :=
    (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hF := intervalIntegral.continuous_primitive hgi 0
  have ha : Continuous (fun t : ℝ => h+t) := continuous_const.add continuous_id'
  apply ((hF.comp (ha.add_const τ)).sub (hF.comp ha)).continuousOn.congr
  intro t ht
  change (∫ r in h+t..h+t+τ, f r) =
    (∫ r in (0:ℝ)..h+t+τ, g r) - ∫ r in (0:ℝ)..h+t, g r
  rw [intervalIntegral.integral_interval_sub_left (hgi _ _) (hgi _ _)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (le_add_of_nonneg_right hτ.le)] at hr
  exact (Set.indicator_of_mem (show r ∈ Ici 0 from (add_nonneg hh ht).trans hr.1) f).symm

/-- Only the integrated rate bounds are used in this comparison. -/
private theorem windowFlux_bounds {x : ℝ → Fin d → ℝ} {z : Fin d → ℝ}
    {a τ R η U : ℝ} (hτ : 0 < τ) (hR : 1 ≤ R)
    (hx : ContinuousOn x (uIcc a (a+τ)))
    (hpos : ∀ r ∈ Icc a (a+τ), ∀ i, 0 < x r i) (hz : ∀ i, 0 < z i)
    (hcmp : ∀ r ∈ Icc a (a+τ), ∀ i, z i ≤ R * x r i ∧ x r i ≤ R * z i)
    {k : ℝ → ℝ} (hk : IntervalIntegrable k volume a (a+τ))
    (hnn : ∀ᵐ r, r ∈ Icc a (a+τ) → 0 ≤ k r)
    (hl : η ≤ ∫ r in a..a+τ, k r) (hu : (∫ r in a..a+τ, k r) ≤ U)
    (y : Fin d → ℕ) :
    η / (τ * (∏ i, R ^ y i)) ≤ windowFlux x a τ k y / (τ * (∏ i, z i ^ y i)) ∧
    windowFlux x a τ k y / (τ * (∏ i, z i ^ y i)) ≤ U * (∏ i, R ^ y i) / τ := by
  let C := ∏ i, R ^ y i
  let Z := ∏ i, z i ^ y i
  have hC : 0 < C := Finset.prod_pos fun i _ => pow_pos (zero_lt_one.trans_le hR) _
  have hZ : 0 < Z := Finset.prod_pos fun i _ => pow_pos (hz i) _
  have hab : a ≤ a+τ := le_add_of_nonneg_right hτ.le
  have hf := windowFlux_integrable hx hk y
  have hlow := intervalIntegral.integral_mono_ae_restrict hab
    (hk.mul_const Z) (hf.const_mul C) (by
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [hnn] with r hkr hr
      rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left
        (monomial_scale_le hz (fun i => (hcmp r hr i).1) y) (hkr hr))
  have hupp := intervalIntegral.integral_mono_ae_restrict hab hf
    (hk.mul_const (C*Z)) (by
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [hnn] with r hkr hr
      exact mul_le_mul_of_nonneg_left
        (monomial_scale_le (hpos r hr) (fun i => (hcmp r hr i).2) y) (hkr hr))
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at hlow
  rw [intervalIntegral.integral_mul_const] at hupp
  have hlow' : η * Z ≤ C * windowFlux x a τ k y :=
    (mul_le_mul_of_nonneg_right hl hZ.le).trans hlow
  have hupp' : windowFlux x a τ k y ≤ U * (C * Z) :=
    hupp.trans (mul_le_mul_of_nonneg_right hu (mul_pos hC hZ).le)
  constructor
  · rw [div_le_div_iff₀ (mul_pos hτ hC) (mul_pos hτ hZ)]
    change η * (τ * Z) ≤ windowFlux x a τ k y * (τ * C)
    linarith only [mul_le_mul_of_nonneg_left hlow' hτ.le]
  · rw [div_le_div_iff₀ (mul_pos hτ hZ) hτ]
    change windowFlux x a τ k y * τ ≤ U * C * (τ * Z)
    linarith only [mul_le_mul_of_nonneg_left hupp' hτ.le]

private theorem window_increment (source target : Fin m → Fin d → ℕ)
    {x : ℝ → Fin d → ℝ} {k : ℝ → Fin m → ℝ} {a τ : ℝ}
    (ha : 0 ≤ a) (hτ : 0 < τ)
    (hac : AbsolutelyContinuousOnInterval x a (a+τ))
    (hode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t)
    (hk : ∀ e, IntervalIntegrable (fun t => k t e) volume a (a+τ)) (i : Fin d) :
    x (a+τ) i - x a i =
      ∑ e, windowFlux x a τ (fun t => k t e) (source e) * reactionVector source target e i := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hi : AbsolutelyContinuousOnInterval (fun t => x t i) a (a+τ) :=
    L.lipschitzWith.comp_absolutelyContinuousOnInterval hac
  let f (e : Fin m) (r : ℝ) :=
    k r e * (∏ j, x r j ^ source e j) * reactionVector source target e i
  have hf (e : Fin m) (_ : e ∈ Finset.univ) : IntervalIntegrable (f e) volume a (a+τ) :=
    (windowFlux_integrable hac.continuousOn (hk e) (source e)).mul_const _
  calc
    _ = ∫ r in a..a+τ, deriv (fun s => x s i) r := hi.integral_deriv_eq_sub.symm
    _ = ∫ r in a..a+τ, ∑ e, f e r := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hode] with r hdr hr
      have hr' := uIoc_subset_uIcc hr
      rw [uIcc_of_le (le_add_of_nonneg_right hτ.le)] at hr'
      have hd : HasDerivAt (fun s => x s i) (massAction source target (k r) (x r) i) r :=
        L.hasFDerivAt.comp_hasDerivAt r (hdr (ha.trans hr'.1))
      exact hd.deriv
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum hf]
      exact Finset.sum_congr rfl (fun e _ => intervalIntegral.integral_mul_const _ _)

private theorem average_velocity (source target : Fin m → Fin d → ℕ)
    {x : ℝ → Fin d → ℝ} {k : ℝ → Fin m → ℝ} {a τ : ℝ}
    (ha : 0 ≤ a) (hτ : 0 < τ)
    (hac : AbsolutelyContinuousOnInterval x a (a+τ))
    (hode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t)
    (hk : ∀ e, IntervalIntegrable (fun t => k t e) volume a (a+τ))
    {z : Fin d → ℝ} (hz : ∀ i, 0 < z i) :
    τ⁻¹ • (x (a+τ) - x a) = massAction source target
      (fun e => windowFlux x a τ (fun r => k r e) (source e) / (τ * (∏ j, z j ^ source e j))) z := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, window_increment source target ha hτ hac hode hk i,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hZ : 0 < (∏ j, z j ^ source e j) := Finset.prod_pos fun j _ => pow_pos (hz j) _
  dsimp only [reactionVector]
  field_simp

/-- Lemma 4. The two formulas specify the averaged path and the effective
rates on forward time. The path admits a C¹ extension to the line, so
its pointwise equation includes the right derivative at zero. -/
structure ExactWindowAverage (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ)
    (τ R : ℝ) (c : Fin d → ℝ) (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ)
    (k' : ℝ → Fin m → ℝ) (z : ℝ → Fin d → ℝ) : Prop where
  mean : ∀ t, 0 ≤ t → let a := (d : ℝ)*τ+t
    z t = τ⁻¹ • (∫ r in a..a+τ, x r)
  rates : ∀ t, 0 ≤ t → ∀ e, let a := (d : ℝ)*τ+t
    k' t e = (∫ r in a..a+τ, k r e * (∏ j, x r j ^ source e j)) /
      (τ * (∏ j, z t j ^ source e j))
  continuous_rates : ContinuousOn k' (Ici 0)
  smooth : ContDiff ℝ 1 z
  box : ∀ t, 0 ≤ t → InRateBox lo hi (k' t)
  class_mem : ∀ t, 0 ≤ t → z t ∈ positiveStoichiometricClass source target c
  endpoint : ∀ t, 0 ≤ t → let a := (d : ℝ)*τ+t
    HasDerivAt z (τ⁻¹ • (x (a+τ) - x a)) t
  ode : ∀ t, 0 ≤ t → HasDerivAt z (massAction source target (k' t) (z t)) t
  comparison : ∀ t, 0 ≤ t → let a := (d : ℝ)*τ+t
    ∀ r ∈ Icc a (a+τ), ∀ i, z t i ≤ R * x r i ∧ x r i ≤ R * z t i

/-- The moving average and effective rates on a specified trajectory.
A positive lower bound on an interval integral already implies interval
integrability. No pointwise upper bound on the rates enters this step. -/
private theorem average_of_integrated_rates (source target : Fin m → Fin d → ℕ)
    {η U : Fin m → ℝ} {τ B R : ℝ} (hη : ∀ e, 0 < η e) (hτ : 0 < τ) (hR : 1 ≤ R)
    {c : Fin d → ℝ} {k : ℝ → Fin m → ℝ} {x : ℝ → Fin d → ℝ}
    (hnn : ∀ᵐ r, 0 ≤ r → ∀ e, 0 ≤ k r e)
    (hl : ∀ a, 0 ≤ a → ∀ e, η e ≤ ∫ r in a..a+τ, k r e)
    (hu : ∀ a, 0 ≤ a → ∀ e, (∫ r in a..a+τ, k r e) ≤ U e)
    (hx : WindowPath source target B k x)
    (hclass : ∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c)
    (hratio : WindowRatio x τ R) :
    ∃ (k' : ℝ → Fin m → ℝ) (z : ℝ → Fin d → ℝ),
      ExactWindowAverage source target
        (fun e => η e / (τ * R ^ (∑ i, source e i)))
        (fun e => U e / τ * R ^ (∑ i, source e i)) τ R c k x k' z := by
  let h := (d : ℝ) * τ
  have hh : 0 ≤ h := mul_nonneg (Nat.cast_nonneg _) hτ.le
  let X (r : ℝ) := x (max r 0)
  have hX : Continuous X := continuous_forward_extension hx.ac
  have hXeq (r : ℝ) (hr : 0 ≤ r) : X r = x r := by simp only [X, max_eq_left hr]
  let z (t : ℝ) := windowMean X (h+t) τ
  let k' (t : ℝ) (e : Fin m) := windowFlux x (h+t) τ (fun r => k r e) (source e) /
    (τ * (∏ j, z t j ^ source e j))
  have hac (t : ℝ) (ht : 0 ≤ t) : AbsolutelyContinuousOnInterval x (h+t) (h+t+τ) :=
    hx.ac _ _ (add_nonneg hh ht) (le_add_of_nonneg_right hτ.le)
  have hki (a : ℝ) (ha : 0 ≤ a) (e : Fin m) :
      IntervalIntegrable (fun r => k r e) volume a (a+τ) :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero
      ((hη e).trans_le (hl a ha e)).ne'
  have hz (t : ℝ) (ht : 0 ≤ t) : z t = windowMean x (h+t) τ := by
    apply congrArg (fun v => τ⁻¹ • v)
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (le_add_of_nonneg_right hτ.le)] at hr
    exact hXeq r ((add_nonneg hh ht).trans hr.1)
  have hcmp (t : ℝ) (ht : 0 ≤ t) (r : ℝ) (hr : r ∈ Icc (h+t) (h+t+τ)) (i : Fin d) :
      z t i ≤ R * x r i ∧ x r i ≤ R * z t i := by
    rw [hz t ht]
    exact windowMean_compare hτ (hac t ht).continuousOn
      (hratio _ (le_add_of_nonneg_right ht)) r hr i
  have hleft (t : ℝ) (ht : 0 ≤ t) := hcmp t ht (h+t) ⟨le_rfl, le_add_of_nonneg_right hτ.le⟩
  have hzpos (t : ℝ) (ht : 0 ≤ t) (i : Fin d) : 0 < z t i := by
    have hlt := (hx.pos _ (add_nonneg hh ht) i).trans_le (hleft t ht i).2
    exact pos_of_mul_pos_right hlt (zero_le_one.trans hR)
  have hzc : ContDiff ℝ 1 z := windowMean_contDiff hX h τ
  have hend (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt z (τ⁻¹ • (x (h+t+τ) - x (h+t))) t := by
    have ha := add_nonneg hh ht
    have hd := windowMean_hasDerivAt hX h τ t
    rw [hXeq _ (add_nonneg ha hτ.le), hXeq _ ha] at hd
    exact hd
  refine ⟨k', z, hz, fun _ _ _ => rfl, ?_, hzc, ?_, ?_, hend, ?_, hcmp⟩
  · apply continuousOn_pi.mpr
    intro e
    have hf : ContinuousOn (fun t => windowFlux x (h+t) τ (fun r => k r e) (source e))
        (Ici 0) :=
      window_integral_continuous hτ hh (fun a ha => windowFlux_integrable
        (hx.ac _ _ ha (le_add_of_nonneg_right hτ.le)).continuousOn (hki a ha e) (source e))
    have hden : ContinuousOn (fun t => τ * (∏ j, z t j ^ source e j)) (Ici 0) :=
      continuousOn_const.mul (continuousOn_finsetProd _ fun j _ =>
        ((continuous_apply j).comp_continuousOn hzc.continuous.continuousOn).pow _)
    exact hf.div hden (fun t ht => (mul_pos hτ
      (Finset.prod_pos fun j _ => pow_pos (hzpos t ht j) _)).ne')
  · intro t ht e
    have ha := add_nonneg hh ht
    simpa only [Finset.prod_pow_eq_pow_sum, div_mul_eq_mul_div] using
      windowFlux_bounds hτ hR (hac t ht).continuousOn
        (fun r hr => hx.pos r (ha.trans hr.1)) (hzpos t ht) (hcmp t ht) (hki _ ha e)
        (by filter_upwards [hnn] with r hkr hr; exact hkr (ha.trans hr.1) e)
        (hl _ ha e) (hu _ ha e) (source e)
  · intro t ht
    refine ⟨hzpos t ht, ?_⟩
    rw [hz t ht]
    exact windowMean_affine hτ (hac t ht).continuousOn.intervalIntegrable
      (fun r hr => (hclass r ((add_nonneg hh ht).trans hr.1)).2)
  · intro t ht
    have ha := add_nonneg hh ht
    have hd := hend t ht
    rw [average_velocity source target ha hτ (hac t ht) hx.ode (hki _ ha) (hzpos t ht)] at hd
    exact hd

/-- The exact averaged equation for a bounded schedule. The effective
rates are continuous, and the bounds use each edge's own source degree. -/
theorem window_average_exact (source target : Fin m → Fin d → ℕ)
    {M η : Fin m → ℝ} {τ B R : ℝ} (hη : ∀ e, 0 < η e) (hτ : 0 < τ) (hR : 1 ≤ R)
    {c : Fin d → ℝ} {k : ℝ → Fin m → ℝ} {x : ℝ → Fin d → ℝ}
    (hk : WindowRates M η τ k) (hx : WindowPath source target B k x)
    (hclass : ∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c)
    (hratio : WindowRatio x τ R) :
    ∃ (k' : ℝ → Fin m → ℝ) (z : ℝ → Fin d → ℝ),
      ExactWindowAverage source target
        (fun e => η e / (τ * R ^ (∑ i, source e i)))
        (fun e => M e * R ^ (∑ i, source e i)) τ R c k x k' z := by
  have hnn : ∀ᵐ t, 0 ≤ t → ∀ e, 0 ≤ k t e := by
    filter_upwards [hk.box] with r hkr hr e
    exact (hkr hr e).1
  have hu (a : ℝ) (ha : 0 ≤ a) (e : Fin m) : (∫ r in a..a+τ, k r e) ≤ M e * τ := by
    have hki : IntervalIntegrable (fun r => k r e) volume a (a+τ) :=
      intervalIntegral.intervalIntegrable_of_integral_ne_zero
        ((hη e).trans_le (hk.lower a ha e)).ne'
    have hle := intervalIntegral.integral_mono_ae_restrict
      (le_add_of_nonneg_right hτ.le) hki
      (intervalIntegrable_const (c := M e)) (by
        apply (ae_restrict_iff' measurableSet_Icc).mpr
        filter_upwards [hk.box] with r hkr hr
        exact (hkr (ha.trans hr.1) e).2)
    simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
      mul_comm τ] using hle
  simpa only [mul_div_cancel_right₀ _ hτ.ne'] using
    average_of_integrated_rates source target (U := fun e => M e * τ)
      hη hτ hR hnn hk.lower hu hx hclass hratio

/-- A window ratio after a fixed delay yields a new trajectory of the same
network in a strictly positive box chosen before the trajectory. The initial
point remains in the same positive class. Both comparisons hold at every
forward time, including the left endpoint. -/
theorem window_average (source target : Fin m → Fin d → ℕ)
    (M η : Fin m → ℝ) (τ B R : ℝ)
    (hM : ∀ e, 0 < M e) (hη : ∀ e, 0 < η e) (hηM : ∀ e, η e ≤ M e * τ)
    (hτ : 0 < τ) (_hB : 1 ≤ B) (hR : 1 ≤ R) :
    ∃ lo hi : Fin m → ℝ, (∀ e, 0 < lo e) ∧ (∀ e, lo e ≤ hi e) ∧
      ∀ (c : Fin d → ℝ) (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ),
      WindowRates M η τ k → WindowPath source target B k x →
      (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) →
      WindowRatio x τ R →
      ∃ (k' : ℝ → Fin m → ℝ) (z : ℝ → Fin d → ℝ),
        (∀ᵐ t, 0 ≤ t → InRateBox lo hi (k' t)) ∧
        (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval z a b) ∧
        (∀ᵐ t, 0 ≤ t → HasDerivAt z (massAction source target (k' t) (z t)) t) ∧
        z 0 ∈ positiveStoichiometricClass source target c ∧
        (∀ t, 0 ≤ t → ∀ i, z t i ≤ R * x ((d : ℝ)*τ+t) i ∧
          x ((d : ℝ)*τ+t) i ≤ R * z t i) := by
  have hC (e : Fin m) : 1 ≤ R ^ (∑ i, source e i) := one_le_pow₀ hR
  refine ⟨fun e => η e / (τ * R ^ (∑ i, source e i)),
    fun e => M e * R ^ (∑ i, source e i), ?_, ?_, ?_⟩
  · intro e
    exact div_pos (hη e) (mul_pos hτ (zero_lt_one.trans_le (hC e)))
  · intro e
    calc
      _ ≤ η e / τ := div_le_div_of_nonneg_left (hη e).le hτ
        (le_mul_of_one_le_right hτ.le (hC e))
      _ ≤ M e := (div_le_iff₀ hτ).mpr (hηM e)
      _ ≤ _ := le_mul_of_one_le_right (hM e).le (hC e)
  · intro c k x hk hx hclass hratio
    obtain ⟨k', z, h⟩ := window_average_exact source target hη hτ hR hk hx hclass hratio
    exact ⟨k', z, Filter.Eventually.of_forall h.box,
      fun _ _ _ _ => h.smooth.contDiffOn.absolutelyContinuousOnInterval,
      Filter.Eventually.of_forall h.ode, h.class_mem 0 le_rfl,
      fun t ht => h.comparison t ht _ ⟨le_rfl, le_add_of_nonneg_right hτ.le⟩⟩

end Maths.Reaction
