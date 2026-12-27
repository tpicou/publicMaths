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

private noncomputable def rateLower (source : Fin m → Fin d → ℕ)
    (η : Fin m → ℝ) (τ R : ℝ) (e : Fin m) : ℝ :=
  η e / (τ * (∏ i, R ^ source e i))

private noncomputable def rateUpper (source : Fin m → Fin d → ℕ)
    (U : Fin m → ℝ) (τ R : ℝ) (e : Fin m) : ℝ :=
  U e * (∏ i, R ^ source e i) / τ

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
      (∀ᵐ t, 0 ≤ t → InRateBox (rateLower source η τ R) (rateUpper source U τ R) (k' t)) ∧
      (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval z a b) ∧
      (∀ᵐ t, 0 ≤ t → HasDerivAt z (massAction source target (k' t) (z t)) t) ∧
      z 0 ∈ positiveStoichiometricClass source target c ∧
      (∀ t, 0 ≤ t → ∀ i, z t i ≤ R * x ((d : ℝ)*τ+t) i ∧
        x ((d : ℝ)*τ+t) i ≤ R * z t i) := by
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
  have hki (t : ℝ) (ht : 0 ≤ t) (e : Fin m) :
      IntervalIntegrable (fun r => k r e) volume (h+t) (h+t+τ) :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero
      ((hη e).trans_le (hl _ (add_nonneg hh ht) e)).ne'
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
  refine ⟨k', z, ?_, ?_, ?_, ⟨hzpos 0 le_rfl, ?_⟩, hleft⟩
  · apply Filter.Eventually.of_forall
    intro t ht e
    have ha := add_nonneg hh ht
    exact windowFlux_bounds hτ hR (hac t ht).continuousOn
      (fun r hr => hx.pos r (ha.trans hr.1)) (hzpos t ht) (hcmp t ht) (hki t ht e)
      (by filter_upwards [hnn] with r hkr hr; exact hkr (ha.trans hr.1) e)
      (hl _ ha e) (hu _ ha e) (source e)
  · intro a b _ _
    exact (windowMean_contDiff hX h τ).contDiffOn.absolutelyContinuousOnInterval
  · apply Filter.Eventually.of_forall
    intro t ht
    have ha := add_nonneg hh ht
    have hd := windowMean_hasDerivAt hX h τ t
    rw [hXeq _ (add_nonneg ha hτ.le), hXeq _ ha,
      average_velocity source target ha hτ (hac t ht) hx.ode (hki t ht) (hzpos t ht)] at hd
    exact hd
  · rw [hz 0 le_rfl]
    exact windowMean_affine hτ (hac 0 le_rfl).continuousOn.intervalIntegrable
      (fun r hr => (hclass r ((add_nonneg hh le_rfl).trans hr.1)).2)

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
  let U (e : Fin m) := M e * τ
  have hC (e : Fin m) : 1 ≤ ∏ i, R ^ source e i :=
    Finset.one_le_prod₀ (fun i _ => one_le_pow₀ hR)
  refine ⟨rateLower source η τ R, rateUpper source U τ R, ?_, ?_, ?_⟩
  · intro e
    exact div_pos (hη e) (mul_pos hτ (zero_lt_one.trans_le (hC e)))
  · intro e
    have hnum : η e ≤ U e * (∏ i, R ^ source e i) :=
      (hηM e).trans (le_mul_of_one_le_right (mul_pos (hM e) hτ).le (hC e))
    exact div_le_div₀ ((hη e).le.trans hnum) hnum hτ (le_mul_of_one_le_right hτ.le (hC e))
  · intro c k x hk hx hclass hratio
    apply average_of_integrated_rates source target hη hτ hR _ hk.lower _ hx hclass hratio
    · filter_upwards [hk.box] with r hkr hr e
      exact (hkr hr e).1
    · intro a ha e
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
        mul_comm τ, U] using hle

end Maths.Reaction
