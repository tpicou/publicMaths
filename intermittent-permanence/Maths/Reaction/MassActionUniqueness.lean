import Maths.Reaction.MassActionPositivity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal

/-- A polynomial energy avoids differentiating the sup norm at its corners. -/
noncomputable def coordinateEnergy {d : ℕ} (z : Fin d → ℝ) : ℝ := ∑ i, (z i)^2

theorem coordinateEnergy_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ coordinateEnergy z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem coordinate_sq_le_energy {d : ℕ} (z : Fin d → ℝ) (i : Fin d) :
    (z i)^2 ≤ coordinateEnergy z :=
  Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)

theorem norm_sq_le_coordinateEnergy {d : ℕ} (z : Fin d → ℝ) :
    ‖z‖^2 ≤ coordinateEnergy z := by
  have hE := coordinateEnergy_nonneg z
  have hn : ‖z‖ ≤ Real.sqrt (coordinateEnergy z) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
      Real.sqrt_le_sqrt (coordinate_sq_le_energy z i)
  nlinarith [Real.sq_sqrt hE, norm_nonneg z, Real.sqrt_nonneg (coordinateEnergy z)]

theorem coordinateEnergy_drift_bound {d : ℕ} (z w : Fin d → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hw : ‖w‖ ≤ K*‖z‖) :
    (∑ i, 2*z i*w i) ≤ (2*d*K)*coordinateEnergy z := by
  have hp (i : Fin d) : z i*w i ≤ K*coordinateEnergy z := by
    calc
      z i*w i ≤ |z i| * |w i| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ‖z‖*(K*‖z‖) := mul_le_mul (norm_le_pi_norm z i)
        ((norm_le_pi_norm w i).trans hw) (abs_nonneg _) (norm_nonneg _)
      _ = K*‖z‖^2 := by ring
      _ ≤ K*coordinateEnergy z := mul_le_mul_of_nonneg_left (norm_sq_le_coordinateEnergy z) hK
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hp i) (show (0:ℝ) ≤ 2 by norm_num))
  calc
    (∑ i, 2*z i*w i) = ∑ i : Fin d, 2*(z i*w i) := by congr 1; funext i; ring
    _ ≤ ∑ _i : Fin d, 2*(K*coordinateEnergy z) := hs
    _ = (2*d*K)*coordinateEnergy z := by simp; ring

theorem ac_coordinateEnergy {d : ℕ} {z : ℝ → Fin d → ℝ} {a b : ℝ}
    (hz : AbsolutelyContinuousOnInterval z a b) :
    AbsolutelyContinuousOnInterval (fun t => coordinateEnergy (z t)) a b := by
  have hc (i : Fin d) : AbsolutelyContinuousOnInterval (fun t => z t i) a b :=
    ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).lipschitzWith).comp_absolutelyContinuousOnInterval hz
  have hsum (I : Finset (Fin d)) :
      AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ I, (z t i)^2) a b := by
    induction I using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (0:ℝ))).contDiffOn.absolutelyContinuousOnInterval
    | @insert i I hi ih =>
      convert! ((hc i).mul (hc i)).add ih using 1
      funext t
      simp [Finset.sum_insert hi, pow_two]
  exact hsum Finset.univ

theorem hasDerivAt_coordinateEnergy {d : ℕ} {z : ℝ → Fin d → ℝ}
    {w : Fin d → ℝ} {t : ℝ} (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => coordinateEnergy (z s)) (∑ i, 2*z t i*w i) t := by
  apply HasDerivAt.fun_sum
  intro i _
  have hi := ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt t hz
  convert! hi.pow 2 using 1
  simp

/-- A.e. Gronwall estimate for finite-dimensional AC trajectories. The
constant is deliberately coarse; no everywhere differentiability is assumed. -/
theorem ae_energy_comparison {d : ℕ} {z v : ℝ → Fin d → ℝ} {T K : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hz : AbsolutelyContinuousOnInterval z 0 T)
    (hode : ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt z (v s) s)
    (hv : ∀ᵐ s, s ∈ Icc 0 T → ‖v s‖ ≤ K*‖z s‖) :
    coordinateEnergy (z T) ≤ coordinateEnergy (z 0)*Real.exp ((2*d*K)*T) := by
  have hcmp := exponential_lower_comparison
    (x := fun t => -coordinateEnergy (z t))
    (v := fun t => -(∑ i, 2*z t i*v t i)) (q := 0) (C := -(2*d*K)) hT
    (ac_coordinateEnergy hz).neg
    (by
      filter_upwards [hode] with s hs hmem
      exact (hasDerivAt_coordinateEnergy (hs hmem)).neg)
    (by
      filter_upwards [hv] with s hs hmem
      have h := coordinateEnergy_drift_bound (z s) (v s) hK (hs hmem)
      linarith)
  simpa only [neg_neg, sub_zero, zero_sub, zero_add, neg_mul, neg_le_neg_iff] using hcmp

/-- Polynomial mass action is jointly smooth in the rates and the state. -/
theorem contDiff_massAction_joint {d m : ℕ} (source target : Fin m → Fin d → ℕ) :
    ContDiff ℝ 1 (fun p : (Fin m → ℝ) × (Fin d → ℝ) =>
      massAction source target p.1 p.2) := by
  unfold massAction
  fun_prop

/-- Measurable bounded schedules give an integrable reaction field along
every continuous path on a compact time interval. This verifies an analytic
ingredient for existence; it does not assert a fixed point exists. -/
theorem massAction_integrableOn_comp {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) {k : ℝ → Fin m → ℝ}
    {x : ℝ → Fin d → ℝ} {a b B : ℝ}
    (hk : AEStronglyMeasurable k volume)
    (hb : ∀ᵐ s, s ∈ Icc a b → ‖k s‖ ≤ B)
    (hx : ContinuousOn x (Icc a b)) :
    IntegrableOn (fun s => massAction source target (k s) (x s)) (Icc a b) volume := by
  have hf := (contDiff_massAction_joint source target).continuous
  have hm := hf.comp_aestronglyMeasurable
    (hk.restrict.prodMk (hx.aestronglyMeasurable measurableSet_Icc))
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  let R := max B Cx
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin m → ℝ) × (Fin d → ℝ)) R).exists_bound_of_continuousOn
    hf.continuousOn
  apply IntegrableOn.of_bound isCompact_Icc.measure_lt_top hm C
  filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem measurableSet_Icc] with s hs hmem
  apply hC (k s, x s)
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨(hs hmem).trans (le_max_left _ _), (hCx s hmem).trans (le_max_right _ _)⟩

/-- One spatial Lipschitz constant works for all rates and states in a
fixed ball. This is uniform over arbitrary temporal switching of the rates. -/
theorem massAction_uniform_lipschitz {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ k : Fin m → ℝ, ‖k‖ ≤ R →
      LipschitzOnWith K (massAction source target k) (Metric.closedBall 0 R) := by
  obtain ⟨K, hK⟩ := ((contDiff_massAction_joint source target).contDiffOn).exists_lipschitzOnWith
    (by decide) (convex_closedBall (0 : (Fin m → ℝ) × (Fin d → ℝ)) R)
      (isCompact_closedBall 0 R)
  refine ⟨K, ?_⟩
  intro k hk
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hpx : (k,x) ∈ Metric.closedBall (0 : (Fin m → ℝ) × (Fin d → ℝ)) R := by
    simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using
      And.intro hk (show ‖x‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  have hpy : (k,y) ∈ Metric.closedBall (0 : (Fin m → ℝ) × (Fin d → ℝ)) R := by
    simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using
      And.intro hk (show ‖y‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
  simpa [Prod.dist_eq, max_eq_right (dist_nonneg : 0 ≤ dist x y)] using hK.dist_le_mul (k,x) hpx (k,y) hpy

/-- One continuous-dependence estimate works for all schedules whose rates
and two specified trajectories stay in the prescribed ball. -/
theorem massAction_energy_stability {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ (T : ℝ), 0 ≤ T → ∀ (k : ℝ → Fin m → ℝ)
      (x y : ℝ → Fin d → ℝ),
      (∀ᵐ s, s ∈ Icc 0 T → ‖k s‖ ≤ R) →
      (∀ s ∈ Icc 0 T, ‖x s‖ ≤ R ∧ ‖y s‖ ≤ R) →
      AbsolutelyContinuousOnInterval x 0 T → AbsolutelyContinuousOnInterval y 0 T →
      (∀ᵐ s, s ∈ Icc 0 T → HasDerivAt x (massAction source target (k s) (x s)) s) →
      (∀ᵐ s, s ∈ Icc 0 T → HasDerivAt y (massAction source target (k s) (y s)) s) →
      ∀ t ∈ Icc 0 T, coordinateEnergy (x t-y t) ≤
        coordinateEnergy (x 0-y 0)*Real.exp ((2*d*(K:ℝ))*t) := by
  obtain ⟨K, hK⟩ := massAction_uniform_lipschitz source target R
  refine ⟨K, ?_⟩
  intro T hT k x y hk hb hx hy hdx hdy t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2
  apply ae_energy_comparison ht.1 K.coe_nonneg ((hx.sub hy).mono hsub)
    (v := fun s => massAction source target (k s) (x s)-massAction source target (k s) (y s))
  · filter_upwards [hdx, hdy] with s hsx hsy hmem
    exact (hsx ⟨hmem.1, hmem.2.trans ht.2⟩).sub (hsy ⟨hmem.1, hmem.2.trans ht.2⟩)
  · filter_upwards [hk] with s hs hmem
    have hsT : s ∈ Icc 0 T := ⟨hmem.1, hmem.2.trans ht.2⟩
    have hxs : x s ∈ Metric.closedBall 0 R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hb s hsT).1
    have hys : y s ∈ Metric.closedBall 0 R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hb s hsT).2
    simpa [dist_eq_norm] using (hK (k s) (hs hsT)).dist_le_mul (x s) hxs (y s) hys

/-- Uniqueness for existing nonlinear AC solutions with essentially bounded
rates. Rate schedules equal a.e. yield the same trajectory at every time.
No positivity, weak reversibility, or time continuity is needed. -/
theorem massAction_unique_ae_rates {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) {k l : ℝ → Fin m → ℝ}
    {x y : ℝ → Fin d → ℝ} {T B : ℝ} (hT : 0 ≤ T)
    (hk : ∀ᵐ s, s ∈ Icc 0 T → ‖k s‖ ≤ B)
    (hkl : ∀ᵐ s, s ∈ Icc 0 T → k s = l s)
    (hx : AbsolutelyContinuousOnInterval x 0 T) (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hdx : ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt x (massAction source target (k s) (x s)) s)
    (hdy : ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt y (massAction source target (l s) (y s)) s)
    (hinit : x 0 = y 0) : ∀ t ∈ Icc 0 T, x t = y t := by
  have hxc : ContinuousOn x (Icc 0 T) := by simpa [uIcc_of_le hT] using hx.continuousOn
  have hyc : ContinuousOn y (Icc 0 T) := by simpa [uIcc_of_le hT] using hy.continuousOn
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨Cy, hCy⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  let R := max B (max Cx Cy)
  obtain ⟨K, hK⟩ := massAction_energy_stability source target R
  have hkR : ∀ᵐ s, s ∈ Icc 0 T → ‖k s‖ ≤ R := by
    filter_upwards [hk] with s hs hmem
    exact (hs hmem).trans (le_max_left _ _)
  have hb : ∀ s ∈ Icc 0 T, ‖x s‖ ≤ R ∧ ‖y s‖ ≤ R := by
    intro s hs
    exact ⟨(hCx s hs).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hCy s hs).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hdyk : ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt y (massAction source target (k s) (y s)) s := by
    filter_upwards [hdy, hkl] with s hs he hmem
    rw [he hmem]
    exact hs hmem
  intro t ht
  have hE := hK T hT k x y hkR hb hx hy hdx hdyk t ht
  have hzero : coordinateEnergy (x t-y t) ≤ 0 := by
    simpa [hinit, coordinateEnergy] using hE
  funext i
  have hi := (coordinate_sq_le_energy (x t-y t) i).trans hzero
  simp only [Pi.sub_apply] at hi
  nlinarith [sq_nonneg (x t i-y t i)]

end Maths.Reaction
