import Maths.Reaction.IntermittentData
import Maths.Reaction.MassActionUniqueness

/-! Joint continuous dependence on the starting point and a constant
perturbation of every rate. Include the squared perturbation in the
energy so that the estimate still holds where the paths meet. -/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal

variable {d m : ℕ}

private theorem perturbed_energy {z w : ℝ → Fin d → ℝ} {T K a : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hz : AbsolutelyContinuousOnInterval z 0 T)
    (hd : ∀ᵐ s, 0 ≤ s → HasDerivAt z (w s) s)
    (hw : ∀ᵐ s, 0 ≤ s → ‖w s‖ ≤ K * max |a| ‖z s‖) :
    ‖z T‖ ^ 2 ≤ (coordinateEnergy (z 0) + a ^ 2) * Real.exp ((2*d*K)*T) := by
  have hcmp := exponential_lower_comparison
    (x := fun s => -coordinateEnergy (z s))
    (v := fun s => -(∑ i, 2*z s i*w s i)) (q := a^2) (C := -(2*d*K)) hT
    (ac_coordinateEnergy hz).neg
    (by
      filter_upwards [hd] with s hs hmem
      exact (hasDerivAt_coordinateEnergy (hs hmem.1)).neg)
    (by
      filter_upwards [hw] with s hs hmem
      let M := max |a| ‖z s‖
      have h0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
      have hm : M^2 ≤ a^2 + coordinateEnergy (z s) := by
        unfold M
        rcases le_total |a| ‖z s‖ with h | h
        · rw [max_eq_right h]
          exact (norm_sq_le_coordinateEnergy _).trans (le_add_of_nonneg_left (sq_nonneg a))
        · rw [max_eq_left h, sq_abs]
          exact le_add_of_nonneg_right (coordinateEnergy_nonneg _)
      have hi (i : Fin d) : 2*z s i*w s i ≤ 2*K*(a^2+coordinateEnergy (z s)) := by
        calc
          _ = 2*(z s i*w s i) := by ring
          _ ≤ 2*(|z s i| * |w s i|) := by
            rw [← abs_mul]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
          _ ≤ 2*(M*(K*M)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul ((norm_le_pi_norm (z s) i).trans (le_max_right _ _))
              ((norm_le_pi_norm (w s) i).trans (hs hmem.1)) (abs_nonneg _) h0
          _ = 2*K*M^2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith only [hsum])
  rw [neg_neg] at hcmp
  exact (norm_sq_le_coordinateEnergy _).trans (by linarith only [hcmp, sq_nonneg a])

/-- A solution in a fixed positive class, with no assumption of periodicity. -/
structure ClassSolution (source target : Fin m → Fin d → ℕ) (c : Fin d → ℝ)
    (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ) : Prop where
  ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b
  ode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t
  mem : ∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c

noncomputable def shiftRates (k : ℝ → Fin m → ℝ) (a : ℝ) (t : ℝ) (e : Fin m) :=
  k t e + a

theorem continuousOn_shift_endpoint {α : Type*} [TopologicalSpace α]
    {source target : Fin m → Fin d → ℕ} {c : Fin d → ℝ} {k : ℝ → Fin m → ℝ}
    {A : Set α} {a : α → ℝ} {y : α → ℝ → Fin d → ℝ} {B T : ℝ}
    (hT : 0 ≤ T) (hB : ∀ z ∈ positiveStoichiometricClass source target c, ‖z‖ ≤ B)
    (hk : ∀ᵐ t, 0 ≤ t → InRateBox 0 1 (k t)) (ha : MapsTo a A (Icc 0 1))
    (hsol : ∀ p ∈ A, ClassSolution source target c (shiftRates k (a p)) (y p))
    (hcont : ContinuousOn a A) (hstart : ContinuousOn (fun p => y p 0) A) :
    ContinuousOn (fun p => y p T) A := by
  let R := max 2 B
  obtain ⟨K, hK⟩ := ((contDiff_massAction_joint source target).contDiffOn).exists_lipschitzOnWith
    (by decide) (convex_closedBall (0 : (Fin m → ℝ) × (Fin d → ℝ)) R)
      (isCompact_closedBall 0 R)
  intro p hp
  let F (q : α) := (coordinateEnergy (y q 0 - y p 0) + (a q - a p)^2) *
    Real.exp ((2*d*(K:ℝ))*T)
  have hf : ContinuousWithinAt F A p := by
    have hc : Continuous (coordinateEnergy (d := d)) := by unfold coordinateEnergy; fun_prop
    exact ((hc.continuousAt.comp_continuousWithinAt ((hstart p hp).sub continuousWithinAt_const)).add
      (((hcont p hp).sub continuousWithinAt_const).pow 2)).mul continuousWithinAt_const
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hzero : F p = 0 := by simp [F, coordinateEnergy]
  filter_upwards [self_mem_nhdsWithin, hf.eventually (Iio_mem_nhds
    (show F p < ε^2 by rw [hzero]; positivity))] with q hq hsmall
  let vp (r : α) := fun t => massAction source target (shiftRates k (a r) t) (y r t)
  have hE : ‖y q T - y p T‖ ^ 2 ≤ F q := by
    apply perturbed_energy (z := y q - y p) (w := vp q - vp p)
      (a := a q - a p) hT K.coe_nonneg
      (((hsol q hq).ac 0 T le_rfl hT).sub ((hsol p hp).ac 0 T le_rfl hT))
    · filter_upwards [(hsol q hq).ode, (hsol p hp).ode] with t ht ht' ht0
      exact (ht ht0).sub (ht' ht0)
    · filter_upwards [hk] with t ht ht0
      let P (r : α) := (shiftRates k (a r) t, y r t)
      have hmem (r : α) (hr : r ∈ A) : P r ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        refine max_le (le_trans ?_ (le_max_left 2 B))
          ((hB _ ((hsol r hr).mem t ht0)).trans (le_max_right _ _))
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
        intro e
        change ‖k t e + a r‖ ≤ (2:ℝ)
        have ht' : k t e ∈ Icc (0 : ℝ) 1 := ht ht0 e
        have hr' := ha hr
        rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg ht'.1 hr'.1)]
        linarith [ht'.2, hr'.2]
      have hv := hK.dist_le_mul _ (hmem q hq) _ (hmem p hp)
      rw [dist_eq_norm, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hv
      refine hv.trans (mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) K.coe_nonneg)
      apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      intro e
      simp [P, shiftRates, Real.norm_eq_abs]
  change F q < ε^2 at hsmall
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hE.trans_lt hsmall)

end Maths.Reaction
