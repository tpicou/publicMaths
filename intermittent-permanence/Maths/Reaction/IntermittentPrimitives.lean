import Maths.Reaction.IntermittentClockData
import Maths.Reaction.LinearCaratheodory
import Mathlib.Topology.Order.IntermediateValue

/-!
## Cumulative reaction activity

Extending each forward rate by zero gives a locally integrable function on
the line. Adding all its cumulative activities to elapsed time produces a
clock whose inverse is 1-Lipschitz.
-/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- Each point has a neighborhood whose forward part fits inside one
admissible window. The strictly positive lower bound rules out a
nonintegrable window, for which the real integral would be zero. -/
private theorem activity_extension_integrable {f : ℝ → ℝ} {τ η : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) (hl : ∀ t, 0 ≤ t → η ≤ ∫ r in t..t+τ, f r) :
    LocallyIntegrable ((Ici 0).indicator f) volume := by
  intro x
  let a := max 0 (x - τ / 2)
  have ha : 0 ≤ a := le_max_left _ _
  have hi : IntervalIntegrable f volume a (a+τ) :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (hη.trans_le (hl a ha)).ne'
  have hI : IntegrableOn f (Icc a (a+τ)) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right hτ.le)).mp hi
  refine ⟨Ioo (x - τ/2) (x + τ/2), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  apply (integrableOn_indicator_iff measurableSet_Ici).mpr
  apply hI.mono_set
  intro y hy
  have hy' : y < x + τ/2 := hy.2.2
  exact ⟨max_le hy.1 hy.2.1.le, by linarith [show x - τ/2 ≤ a from le_max_right _ _]⟩

/-- A continuous real map fixing zero and expanding ordered increments
is an order isomorphism with a nonexpansive inverse. -/
private theorem clock_of_expansion {F : ℝ → ℝ} (hc : Continuous F) (hz : F 0 = 0)
    (hinc : ∀ a b, a ≤ b → b - a ≤ F b - F a) :
    ∃ u : ℝ ≃o ℝ, (u : ℝ → ℝ) = F ∧ LipschitzWith 1 u.symm := by
  have hm : StrictMono F := by
    intro a b hab
    exact sub_pos.mp ((sub_pos.mpr hab).trans_le (hinc a b hab.le))
  have hs : Function.Surjective F := by
    intro y
    rcases le_total 0 y with hy | hy
    · obtain ⟨x, _, he⟩ := intermediate_value_Icc hy hc.continuousOn
        (show y ∈ Icc (F 0) (F y) from ⟨by linarith, by linarith [hinc 0 y hy]⟩)
      exact ⟨x, he⟩
    · obtain ⟨x, _, he⟩ := intermediate_value_Icc hy hc.continuousOn
        (show y ∈ Icc (F y) (F 0) from ⟨by linarith [hinc y 0 hy], by linarith⟩)
      exact ⟨x, he⟩
  let u := StrictMono.orderIsoOfSurjective F hm hs
  refine ⟨u, rfl, LipschitzWith.of_dist_le_mul ?_⟩
  have hdist (a b : ℝ) (hab : a ≤ b) : dist (u.symm a) (u.symm b) ≤ dist a b := by
    have h := u.symm.monotone hab
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    have h' : u.symm b - u.symm a ≤ u (u.symm b) - u (u.symm a) := hinc _ _ h
    simpa only [OrderIso.apply_symm_apply] using h'
  intro a b
  simp only [NNReal.coe_one, one_mul]
  rcases le_total a b with hab | hba
  · exact hdist a b hab
  · rw [dist_comm, dist_comm a b]
    exact hdist b a hba

private theorem clock_ac {m : ℕ} {p : Fin m → ℝ → ℝ} {a b : ℝ}
    (hac : ∀ e, AbsolutelyContinuousOnInterval (p e) a b) :
    AbsolutelyContinuousOnInterval (fun t => t + ∑ e, p e t) a b := by
  have hsum (S : Finset (Fin m)) :
      AbsolutelyContinuousOnInterval (fun t => ∑ e ∈ S, p e t) a b := by
    induction S using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (0:ℝ))).contDiffOn.absolutelyContinuousOnInterval
    | @insert e S he ih =>
      simp_rw [Finset.sum_insert he]
      exact (hac e).add ih
  have hid : AbsolutelyContinuousOnInterval (fun t => t) a b :=
    contDiff_id.contDiffOn.absolutelyContinuousOnInterval
  exact hid.add (hsum Finset.univ)

/-- Integrate each rate separately, then use the sum of all the
primitives plus elapsed time as the new time variable. -/
theorem activity_primitives_with_speed {m : ℕ} (U η : Fin m → ℝ) (τ : ℝ) (k : ℝ → Fin m → ℝ)
    (hη : ∀ e, 0 < η e) (hτ : 0 < τ) (hk : ActivityRates U η τ k) :
    ∃ (u : ℝ ≃o ℝ) (p : Fin m → ℝ → ℝ),
      ActivityPrimitives k U η τ u (fun t => 1 + ∑ e, k t e) p := by
  let f (e : Fin m) := (Ici 0).indicator (fun r => k r e)
  have hf (e : Fin m) : LocallyIntegrable (f e) volume :=
    activity_extension_integrable (hη e) hτ (fun t ht => hk.lower t ht e)
  have heq (e : Fin m) (r : ℝ) (hr : 0 ≤ r) : f e r = k r e :=
    Set.indicator_of_mem hr _
  have hnn (e : Fin m) : ∀ᵐ r, 0 ≤ f e r := by
    filter_upwards [hk.nonneg] with r hkr
    by_cases hr : 0 ≤ r
    · rw [heq e r hr]
      exact hkr hr e
    · exact (Set.indicator_of_notMem (show r ∉ Ici 0 from hr) _).symm.le
  let p (e : Fin m) := primitive (f e)
  have hdiff (e : Fin m) (a b : ℝ) :
      p e b - p e a = ∫ r in a..b, f e r :=
    intervalIntegral.integral_interval_sub_left
      (locallyIntegrable_interval (hf e) 0 b) (locallyIntegrable_interval (hf e) 0 a)
  have hp (e : Fin m) : Monotone (p e) := by
    intro a b hab
    rw [← sub_nonneg, hdiff]
    exact intervalIntegral.integral_nonneg_of_ae hab (hnn e)
  have hwin (a : ℝ) (ha : 0 ≤ a) (e : Fin m) :
      p e (a+τ) - p e a = ∫ r in a..a+τ, k r e := by
    rw [hdiff]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (le_add_of_nonneg_right hτ.le)] at hr
    exact heq e r (ha.trans hr.1)
  let F (t : ℝ) := t + ∑ e, p e t
  have hcont (e : Fin m) : Continuous (p e) := continuous_primitive_of_locallyIntegrable (hf e)
  have hc : Continuous F := continuous_id.add (continuous_finsetSum _ (fun e _ => hcont e))
  have hz : F 0 = 0 := by simp [F, p, primitive]
  have hsub (a b : ℝ) : F b - F a = b - a + ∑ e, (p e b - p e a) := by
    rw [Finset.sum_sub_distrib, ← add_sub_add_comm]
  have hinc (a b : ℝ) (hab : a ≤ b) : b - a ≤ F b - F a := by
    rw [hsub]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => sub_nonneg.mpr (hp e hab))
  obtain ⟨u, hu, hlip⟩ := clock_of_expansion hc hz hinc
  refine ⟨u, p, ?_, ?_, hlip, ?_, ?_, hp, ?_, ?_, ?_⟩
  · rw [hu, hz]
  · intro t ht
    rw [hu]
    simpa only [hz, sub_zero] using hinc 0 t ht
  · intro a b ha hab
    rw [hu]
    apply clock_ac
    intro e
    apply (primitive_ac (hf e) (ha.trans hab)).mono
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc ha le_rfl
  · have hd : ∀ᵐ t, ∀ e, HasDerivAt (p e) (f e t) t :=
      ae_all_iff.mpr fun e => (_root_.LocallyIntegrable.ae_hasDerivAt_integral (hf e)).mono
        (fun t ht => ht 0)
    filter_upwards [hd, hk.nonneg] with t ht hkt ht0
    have hder (e : Fin m) : HasDerivAt (p e) (k t e) t := by rw [← heq e t ht0]; exact ht e
    refine ⟨?_, add_nonneg zero_le_one (Finset.sum_nonneg fun e _ => hkt ht0 e), hder⟩
    rw [hu]
    exact (hasDerivAt_id' t).add (HasDerivAt.fun_sum (fun e _ => hder e))
  · intro a b hab e
    rw [hu, hsub]
    apply le_add_of_nonneg_of_le (sub_nonneg.mpr hab)
    exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hp j hab)) (Finset.mem_univ e)
  · intro a ha e
    rw [hwin a ha]
    exact hk.lower a ha e
  · intro a ha
    rw [hu, ← sub_le_iff_le_add', hsub, add_sub_cancel_left]
    apply add_le_add le_rfl
    exact Finset.sum_le_sum fun e _ => (hwin a ha e).le.trans (hk.upper a ha e)

theorem activity_primitives {m : ℕ} (U η : Fin m → ℝ) (τ : ℝ) (k : ℝ → Fin m → ℝ)
    (hη : ∀ e, 0 < η e) (hτ : 0 < τ) (hk : ActivityRates U η τ k) :
    ∃ (u : ℝ ≃o ℝ) (v : ℝ → ℝ) (p : Fin m → ℝ → ℝ), ActivityPrimitives k U η τ u v p := by
  obtain ⟨u, p, hp⟩ := activity_primitives_with_speed U η τ k hη hτ hk
  exact ⟨u, _, p, hp⟩

end Maths.Reaction
