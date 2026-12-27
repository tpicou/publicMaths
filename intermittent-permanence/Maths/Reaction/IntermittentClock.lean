import Maths.Reaction.IntermittentClockData
import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- The inverse clock contracts lengths. The difference between Lebesgue
measure and its pushforward by the clock is the Stieltjes measure of
`s ↦ s - u.symm s`. In particular a null set pulls back to a null set. -/
private theorem activity_clock_pull (u : ℝ ≃o ℝ) (hlip : LipschitzWith 1 u.symm)
    (P : ℝ → Prop) (hP : ∀ᵐ s, P s) : ∀ᵐ t, P (u t) := by
  have hm : Monotone (fun s => s - u.symm s) := by
    intro a b hab
    have h := hlip.dist_le_mul b a
    simp only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr (u.symm.monotone hab)), NNReal.coe_one, one_mul] at h
    dsimp
    linarith
  let g : StieltjesFunction ℝ := ⟨fun s => s - u.symm s, hm,
    fun _ => (continuous_id.sub u.symm.continuous).continuousWithinAt⟩
  have heq : (volume : Measure ℝ) = Measure.map u volume + g.measure := by
    apply Measure.ext_of_Ioc
    intro a b hab
    rw [Measure.add_apply, Measure.map_apply u.continuous.measurable measurableSet_Ioc,
      u.preimage_Ioc, Real.volume_Ioc, Real.volume_Ioc, g.measure_Ioc,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (u.symm.monotone hab.le))
        (sub_nonneg.mpr (g.mono hab.le))]
    congr 1
    change b - a = u.symm b - u.symm a + ((b - u.symm b) - (a - u.symm a))
    ring
  rw [heq] at hP
  exact ae_of_ae_map u.continuous.aemeasurable (ae_add_measure_iff.mp hP).1

/-- In activity time each cumulative rate integral is monotone and
1-Lipschitz. Its derivative supplies a bounded rate. Each new window
contains the image of an entire original window. -/
theorem activity_clock {m : ℕ} (U η : Fin m → ℝ) (τ : ℝ) (k : ℝ → Fin m → ℝ)
    (hU : ∀ e, 0 < U e) (hτ : 0 < τ) (u : ℝ ≃o ℝ) (v : ℝ → ℝ)
    (p : Fin m → ℝ → ℝ) (hp : ActivityPrimitives k U η τ u v p) :
    ∃ k' : ℝ → Fin m → ℝ, WindowRates 1 η (τ + ∑ e, U e) k' ∧ ActivityClock k k' u v := by
  let f (e : Fin m) := p e ∘ u.symm
  have hmono (e : Fin m) : Monotone (f e) := (hp.mono e).comp u.symm.monotone
  have hlip (e : Fin m) : LipschitzWith 1 (f e) := by
    have hdist (a b : ℝ) (hab : a ≤ b) : dist (f e b) (f e a) ≤ dist b a := by
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((hmono e) hab)),
        abs_of_nonneg (sub_nonneg.mpr hab)]
      simpa only [f, Function.comp_apply, OrderIso.apply_symm_apply] using
        hp.inc _ _ (u.symm.monotone hab) e
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [NNReal.coe_one, one_mul]
    rcases le_total b a with h | h
    · exact hdist _ _ h
    · rw [dist_comm, dist_comm a b]
      exact hdist _ _ h
  let k' : ℝ → Fin m → ℝ := fun s e => deriv (f e) s
  refine ⟨k', ⟨?_, ?_, ?_⟩, hp.zero, hp.ge, hp.ac, activity_clock_pull u hp.lip, ?_⟩
  · exact (Measurable.of_eval (f := k') (fun e => measurable_deriv (f e))).aestronglyMeasurable
  · filter_upwards with s _ e
    refine ⟨(hmono e).deriv_nonneg, ?_⟩
    have hn := norm_deriv_le_of_lipschitz (x₀ := s) (hlip e)
    exact (le_abs_self _).trans hn
  · intro s hs e
    have hH := add_nonneg hτ.le (Finset.sum_nonneg (s := Finset.univ) (fun j _ => (hU j).le))
    have hac : AbsolutelyContinuousOnInterval (f e) s (s + (τ + ∑ j, U j)) := by
      apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
      rw [uIcc_of_le (le_add_of_nonneg_right hH)]
      exact (hlip e).lipschitzOnWith
    have ha : 0 ≤ u.symm s := u.le_symm_apply.mpr (by rwa [hp.zero])
    have hle : u.symm s + τ ≤ u.symm (s + (τ + ∑ j, U j)) :=
      u.le_symm_apply.mpr (by simpa using hp.upper _ ha)
    exact ((hp.lower _ ha e).trans (sub_le_sub (hp.mono e hle) le_rfl)).trans_eq
      hac.integral_deriv_eq_sub.symm
  · have hd : ∀ᵐ s, ∀ e, DifferentiableAt ℝ (f e) s :=
      ae_all_iff.mpr (fun e => (hlip e).ae_differentiableAt_real)
    filter_upwards [hp.deriv, activity_clock_pull u hp.lip _ hd] with t ht hdt ht0
    obtain ⟨hu, hv, hpk⟩ := ht ht0
    refine ⟨hu, hv, ?_⟩
    funext e
    have heq : f e ∘ u = p e := by funext t; simp [f]
    have hcomp := (hdt e).hasDerivAt.scomp t hu
    rw [heq] at hcomp
    exact (hpk e).unique hcomp

end Maths.Reaction
