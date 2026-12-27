import Maths.Reaction.IntermittentIntegrated
import Maths.Reaction.IntermittentPeriod
import Maths.Reaction.IntermittentDependence
import Maths.Reaction.IntermittentBrouwer
import Maths.Reaction.IntermittentFixedLimit
import Mathlib.Tactic.Choose

/-! A fixed activity clock for the entire family of perturbations.
A positive constant in clock time adds a multiple of the clock speed
to the original rate. The latter perturbation is still periodic. -/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal

variable {d m : ℕ} {source target : Fin m → Fin d → ℕ}
  {k b : ℝ → Fin m → ℝ} {T : ℝ} {a : Fin m → ℝ} {c : Fin d → ℝ}

private noncomputable def perturb (k : ℝ → Fin m → ℝ) (δ : ℝ) (t : ℝ) (e : Fin m) :=
  k t e + (1 + ∑ f, k t f) * δ

private theorem shifted_meas (hb : AEStronglyMeasurable b volume) (δ : ℝ) :
    AEStronglyMeasurable (shiftRates b δ) volume :=
  hb.add (aestronglyMeasurable_const (b := fun _ => δ))

private theorem shifted_box (hb : ∀ᵐ t, 0 ≤ t → InRateBox 0 1 (b t))
    {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ t, 0 ≤ t → InRateBox (fun _ => δ) (fun _ => 2) (shiftRates b δ t) := by
  filter_upwards [hb] with t ht ht0 e
  have h : b t e ∈ Icc (0 : ℝ) 1 := ht ht0 e
  exact ⟨le_add_of_nonneg_left h.1, show b t e + δ ≤ 2 by linarith [h.2, hδ.2]⟩

private theorem shifted_window {W : ℝ} (hb : WindowRates 1 a W b)
    (ha : ∀ e, 0 < a e) (hW : 0 < W) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    WindowRates (fun _ => 2) a W (shiftRates b δ) := by
  refine ⟨shifted_meas hb.meas δ, ?_, ?_⟩
  · filter_upwards [shifted_box hb.box hδ] with t ht ht0 e
    exact ⟨hδ.1.trans (ht ht0 e).1, (ht ht0 e).2⟩
  · intro t ht e
    have h := hb.lower t ht e
    have hi : IntervalIntegrable (fun s => b s e) volume t (t + W) :=
      intervalIntegral.intervalIntegrable_of_integral_ne_zero ((ha e).trans_le h).ne'
    unfold shiftRates
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hW.le hδ.1))

private theorem pull_shift {u : ℝ ≃o ℝ}
    (hclock : ActivityClock k b u (fun t => 1 + ∑ f, k t f))
    (hb : ∀ᵐ t, 0 ≤ t → InRateBox 0 1 (b t))
    {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) {y : ℝ → Fin d → ℝ}
    (hy : ClassSolution source target c (shiftRates b δ) y) :
    ClassSolution source target c (perturb k δ) (y ∘ u) := by
  have hu : ActivityClock (perturb k δ) (shiftRates b δ) u (fun t => 1 + ∑ f, k t f) := by
    refine ⟨hclock.zero, hclock.ge, hclock.ac, hclock.pull, ?_⟩
    filter_upwards [hclock.deriv] with t ht ht0
    obtain ⟨hd, hn, he⟩ := ht ht0
    refine ⟨hd, hn, ?_⟩
    funext e
    have he' := congrFun he e
    simp only [Pi.smul_apply, smul_eq_mul] at he'
    simp only [perturb, Pi.smul_apply, smul_eq_mul, shiftRates, mul_add]
    exact congrArg (· + (1 + ∑ f, k t f) * δ) he'
  have hbox : ∀ᵐ t, 0 ≤ t → InRateBox 0 (fun _ => ((2 : ℝ≥0) : ℝ)) (shiftRates b δ t) := by
    filter_upwards [shifted_box hb hδ] with t ht ht0 e
    exact ⟨hδ.1.trans (ht ht0 e).1, by simpa using (ht ht0 e).2⟩
  obtain ⟨hac, hd⟩ := activity_pullback_bound source target hu hbox hy.ac hy.ode
  exact ⟨hac, hd, fun t ht => hy.mem _ (ht.trans (hu.ge t ht))⟩

private theorem positive_shift_fixed (hendo : Endotactic source target)
    (hc : ∀ i, 0 < c i) (hT : 0 ≤ T) {B : ℝ}
    (hB : ∀ z ∈ positiveStoichiometricClass source target c, ‖z‖ ≤ B)
    (hb : ∀ᵐ t, 0 ≤ t → InRateBox 0 1 (b t)) (hmeas : AEStronglyMeasurable b volume)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (Y : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (hY : ∀ z ∈ positiveStoichiometricClass source target c,
      Y z 0 = z ∧ ClassSolution source target c (shiftRates b δ) (Y z)) :
    ∃ z ∈ positiveStoichiometricClass source target c, Y z T = z := by
  have hδ' := Ioc_subset_Icc_self hδ
  obtain ⟨K, _, hK, hcv, hne, hKP, _, _, _, h⟩ :=
    endotactic_measurable_common_absorber source target hendo (fun _ => δ)
      (fun _ => 2) (fun _ => hδ.1) (fun _ => hδ.2.trans (by norm_num)) c hc
  obtain ⟨_, _, hs⟩ := h K hK hKP
  have hcont : ContinuousOn (fun z => Y z T) K := by
    apply continuousOn_shift_endpoint (a := fun _ => δ) hT hB hb (fun _ _ => hδ')
      (fun z hz => (hY z (hKP hz)).2) continuousOn_const
    exact continuousOn_id.congr fun z hz => (hY z (hKP hz)).1
  have hmap : MapsTo (fun z => Y z T) K K := by
    intro z hz
    obtain ⟨x, _, _, _, _, _, hi, hu⟩ := hs _ (shifted_meas hmeas δ) (shifted_box hb hδ') z hz
    obtain ⟨h0, hy⟩ := hY z (hKP hz)
    change Y z T ∈ K
    rw [hu _ h0 hy.ac hy.ode T hT]
    exact hi hz _ hT
  obtain ⟨z, hz, he⟩ := intermittent_brouwer hK hcv hne hcont hmap
  exact ⟨z, hKP hz, he⟩

/-- A return at time T inherits the eventual floor already at time zero.
The compact set is independent of the perturbation and the starting point. -/
private theorem compact_returns (hendo : Endotactic source target)
    (w : Fin d → ℝ) (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i)
    (hcons : ∀ e, (∑ i, w i * reactionVector source target e i) = 0)
    (hT : 0 < T) (hnn : ∀ᵐ t, 0 ≤ t → ∀ e, 0 ≤ k t e)
    (hper : ∀ᵐ t, 0 ≤ t → k (t + T) = k t)
    (ha : ∀ e, 0 < a e) (hint : ∀ e, (∫ t in (0:ℝ)..T, k t e) = a e)
    {B : ℝ} (hB : ∀ z ∈ positiveStoichiometricClass source target c, ‖z‖ ≤ B) :
    ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K ⊆ positiveStoichiometricClass source target c ∧
      ∀ δ ∈ Icc (0:ℝ) 1, ∀ x, ClassSolution source target c (perturb k δ) x →
        x T = x 0 → x 0 ∈ K := by
  have hW := add_nonneg hT.le (Finset.sum_nonneg (s := Finset.univ) fun e _ => (ha e).le)
  obtain ⟨ε, he, hentry⟩ := endotactic_integrated_permanence source target hendo c w
    hc hw hcons (fun e => a e + (T + ∑ f, a f)) a T ha
    (fun _ => le_add_of_nonneg_right hW) hT
  let S := {z | z - c ∈ stoichiometricSpace source target}
  have hs : IsClosed S :=
    (stoichiometricSpace source target).closed_of_finiteDimensional.preimage
      (continuous_id.sub continuous_const)
  refine ⟨(Metric.closedBall 0 B ∩ S) ∩ Ici (fun _ => ε),
    ((isCompact_closedBall _ _).inter_right hs).inter_right isClosed_Ici,
    fun z hz => ⟨fun i => he.trans_le (hz.2 i), hz.1.2⟩, ?_⟩
  intro δ hδ x hx hreturn
  have hinit := hx.mem 0 le_rfl
  refine ⟨⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hB _ hinit,
    hinit.2⟩, ?_⟩
  obtain ⟨D, _, hsol⟩ := hentry {x 0} isCompact_singleton (singleton_subset_iff.mpr hinit)
  obtain ⟨hk, hp⟩ := periodic_activity_perturb hT hnn hper ha hint hδ
  obtain ⟨y, hzero, hac, hd, _, hfloor, hu⟩ := hsol (perturb k δ) hk (x 0) rfl
  have hyT := (hu x rfl hx.ac hx.ode T hT.le).symm.trans hreturn
  have hy := periodic_solution_of_return source target hT hp hac hd hu hyT
  have heq (n : ℕ) : y (n*T) = x 0 := by
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hy _ (by positivity), ih]
  obtain ⟨n, hn⟩ := exists_nat_ge (D/T)
  intro i
  exact heq n ▸ hfloor _ ((div_le_iff₀ hT).mp hn) i

private theorem shifted_flow (source target : Fin m → Fin d → ℕ)
    (w : Fin d → ℝ) (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i)
    (hcons : ∀ e, (∑ i, w i * reactionVector source target e i) = 0)
    {W : ℝ} (hW : 0 < W) (ha : ∀ e, 0 < a e) (hb : WindowRates 1 a W b) :
    ∃ Y : ℝ → (Fin d → ℝ) → ℝ → Fin d → ℝ, ∀ δ ∈ Icc (0:ℝ) 1,
      ∀ z ∈ positiveStoichiometricClass source target c,
        Y δ z 0 = z ∧ ClassSolution source target c (shiftRates b δ) (Y δ z) := by
  obtain ⟨_, _, h⟩ := window_global source target (fun _ => 2) a W c w hc hw hcons
    (fun _ => by norm_num)
  have hs : ∀ δ ∈ Icc (0:ℝ) 1, ∀ z ∈ positiveStoichiometricClass source target c,
      ∃ y, y 0 = z ∧ ClassSolution source target c (shiftRates b δ) y := by
    intro δ hδ z hz
    obtain ⟨y, hy, hx, hm, _⟩ := h _ (shifted_window hb ha hW hδ) z hz
    exact ⟨y, hy, hx.ac, hx.ode, hm⟩
  choose! Y h0 hsol using hs
  exact ⟨Y, fun δ hδ z hz => ⟨h0 δ hδ z hz, hsol δ hδ z hz⟩⟩

/-- Corollary 5, with ordinary endotacticity and a.e. forward periodicity.
Strictly positive period totals also certify integrability on one period. -/
theorem endotactic_periodic_solution (source target : Fin m → Fin d → ℕ)
    (hendo : Endotactic source target) (c w : Fin d → ℝ)
    (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i)
    (hcons : ∀ e, (∑ i, w i * reactionVector source target e i) = 0)
    (k : ℝ → Fin m → ℝ) (T : ℝ) (hT : 0 < T)
    (hnn : ∀ᵐ t, 0 ≤ t → ∀ e, 0 ≤ k t e)
    (hper : ∀ᵐ t, 0 ≤ t → k (t + T) = k t)
    (hpos : ∀ e, 0 < ∫ t in (0:ℝ)..T, k t e) :
    ∃ x : ℝ → Fin d → ℝ,
      (∀ s t, 0 ≤ s → s ≤ t → AbsolutelyContinuousOnInterval x s t) ∧
      (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
      (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
      (∀ t, 0 ≤ t → x (t + T) = x t) := by
  let a := fun e => ∫ t in (0:ℝ)..T, k t e
  have ha : ∀ e, 0 < a e := hpos
  have hk := periodic_activity_rates hT hnn hper ha (fun e => rfl)
  obtain ⟨u, p, hp⟩ := activity_primitives_with_speed a a T k ha hT hk
  obtain ⟨b, hb, hu⟩ := activity_clock a a T k ha hT u _ p hp
  have hW := add_pos_of_pos_of_nonneg hT (Finset.sum_nonneg
    (s := Finset.univ) fun e _ => (ha e).le)
  obtain ⟨B, _, hB⟩ := conserved_class_bound source target c w hc hw hcons
  obtain ⟨Y, hY⟩ := shifted_flow source target w hc hw hcons hW ha hb
  obtain ⟨K, hK, hKP, hret⟩ := compact_returns hendo w hc hw hcons hT hnn hper ha
    (fun e => rfl) hB
  let F (δ : ℝ) (z : Fin d → ℝ) := Y δ z (u T)
  have hU := hT.le.trans (hu.ge T hT.le)
  have hcont : ContinuousOn (fun p : ℝ × (Fin d → ℝ) => F p.1 p.2) (Icc 0 1 ×ˢ K) := by
    apply continuousOn_shift_endpoint (a := Prod.fst) (y := fun p => Y p.1 p.2)
      hU hB hb.box (fun _ h => h.1)
      (fun p h => (hY p.1 h.1 p.2 (hKP h.2)).2) continuous_fst.continuousOn
    exact continuous_snd.continuousOn.congr fun p h => (hY p.1 h.1 p.2 (hKP h.2)).1
  have hf : ∀ δ ∈ Ioc (0:ℝ) 1, ∃ z ∈ K, F δ z = z := by
    intro δ hδ
    have hδ' := Ioc_subset_Icc_self hδ
    obtain ⟨z, hz, hfix⟩ := positive_shift_fixed hendo hc hU hB hb.box hb.meas hδ
      (Y δ) (hY δ hδ')
    obtain ⟨h0, hy⟩ := hY δ hδ' z hz
    have hinit : (Y δ z ∘ u) 0 = z := by rw [Function.comp_apply, hu.zero, h0]
    have hin := hret δ hδ' _ (pull_shift hu hb.box hδ' hy) (hfix.trans hinit.symm)
    exact ⟨z, hinit ▸ hin, hfix⟩
  obtain ⟨z, hz, hfix⟩ := fixed_point_at_zero hK hcont hf
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hz0, hy⟩ := hY 0 h0 z (hKP hz)
  let x := Y 0 z ∘ u
  have hx : ClassSolution source target c k x := by
    have hh := pull_shift hu hb.box h0 hy
    rw [show perturb k 0 = k by ext; simp [perturb]] at hh
    exact hh
  have hx0 : x 0 = z := by unfold x; rw [Function.comp_apply, hu.zero, hz0]
  refine ⟨x, hx.ac, hx.ode, hx.mem, periodic_solution_of_return source target
    hT hper hx.ac hx.ode ?_ (show x T = z from hfix)⟩
  intro y hy0 hac hd t ht
  exact activity_unique source target hu hb.box ht (hac 0 t le_rfl ht)
    (hx.ac 0 t le_rfl ht) hd hx.ode (hy0.trans hx0.symm)

/-- The periodic forcing statement for the networks of Theorem 1. -/
theorem weaklyReversible_periodic_solution (source target : Fin m → Fin d → ℕ)
    (hweak : WeaklyReversible source target) (c w : Fin d → ℝ)
    (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i)
    (hcons : ∀ e, (∑ i, w i * reactionVector source target e i) = 0)
    (k : ℝ → Fin m → ℝ) (T : ℝ) (hT : 0 < T)
    (hnn : ∀ᵐ t, 0 ≤ t → ∀ e, 0 ≤ k t e)
    (hper : ∀ᵐ t, 0 ≤ t → k (t + T) = k t)
    (hpos : ∀ e, 0 < ∫ t in (0:ℝ)..T, k t e) :
    ∃ x : ℝ → Fin d → ℝ,
      (∀ s t, 0 ≤ s → s ≤ t → AbsolutelyContinuousOnInterval x s t) ∧
      (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
      (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
      (∀ t, 0 ≤ t → x (t + T) = x t) :=
  endotactic_periodic_solution source target hweak.endotactic c w hc hw hcons k T hT hnn hper hpos

end Maths.Reaction
