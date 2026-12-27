import Maths.Reaction.RateBoxCertificate
import OAI.Analysis.MassAction.CutFlux
import OAI.Analysis.MassAction.PolyhedronGeometry

namespace Maths.Reaction

open Set Filter
open scoped BigOperators Topology

/-- Every reaction has a directed return path. Parallel reactions and
self-loops are allowed in this finite indexed presentation. -/
def WeaklyReversible {d m : ℕ} (source target : Fin m → Fin d → ℕ) : Prop :=
  ∀ e, Relation.TransGen (fun u v => ∃ f, source f = u ∧ target f = v)
    (target e) (source e)

noncomputable def dotLinear {d : ℕ} (r : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i, r i • ContinuousLinearMap.proj i

@[simp] theorem dotLinear_apply {d : ℕ} (r x : Fin d → ℝ) :
    dotLinear r x = OAI.Problem326.dot r x := by
  simp [dotLinear, OAI.Problem326.dot]

@[simp] theorem dotLinear_zero {d : ℕ} : dotLinear (0 : Fin d → ℝ) = 0 := by
  ext x
  simp [OAI.Problem326.dot]

/-- A nonzero linear functional which is nonnegative on a neighborhood
must be strictly positive at its center. This upgrades a robust weak drift
inequality without assuming a strict-flux decomposition. -/
theorem linear_pos_of_eventually_nonneg
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] ℝ) (hne : L ≠ 0) (x : X)
    (h : ∀ᶠ y in 𝓝 x, 0 ≤ L y) : 0 < L x := by
  have hx : 0 ≤ L x := h.self_of_nhds
  by_contra hn
  have hz : L x = 0 := le_antisymm (le_of_not_gt hn) hx
  have hm : IsLocalMin L x := h.mono (fun y hy => by simpa [hz] using hy)
  exact hne (hm.hasFDerivAt_eq_zero L.hasFDerivAt)

/-- Strict positive weighted drift follows whenever at least one edge
changes level. The strict rate margin provides an open neighborhood of
admissible rates; the upstream cut theorem supplies nonnegativity there. -/
theorem strict_flux_of_source_order {V : Type*} {m : ℕ}
    (source target : Fin m → V) (a w : V → ℝ) (k : Fin m → ℝ) (q : ℝ)
    (hreturn : ∀ e, Relation.TransGen
      (fun u v => ∃ f, source f = u ∧ target f = v) (target e) (source e))
    (hw : ∀ v, 0 < w v) (hk : ∀ e, 0 < k e) (hq : 0 ≤ q)
    (horder : ∀ e f, a (source e) < a (source f) → w (source f) ≤ q*w (source e))
    (hmargin : ∀ e, q*(∑ f, k f) < k e)
    (hchange : ∃ e, a (target e)-a (source e) ≠ 0) :
    0 < ∑ e, k e*w (source e)*(a (target e)-a (source e)) := by
  classical
  let coeff (e : Fin m) := w (source e)*(a (target e)-a (source e))
  let L : (Fin m → ℝ) →L[ℝ] ℝ := ∑ e, coeff e • ContinuousLinearMap.proj e
  have hL (z : Fin m → ℝ) : L z = ∑ e, z e*w (source e)*(a (target e)-a (source e)) := by
    simp only [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [coeff]
    ring
  have hne : L ≠ 0 := by
    obtain ⟨e, he⟩ := hchange
    intro hz
    have hzero := congrArg (fun A : (Fin m → ℝ) →L[ℝ] ℝ => A (Pi.single e 1)) hz
    have hc : coeff e = 0 := by
      simpa [L, Pi.single_apply] using hzero
    exact (mul_ne_zero (ne_of_gt (hw (source e))) he) hc
  have hpos : ∀ᶠ z : Fin m → ℝ in 𝓝 k, ∀ e, 0 < z e := by
    apply Filter.eventually_all.mpr
    intro e
    exact (continuous_apply e).continuousAt.eventually (Ioi_mem_nhds (hk e))
  have hgap : ∀ᶠ z : Fin m → ℝ in 𝓝 k, ∀ e, q*(∑ f, z f) < z e := by
    apply Filter.eventually_all.mpr
    intro e
    have hc : Continuous (fun z : Fin m → ℝ => z e-q*(∑ f, z f)) := by fun_prop
    have ht := hc.continuousAt.eventually
      (Ioi_mem_nhds (sub_pos.mpr (hmargin e)))
    filter_upwards [ht] with z hz
    exact sub_pos.mp hz
  rw [← hL]
  apply linear_pos_of_eventually_nonneg L hne k
  filter_upwards [hpos, hgap] with z hz hg
  rw [hL]
  exact OAI.Problem326.CutFlux.total_flux_nonneg_of_source_order
    source target a w z q hreturn hw hz hq horder hg

/-- The scalar pairing with the actual polynomial field, in level form. -/
theorem massAction_dot_levels {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (r x : Fin d → ℝ) (k : Fin m → ℝ) :
    dotLinear r (massAction source target k x) =
      ∑ e, k e*(∏ i, x i^source e i)*
        (OAI.Problem326.dot r (fun i => (target e i : ℝ))-
         OAI.Problem326.dot r (fun i => (source e i : ℝ))) := by
  rw [linear_massAction_rates]
  apply Finset.sum_congr rfl
  intro e _
  simp only [dotLinear_apply, OAI.Problem326.dot, reactionVector, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- Both weak and strict drift estimates, uniform over any rates satisfying
the common monomial-domination margin. -/
theorem massAction_drift_of_source_order {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (hweak : WeaklyReversible source target)
    (r x : Fin d → ℝ) (k : Fin m → ℝ) (q : ℝ)
    (hx : ∀ i, 0 < x i) (hk : ∀ e, 0 < k e) (hq : 0 ≤ q)
    (horder : ∀ e f,
      OAI.Problem326.dot r (fun i => (source e i : ℝ)) <
      OAI.Problem326.dot r (fun i => (source f i : ℝ)) →
      (∏ i, x i^source f i) ≤ q*(∏ i, x i^source e i))
    (hmargin : ∀ e, q*(∑ f, k f) < k e) :
    0 ≤ dotLinear r (massAction source target k x) ∧
      ((∃ e, dotLinear r (reactionVector source target e) ≠ 0) →
        0 < dotLinear r (massAction source target k x)) := by
  let a (y : Fin d → ℕ) := OAI.Problem326.dot r (fun i => (y i : ℝ))
  let w (y : Fin d → ℕ) := ∏ i, x i^y i
  have hw (y : Fin d → ℕ) : 0 < w y := Finset.prod_pos (fun i _ => pow_pos (hx i) _)
  rw [massAction_dot_levels]
  refine ⟨OAI.Problem326.CutFlux.total_flux_nonneg_of_source_order
    source target a w k q hweak hw hk hq horder hmargin, ?_⟩
  intro he
  apply strict_flux_of_source_order source target a w k q hweak hw hk hq horder hmargin
  obtain ⟨e, he⟩ := he
  refine ⟨e, ?_⟩
  simpa [a, dotLinear_apply, OAI.Problem326.dot, reactionVector, mul_sub,
    Finset.sum_sub_distrib] using he

end Maths.Reaction
