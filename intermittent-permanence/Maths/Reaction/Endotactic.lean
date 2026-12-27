import Maths.Reaction.StrictFlux
import OAI.Analysis.MassAction.SmallParameter

/-! Strict drift for ordinary endotactic networks. The margin depends on
projected reaction lengths. One rising edge with minimal source level
dominates all falling edges together. -/

namespace Maths.Reaction

open Set Filter
open scoped BigOperators Topology

variable {d m : ℕ}

noncomputable def complexLevel (r : Fin d → ℝ) (y : Fin d → ℕ) :=
  OAI.Problem326.dot r (fun i => (y i : ℝ))

/-- In every direction, each descending reaction has a strictly lower
source from which some reaction ascends. -/
def Endotactic (source target : Fin m → Fin d → ℕ) : Prop :=
  ∀ r : Fin d → ℝ, ∀ e, complexLevel r (target e) < complexLevel r (source e) →
    ∃ f, complexLevel r (source f) < complexLevel r (target f) ∧
      complexLevel r (source f) < complexLevel r (source e)

theorem WeaklyReversible.endotactic {source target : Fin m → Fin d → ℕ}
    (hw : WeaklyReversible source target) : Endotactic source target := by
  intro r e he
  have aux {u v} (p : Relation.TransGen (fun u v => ∃ f, source f = u ∧ target f = v) u v)
      (hu : complexLevel r u < complexLevel r (source e))
      (hv : complexLevel r (source e) ≤ complexLevel r v) :
      ∃ f, complexLevel r (source f) < complexLevel r (target f) ∧
        complexLevel r (source f) < complexLevel r (source e) := by
    induction p with
    | single edge =>
      obtain ⟨f, rfl, rfl⟩ := edge
      exact ⟨f, hu.trans_le hv, hu⟩
    | @tail w v _ edge ih =>
      rcases lt_or_ge (complexLevel r w) (complexLevel r (source e)) with h | h
      · obtain ⟨f, rfl, rfl⟩ := edge
        exact ⟨f, h.trans_le hv, h⟩
      · exact ih h
  exact aux (hw e) he le_rfl

/-- Weighted margin at a slope. Only positive projections need a margin. -/
def ProjectedGap (lo hi w : Fin m → ℝ) (q : ℝ) : Prop :=
  ∀ e, 0 < w e → q * (∑ f, hi f * |w f|) < lo e * w e

theorem eventually_projectedGap (lo hi w : Fin m → ℝ) (hlo : ∀ e, 0 < lo e)
    {H : ℝ} (hH : 0 < H) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ProjectedGap lo hi w (h ^ H) := by
  apply Filter.eventually_all.mpr
  intro e
  by_cases he : 0 < w e
  · have ht : Tendsto (fun h : ℝ => h^H * (∑ f, hi f * |w f|)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (OAI.Problem326.tendsto_positive_rpow_nhdsGT_zero hH).mul_const
        (∑ f, hi f * |w f|)
    exact (ht.eventually_lt_const (mul_pos (hlo e) he)).mono (fun _ h _ => h)
  · exact Eventually.of_forall fun _ h => (he h).elim

theorem endotactic_flux (a w z lo hi k : Fin m → ℝ) (q : ℝ)
    (hedge : ∀ e, w e < 0 → ∃ f, 0 < w f ∧ a f < a e)
    (hz : ∀ e, 0 < z e) (hlo : ∀ e, 0 < lo e) (hk : InRateBox lo hi k)
    (hq : 0 ≤ q) (horder : ∀ e f, a e < a f → z f ≤ q * z e)
    (hgap : ProjectedGap lo hi w q) (hchange : ∃ e, w e ≠ 0) :
    0 < ∑ e, k e * z e * w e := by
  classical
  have hnon : (Finset.univ.filter (fun e => 0 < w e)).Nonempty := by
    obtain ⟨e, he⟩ := hchange
    rcases lt_or_gt_of_ne he with h | h
    · obtain ⟨f, hf, _⟩ := hedge e h
      exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
    · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ a hnon
  have hjp := (Finset.mem_filter.mp hj).2
  have hterm (e : Fin m) :
      (if e = j then lo e * w e * z e else 0) ≤
        k e * z e * w e + hi e * |w e| * (q * z j) := by
    have hk0 := (hlo e).le.trans (hk e).1
    have hh := hk0.trans (hk e).2
    have hnn := mul_nonneg (mul_nonneg hh (abs_nonneg (w e))) (mul_nonneg hq (hz j).le)
    split
    · next he =>
      subst e
      rw [mul_right_comm (lo j)]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hk j).1 (hz j).le) hjp.le) hnn
    · rcases lt_or_ge (w e) 0 with he | he
      · obtain ⟨f, hf, hfe⟩ := hedge e he
        have hle := horder j e ((hmin f (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hf⟩)).trans_lt hfe)
        have h := mul_le_mul (mul_le_mul_of_nonneg_right (hk e).2 (abs_nonneg (w e)))
          hle (hz e).le (mul_nonneg hh (abs_nonneg _))
        rw [abs_of_neg he] at h ⊢
        linarith only [h]
      · exact add_nonneg (mul_nonneg (mul_nonneg hk0 (hz e).le) he) hnn
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hterm e)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)] at h
  have hs := mul_lt_mul_of_pos_right (hgap j hjp) (hz j)
  rw [mul_comm q, mul_assoc] at hs
  linarith only [hs, h]

noncomputable def projectedEdge (source target : Fin m → Fin d → ℕ) (r : Fin d → ℝ)
    (e : Fin m) : ℝ := complexLevel r (target e) - complexLevel r (source e)

theorem Endotactic.drift {source target : Fin m → Fin d → ℕ}
    (h : Endotactic source target) (r x : Fin d → ℝ) (lo hi k : Fin m → ℝ) (q : ℝ)
    (hx : ∀ i, 0 < x i) (hlo : ∀ e, 0 < lo e) (hk : InRateBox lo hi k) (hq : 0 ≤ q)
    (horder : ∀ e f, complexLevel r (source e) < complexLevel r (source f) →
      (∏ i, x i^source f i) ≤ q * (∏ i, x i^source e i))
    (hgap : ProjectedGap lo hi (projectedEdge source target r) q) :
    0 ≤ dotLinear r (massAction source target k x) ∧
      ((∃ e, dotLinear r (reactionVector source target e) ≠ 0) →
        0 < dotLinear r (massAction source target k x)) := by
  let w := projectedEdge source target r
  have heq (e : Fin m) : dotLinear r (reactionVector source target e) = w e := by
    simp only [w, projectedEdge, complexLevel, dotLinear_apply, OAI.Problem326.dot,
      reactionVector, mul_sub, Finset.sum_sub_distrib]
  rw [massAction_dot_levels]
  change 0 ≤ ∑ e, k e * (∏ i, x i ^ source e i) * w e ∧ _
  simp_rw [heq]
  by_cases hch : ∃ e, w e ≠ 0
  · have hs := endotactic_flux (fun e => complexLevel r (source e)) w
      (fun e => ∏ i, x i ^ source e i) lo hi k q (by
        intro e he
        obtain ⟨f, hf, hfe⟩ := h r e (sub_neg.mp he)
        exact ⟨f, sub_pos.mpr hf, hfe⟩)
      (fun _ => Finset.prod_pos fun i _ => pow_pos (hx i) _) hlo hk hq horder hgap hch
    exact ⟨hs.le, fun _ => hs⟩
  · refine ⟨?_, fun hh => (hch hh).elim⟩
    push Not at hch
    simp [hch]

end Maths.Reaction
