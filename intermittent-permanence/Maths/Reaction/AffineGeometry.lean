import Maths.Reaction.AffineNetwork
import Maths.Reaction.Permanence

namespace Maths.Reaction.NetworkAffineData

open Set Filter
open scoped BigOperators Topology

variable {d m : ℕ} {source target : Fin m → Fin d → ℕ}
  {lo hi : Fin m → ℝ} {c : Fin d → ℝ}
  (A : NetworkAffineData source target lo hi c)

theorem value_continuous (h : ℝ) : Continuous (A.value h) := by
  obtain ⟨L, hL⟩ := affineMin_lipschitz A.n_pos
    (fun j => dotLinear (A.slope j)) (fun j => A.offset j h)
  exact hL.continuous

theorem plateau_closed (h : ℝ) : IsClosed (A.plateau h) :=
  isClosed_eq (A.value_continuous h) continuous_const

theorem plateau_convex {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀) :
    Convex ℝ (A.plateau h) := by
  apply OAI.Problem326.IsFinitePolyhedron.convex
  apply OAI.Problem326.finiteAffine_plateau_isFinitePolyhedron A.slope
    (fun j => A.offset j h) (A.value h) (A.value h c)
  · intro x j
    simpa only [value, dotLinear_apply] using affineMin_le A.n_pos
      (fun j => dotLinear (A.slope j)) (fun j => A.offset j h) x j
  · intro x
    obtain ⟨j, hj⟩ := affineMin_attained A.n_pos
      (fun j => dotLinear (A.slope j)) (fun j => A.offset j h) x
    exact ⟨j, by simpa only [value, dotLinear_apply] using hj.symm⟩
  · exact A.below_ceiling hh hle

theorem reference_interior_box {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀) :
    c ∈ interior (A.box h) := by
  apply (OAI.Problem326.mem_interior_reciprocal_box_iff hh
    (hle.trans_lt A.h₀_lt_one) A.reference_pos).mpr
  exact fun i => (A.reference_small h hh hle i).trans_le A.H_le_one

theorem plateau_disjoint_frontier {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀) :
    Disjoint (A.plateau h) (frontier (A.box h)) := by
  apply Set.disjoint_left.mpr
  intro x hx hb
  have hxbox : x ∈ A.box h := isClosed_Icc.frontier_subset hb
  obtain ⟨i, hi⟩ := OAI.Problem326.reciprocal_box_frontier_coordinate
    hh (hle.trans_lt A.h₀_lt_one) hb
  have ht := A.plateau_log_bound hh hle hxbox hx i
  linarith

/-- The global plateau cannot have an overlooked component outside the
box: convexity, a reference point inside, and boundary exclusion force
the entire plateau into the interior. -/
theorem plateau_subset_interior {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀) :
    A.plateau h ⊆ interior (A.box h) :=
  OAI.Problem326.Geometry.subset_interior_of_disjoint_frontier
    (A.plateau_convex hh hle).isPreconnected
    ⟨c, rfl, A.reference_interior_box hh hle⟩
    (A.plateau_disjoint_frontier hh hle)

theorem plateau_compact {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀) :
    IsCompact (A.plateau h) :=
  (OAI.Problem326.isCompact_reciprocal_box h).of_isClosed_subset
    (A.plateau_closed h) ((A.plateau_subset_interior hh hle).trans interior_subset)

/-- The half-sized exponent bound gives the square-root box containment
used to connect scales. No nesting of the plateaus is assumed. -/
theorem plateau_subset_sqrt_box {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀) :
    A.plateau h ⊆ interior (A.box (Real.sqrt h)) := by
  intro x hx
  have hb : x ∈ A.box h := interior_subset (A.plateau_subset_interior hh hle hx)
  have hlog := A.plateau_log_bound hh hle hb hx
  obtain ⟨_, _, hrec⟩ := OAI.Problem326.reciprocal_box_log_coordinates
    hh (hle.trans_lt A.h₀_lt_one) hb
  apply OAI.Problem326.mem_interior_coordinate_box_iff.mpr
  intro i
  have hl := Real.rpow_lt_rpow_of_exponent_gt hh (hle.trans_lt A.h₀_lt_one)
    (abs_lt.mp (hlog i)).2
  have hu := Real.rpow_lt_rpow_of_exponent_gt hh (hle.trans_lt A.h₀_lt_one)
    (abs_lt.mp (hlog i)).1
  refine ⟨?_, ?_⟩
  · simpa only [← Real.sqrt_eq_rpow, hrec i] using hl
  · simpa only [Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow, hrec i] using hu

theorem small_log_mem_plateau {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀)
    (x : Fin d → ℝ) (hx : ∀ i, 0 < x i)
    (hsmall : ∀ i, |Real.log (x i)/Real.log h| < A.H) : x ∈ A.plateau h := by
  obtain ⟨j, hj⟩ := affineMin_attained A.n_pos
    (fun j => dotLinear (A.slope j)) (fun j => A.offset j h) x
  have hz := A.active_zero_of_small_log hh hle x hx hsmall j hj
  have hcx := affineMin_le A.n_pos (fun j => dotLinear (A.slope j))
    (fun j => A.offset j h) c j
  have hj' : A.offset j h = A.value h x := by simpa [hz, value] using hj
  have hcx' : A.value h c ≤ A.value h x := by simpa [hz, hj', value] using hcx
  exact le_antisymm (A.below_ceiling hh hle x) hcx'

/-- An active slope which annihilates every reaction vector is constant
on the stoichiometric class, so it cannot be active below the plateau. -/
theorem active_changes_reaction {h : ℝ} {x : Fin d → ℝ}
    (hx : x ∈ positiveStoichiometricClass source target c)
    (hlt : A.value h x < A.value h c) (j : Fin A.n)
    (hj : dotLinear (A.slope j) x+A.offset j h = A.value h x) :
    ∃ e, dotLinear (A.slope j) (reactionVector source target e) ≠ 0 := by
  by_contra hn
  push Not at hn
  have hspan : stoichiometricSpace source target ≤ (dotLinear (A.slope j)).ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨e, rfl⟩
    exact hn e
  have hz : dotLinear (A.slope j) (x-c) = 0 := hspan hx.2
  rw [map_sub, sub_eq_zero] at hz
  have hmin := affineMin_le A.n_pos (fun j => dotLinear (A.slope j))
    (fun j => A.offset j h) c j
  change A.value h c ≤ dotLinear (A.slope j) c+A.offset j h at hmin
  rw [hz] at hj
  linarith

/-- The active drift has the required sign at every point of the full
box, uniformly over the rate box, and is strict for every slope that
does not annihilate the reaction space. -/
theorem active_drift {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀)
    (hweak : WeaklyReversible source target) (hlo : ∀ e, 0 < lo e)
    (x : Fin d → ℝ) (hx : x ∈ A.box h) (k : Fin m → ℝ)
    (hk : InRateBox lo hi k) (j : Fin A.n)
    (hj : dotLinear (A.slope j) x+A.offset j h = A.value h x) :
    0 ≤ dotLinear (A.slope j) (massAction source target k x) ∧
      ((∃ e, dotLinear (A.slope j) (reactionVector source target e) ≠ 0) →
        0 < dotLinear (A.slope j) (massAction source target k x)) := by
  obtain ⟨hpos, hp, hrec⟩ := OAI.Problem326.reciprocal_box_log_coordinates
    hh (hle.trans_lt A.h₀_lt_one) hx
  have hpow : (fun i => h^(Real.log (x i)/Real.log h)) = x := funext hrec
  have ha := (A.active_iff h x j).mp hj
  rw [← hpow] at ha
  have horder := (A.activity h hh hle _ hp j ha).2.2
  apply massAction_drift_of_source_order source target hweak (A.slope j) x k (h^A.H)
    hpos (fun e => (hlo e).trans_le (hk e).1) (Real.rpow_nonneg hh.le _) ?_
    (uniform_rate_gap lo hi k (Real.rpow_nonneg hh.le _) hk (A.rate_gap h hh hle))
  simpa only [hrec] using horder

/-- Compact active sets are taken before excluding annihilating slopes.
This gives a uniform gap even arbitrarily close to the plateau. -/
theorem exists_uniform_active_gap {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀)
    (hweak : WeaklyReversible source target) (hlo : ∀ e, 0 < lo e)
    (hbox : ∀ e, lo e ≤ hi e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A.box h, ∀ k, InRateBox lo hi k → ∀ j,
      dotLinear (A.slope j) x+A.offset j h=A.value h x →
      (∃ e, dotLinear (A.slope j) (reactionVector source target e) ≠ 0) →
      δ ≤ dotLinear (A.slope j) (massAction source target k x) := by
  classical
  let K (j : Fin A.n) : Set (Fin d → ℝ) :=
    if ∃ e, dotLinear (A.slope j) (reactionVector source target e) ≠ 0 then
      A.box h ∩ {x | dotLinear (A.slope j) x+A.offset j h=A.value h x}
    else ∅
  have hK (j : Fin A.n) : IsCompact (K j) := by
    dsimp [K]
    split_ifs
    · exact (OAI.Problem326.isCompact_reciprocal_box h).inter_right
        (isClosed_eq ((dotLinear (A.slope j)).continuous.add_const _) (A.value_continuous h))
    · exact isCompact_empty
  obtain ⟨δ, hδ, hgap⟩ := uniform_massAction_gap_of_vertices source target lo hi hbox
    (fun j => dotLinear (A.slope j)) K hK (by
      intro j x hx s
      by_cases hj : ∃ e, dotLinear (A.slope j) (reactionVector source target e) ≠ 0
      · simp only [K, if_pos hj, mem_inter_iff, mem_setOf_eq] at hx
        exact (A.active_drift hh hle hweak hlo x hx.1 (rateVertex lo hi s)
          (rateVertex_mem lo hi hbox s) j hx.2).2 hj
      · rw [show K j = ∅ from if_neg hj] at hx
        exact (Set.notMem_empty x hx).elim)
  refine ⟨δ, hδ, ?_⟩
  intro x hx k hk j hj hchange
  apply hgap j x ?_ k hk
  rw [show K j = A.box h ∩ {x | dotLinear (A.slope j) x+A.offset j h=A.value h x}
    from if_pos hchange]
  exact ⟨hx, hj⟩

end Maths.Reaction.NetworkAffineData
