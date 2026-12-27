import Maths.Reaction.AffineGeometry
import Maths.Reaction.MassActionGlobal

namespace Maths.Reaction.NetworkAffineData

open Set Filter MeasureTheory
open scoped BigOperators Topology

variable {d m : ℕ} {source target : Fin m → Fin d → ℕ}
  {lo hi : Fin m → ℝ} {c : Fin d → ℝ}
  (A : NetworkAffineData source target lo hi c)

/-- The positive gap is chosen from compact active sets, not postulated. -/
noncomputable def gap {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀)
    (hweak : WeaklyReversible source target) (hlo : ∀ e, 0 < lo e)
    (hbox : ∀ e, lo e ≤ hi e) : ℝ :=
  Classical.choose (A.exists_uniform_active_gap hh hle hweak hlo hbox)

theorem gap_spec {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀)
    (hweak : WeaklyReversible source target) (hlo : ∀ e, 0 < lo e)
    (hbox : ∀ e, lo e ≤ hi e) :
    0 < A.gap hh hle hweak hlo hbox ∧
      ∀ x ∈ A.box h, ∀ k, InRateBox lo hi k → ∀ j,
        dotLinear (A.slope j) x+A.offset j h=A.value h x →
        (∃ e, dotLinear (A.slope j) (reactionVector source target e) ≠ 0) →
        A.gap hh hle hweak hlo hbox ≤ dotLinear (A.slope j) (massAction source target k x) :=
  Classical.choose_spec (A.exists_uniform_active_gap hh hle hweak hlo hbox)

/-- Turn the constructed affine geometry into the analytic certificate API. -/
noncomputable def toScale {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀)
    (hweak : WeaklyReversible source target) (hlo : ∀ e, 0 < lo e)
    (hbox : ∀ e, lo e ≤ hi e) : BarrierScale (Fin d → ℝ) := by
  let hb := (OAI.Problem326.isCompact_reciprocal_box h).exists_bound_of_continuousOn
    (A.value_continuous h).continuousOn
  let M := Classical.choose hb
  have hM := Classical.choose_spec hb
  exact {
    n := A.n
    n_pos := A.n_pos
    linear := fun j => dotLinear (A.slope j)
    offset := fun j => A.offset j h
    box := A.box h
    box_closed := isClosed_Icc
    ceiling := A.value h c
    lower := -M
    gap := A.gap hh hle hweak hlo hbox
    gap_pos := (A.gap_spec hh hle hweak hlo hbox).1
    below_ceiling := A.below_ceiling hh hle
    above_lower := fun x hx => by
      have hb := hM x hx
      rw [Real.norm_eq_abs] at hb
      exact (abs_le.mp hb).1
    plateau_inside := fun x hx => A.plateau_subset_interior hh hle hx
    boundary_excluded := fun x hx he => Set.disjoint_left.mp
      (A.plateau_disjoint_frontier hh hle) he hx }

theorem toScale_inward {h : ℝ} (hh : 0 < h) (hle : h ≤ A.h₀)
    (hweak : WeaklyReversible source target) (hlo : ∀ e, 0 < lo e)
    (hbox : ∀ e, lo e ≤ hi e) (k : Fin m → ℝ) (hk : InRateBox lo hi k)
    (x : Fin d → ℝ) (hx : x ∈ positiveStoichiometricClass source target c)
    (hb : x ∈ (A.toScale hh hle hweak hlo hbox).box) (j : Fin A.n)
    (hj : (A.toScale hh hle hweak hlo hbox).linear j x+
      (A.toScale hh hle hweak hlo hbox).offset j=(A.toScale hh hle hweak hlo hbox).value x) :
    0 ≤ (A.toScale hh hle hweak hlo hbox).linear j (massAction source target k x) ∧
      ((A.toScale hh hle hweak hlo hbox).value x <
        (A.toScale hh hle hweak hlo hbox).ceiling →
        (A.toScale hh hle hweak hlo hbox).gap ≤
          (A.toScale hh hle hweak hlo hbox).linear j (massAction source target k x)) := by
  refine ⟨(A.active_drift hh hle hweak hlo x hb k hk j hj).1, ?_⟩
  intro hlt
  exact (A.gap_spec hh hle hweak hlo hbox).2 x hb k hk j hj
    (A.active_changes_reaction hx hlt j hj)

/-- A geometric sequence suffices: its successive terms satisfy
`h_n² ≤ h_(n+1)`, exactly the cross-box inequality needed for descent. -/
noncomputable def parameter (n : ℕ) : ℝ := A.h₀^(n+1)

theorem parameter_pos (n : ℕ) : 0 < A.parameter n := pow_pos A.h₀_pos _

theorem parameter_le (n : ℕ) : A.parameter n ≤ A.h₀ := by
  induction n with
  | zero => simp [parameter]
  | succ n ih =>
    calc
      A.parameter (n+1) = A.parameter n * A.h₀ := by simp [parameter, pow_succ]
      _ ≤ A.parameter n := mul_le_of_le_one_right (A.parameter_pos n).le A.h₀_lt_one.le
      _ ≤ A.h₀ := ih

theorem parameter_le_sqrt (n : ℕ) : A.parameter n ≤ Real.sqrt (A.parameter (n+1)) := by
  have hsq : (A.parameter n)^2 ≤ A.parameter (n+1) := by
    calc
      (A.parameter n)^2 = A.parameter n * A.parameter n := sq _
      _ ≤ A.parameter n * A.h₀ := mul_le_mul_of_nonneg_left (A.parameter_le n)
        (A.parameter_pos n).le
      _ = A.parameter (n+1) := by simp [parameter, pow_succ]
  nlinarith [Real.sq_sqrt (A.parameter_pos (n+1)).le,
    Real.sqrt_nonneg (A.parameter (n+1)), A.parameter_pos n]

theorem parameter_tendsto : Tendsto A.parameter atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Filter.Eventually.of_forall (fun n => A.parameter_pos n)⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one A.h₀_pos.le A.h₀_lt_one).mul_const A.h₀
  change Tendsto (fun n : ℕ => A.h₀^(n+1)) atTop (𝓝 0)
  simpa [pow_succ] using ht

theorem scale_cross (n : ℕ) :
    A.plateau (A.parameter (n+1)) ⊆ A.box (A.parameter n) := by
  intro x hx
  have hb : x ∈ A.box (Real.sqrt (A.parameter (n+1))) := interior_subset
    (A.plateau_subset_sqrt_box (A.parameter_pos _) (A.parameter_le _) hx)
  refine ⟨fun i => (A.parameter_le_sqrt n).trans (hb.1 i), fun i => (hb.2 i).trans ?_⟩
  exact (inv_le_inv₀ (Real.sqrt_pos.mpr (A.parameter_pos _)) (A.parameter_pos _)).mpr
    (A.parameter_le_sqrt n)

theorem exists_small_log (x : Fin d → ℝ) :
    ∃ n, ∀ i, |Real.log (x i)/Real.log (A.parameter n)| < A.H := by
  have ht (i : Fin d) : ∀ᶠ n : ℕ in atTop,
      |Real.log (x i)/Real.log (A.parameter n)| < A.H := by
    have hl : Tendsto (fun n => |Real.log (x i)/Real.log (A.parameter n)|) atTop (𝓝 0) := by
      simpa using ((OAI.Problem326.tendsto_log_coordinate_div_log (x i)).comp A.parameter_tendsto).abs
    exact hl.eventually_lt_const A.H_pos
  exact (Filter.eventually_all.mpr ht).exists

theorem scale_interior_cover (hweak : WeaklyReversible source target)
    (hlo : ∀ e, 0 < lo e) (hbox : ∀ e, lo e ≤ hi e)
    (x : Fin d → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ n, x ∈ interior (A.toScale (A.parameter_pos n) (A.parameter_le n) hweak hlo hbox).plateau := by
  obtain ⟨n, hn⟩ := A.exists_small_log x
  refine ⟨n, BarrierScale.interior_plateau_of_active_zero _
    (A.small_log_mem_plateau (A.parameter_pos n) (A.parameter_le n) x hx hn) ?_⟩
  intro j hj
  have hz := A.active_zero_of_small_log (A.parameter_pos n) (A.parameter_le n) x hx hn j hj
  change dotLinear (A.slope j) = 0
  rw [hz, dotLinear_zero]

/-- The complete spatial certificate is constructed from a weakly reversible
network and a positive rate box. The plateaus themselves need not be nested. -/
noncomputable def certificate (hweak : WeaklyReversible source target)
    (hlo : ∀ e, 0 < lo e) (hbox : ∀ e, lo e ≤ hi e) :
    CommonCertificate (Fin d → ℝ) (positiveStoichiometricClass source target c) where
  scale n := A.toScale (A.parameter_pos n) (A.parameter_le n) hweak hlo hbox
  compact n := A.plateau_compact (A.parameter_pos n) (A.parameter_le n)
  convex n := A.plateau_convex (A.parameter_pos n) (A.parameter_le n)
  nonempty _ := ⟨c, rfl⟩
  cross := A.scale_cross
  cover x hx := by
    obtain ⟨n, hn⟩ := A.scale_interior_cover hweak hlo hbox x hx.1
    exact ⟨n, interior_subset hn⟩

end Maths.Reaction.NetworkAffineData
