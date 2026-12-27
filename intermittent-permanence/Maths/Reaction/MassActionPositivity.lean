import Maths.Reaction.LinearCaratheodory
import Maths.Reaction.RateBoxCertificate
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.Normed.Group.Bounded

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- The source monomial with one copy of species `i` removed. Its use in
the loss coefficient is multiplied by the source multiplicity, so the
arbitrary value when that multiplicity is zero causes no problem. -/
noncomputable def monomialTail {d : ℕ} (y : Fin d → ℕ) (i : Fin d)
    (x : Fin d → ℝ) : ℝ :=
  x i ^ (y i - 1) * ∏ j ∈ Finset.univ.erase i, x j ^ y j

theorem consumed_monomial {d : ℕ} (y : Fin d → ℕ) (i : Fin d) (x : Fin d → ℝ) :
    (∏ j, x j ^ y j) * (y i : ℝ) = x i * ((y i : ℝ) * monomialTail y i x) := by
  classical
  by_cases hi : y i = 0
  · simp [hi]
  have hn : y i - 1 + 1 = y i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)
  have hp : x i ^ y i = x i * x i ^ (y i - 1) := by
    conv_lhs => rw [← hn, pow_succ]
    ring
  rw [← Finset.mul_prod_erase Finset.univ (fun j => x j ^ y j) (Finset.mem_univ i), hp]
  unfold monomialTail
  ring

noncomputable def lossCoefficient {d m : ℕ} (source : Fin m → Fin d → ℕ)
    (k : Fin m → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ e, k e * (source e i : ℝ) * monomialTail (source e) i x

theorem monomialTail_nonneg {d : ℕ} (y : Fin d → ℕ) (i : Fin d) {x : Fin d → ℝ}
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ monomialTail y i x := by
  unfold monomialTail
  exact mul_nonneg (pow_nonneg (hx i) _)
    (Finset.prod_nonneg (fun j _ => pow_nonneg (hx j) _))

theorem continuous_lossCoefficient {d m : ℕ} (source : Fin m → Fin d → ℕ)
    (k : Fin m → ℝ) : Continuous (lossCoefficient source k) := by
  unfold lossCoefficient monomialTail
  fun_prop

/-- The production/loss split is an exact polynomial identity, including
zero source complexes and reactions which do not consume the species. -/
theorem massAction_production_loss {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (k : Fin m → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    massAction source target k x i =
      (∑ e, k e * (∏ j, x j ^ source e j) * (target e i : ℝ)) -
        x i * lossCoefficient source k x i := by
  unfold massAction lossCoefficient
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h := consumed_monomial (source e) i x
  have hscaled := congrArg (fun z : ℝ => k e * z) h
  linear_combination -hscaled

/-- Nonnegative rates bounded above give a linear lower bound on the loss
of each species, on the nonnegative orthant. No positive rate floor is needed. -/
theorem massAction_loss_lower_bound {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (hi k : Fin m → ℝ) (x : Fin d → ℝ)
    (hk : ∀ e, 0 ≤ k e ∧ k e ≤ hi e) (hx : ∀ j, 0 ≤ x j) (i : Fin d) :
    -(lossCoefficient source hi x i) * x i ≤ massAction source target k x i := by
  have hp : 0 ≤ ∑ e, k e * (∏ j, x j ^ source e j) * (target e i : ℝ) :=
    Finset.sum_nonneg (fun e _ => mul_nonneg
      (mul_nonneg (hk e).1 (Finset.prod_nonneg (fun j _ => pow_nonneg (hx j) _)))
      (Nat.cast_nonneg _))
  have hl : lossCoefficient source k x i ≤ lossCoefficient source hi x i := by
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hk e).2 (Nat.cast_nonneg _))
      (monomialTail_nonneg _ _ hx)
  rw [massAction_production_loss]
  have hmul := mul_le_mul_of_nonneg_left hl (hx i)
  nlinarith

/-- A finite-horizon first-contact argument for absolutely continuous
curves. A loss bound only on the nonnegative orthant suffices to prevent
any initially positive coordinate from reaching zero. -/
theorem positive_on_of_loss_bound {d : ℕ} {x v : ℝ → Fin d → ℝ} {T C : ℝ}
    (hT : 0 ≤ T) (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hode : ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt x (v s) s)
    (hin : ∀ᵐ s, s ∈ Icc 0 T → (∀ j, 0 ≤ x s j) → ∀ i, -C * x s i ≤ v s i)
    (hinit : ∀ i, 0 < x 0 i) : ∀ t ∈ Icc 0 T, ∀ i, 0 < x t i := by
  classical
  have hcont : ContinuousOn x (Icc 0 T) := by simpa [uIcc_of_le hT] using hx.continuousOn
  let B : Set (Fin d → ℝ) := ⋃ i, {z | z i ≤ 0}
  have hB : IsClosed B := isClosed_iUnion_of_finite
    (fun i => isClosed_le (continuous_apply i) continuous_const)
  let A : Set ℝ := Icc 0 T ∩ x ⁻¹' B
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc hB) inter_subset_left
  intro t ht i
  by_contra hi
  have hne : A.Nonempty := ⟨t, ht, mem_iUnion.mpr ⟨i, le_of_not_gt hi⟩⟩
  obtain ⟨r, hr⟩ := hA.exists_isLeast hne
  have hr0 : 0 ≤ r := hr.1.1.1
  have hrT : r ≤ T := hr.1.1.2
  obtain ⟨j, hj⟩ := mem_iUnion.mp hr.1.2
  have hbefore : ∀ s, 0 ≤ s → s < r → ∀ l, 0 < x s l := by
    intro s hs hsr l
    by_contra hl
    have hbad : s ∈ A := ⟨⟨hs, hsr.le.trans hrT⟩,
      mem_iUnion.mpr ⟨l, le_of_not_gt hl⟩⟩
    exact (not_le_of_gt hsr) (hr.2 hbad)
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hac : AbsolutelyContinuousOnInterval (fun s => x s j) 0 r :=
    L.lipschitzWith.comp_absolutelyContinuousOnInterval (hx.mono (by
      rw [uIcc_of_le hr0, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl hrT))
  have hcmp := exponential_lower_comparison (x := fun s => x s j) (v := fun s => v s j)
    (q := 0) (C := C) hr0 hac
    (by
      filter_upwards [hode] with s hs hmem
      exact L.hasFDerivAt.comp_hasDerivAt s (hs ⟨hmem.1, hmem.2.trans hrT⟩))
    (by
      filter_upwards [hin, volume.ae_ne r] with s hs hsr hmem
      have hpos := hbefore s hmem.1 (lt_of_le_of_ne hmem.2 hsr)
      have h := hs ⟨hmem.1, hmem.2.trans hrT⟩ (fun l => (hpos l).le) j
      simpa using h)
  have hpos : 0 < x r j := lt_of_lt_of_le
    (mul_pos (hinit j) (Real.exp_pos (-C*r))) (by simpa using hcmp)
  exact (not_le_of_gt hpos) hj

/-- Every specified finite-time mass-action solution with initially
positive concentrations and a.e. nonnegative bounded rates stays positive.
Global existence, weak reversibility and a positive rate floor are not assumptions. -/
theorem massAction_positive_on {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (hi : Fin m → ℝ) {k : ℝ → Fin m → ℝ} {x : ℝ → Fin d → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hode : ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt x (massAction source target (k s) (x s)) s)
    (hk : ∀ᵐ s, s ∈ Icc 0 T → ∀ e, 0 ≤ k s e ∧ k s e ≤ hi e)
    (hinit : ∀ i, 0 < x 0 i) : ∀ t ∈ Icc 0 T, ∀ i, 0 < x t i := by
  have hcont : ContinuousOn x (Icc 0 T) := by simpa [uIcc_of_le hT] using hx.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_lossCoefficient source hi).comp_continuousOn hcont)
  apply positive_on_of_loss_bound (C := C) hT hx hode ?_ hinit
  filter_upwards [hk] with s hs hmem hpos i
  have hlow := massAction_loss_lower_bound source target hi (k s) (x s) (hs hmem) hpos i
  have hCi : lossCoefficient source hi (x s) i ≤ C :=
    (le_abs_self _).trans ((norm_le_pi_norm _ i).trans (hC s hmem))
  have hmul := mul_le_mul_of_nonneg_right hCi (hpos i)
  linarith

end Maths.Reaction
