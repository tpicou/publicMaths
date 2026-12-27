import Maths.Reaction.IntermittentData
import Maths.Reaction.IntermittentFactor
import Maths.Reaction.MassActionPositivity

/-! A growth estimate for the total concentration of an arbitrary subset of species. -/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators

variable {d m : ℕ}

/-- If the source uses a member of S, one factor is bounded by the mass in S.
Otherwise we use the supplied bound on the incoming monomial. -/
private theorem tail_monomial (y : Fin d → ℕ) (x : Fin d → ℝ)
    (S : Finset (Fin d)) (B L : ℝ) (hB : 1 ≤ B) (hL : 0 ≤ L)
    (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, x i ≤ B)
    (hin : (∀ j ∈ S, y j = 0) → (∏ j, x j ^ y j) ≤ L) :
    (∏ j, x j ^ y j) ≤ (∏ j, B ^ y j) * ((∑ i ∈ S, x i) + L) := by
  have hW := Finset.sum_nonneg (s := S) (fun i _ => hx i)
  have hB0 := zero_le_one.trans hB
  by_cases hs : ∀ j ∈ S, y j = 0
  · exact (hin hs).trans ((le_add_of_nonneg_left hW).trans
      (le_mul_of_one_le_left (add_nonneg hW hL)
        (Finset.one_le_prod₀ (fun _ _ => one_le_pow₀ hB))))
  push Not at hs
  obtain ⟨i, hi, hy⟩ := hs
  have hiW : x i ≤ (∑ j ∈ S, x j) + L :=
    (Finset.single_le_sum (fun j _ => hx j) hi).trans (le_add_of_nonneg_right hL)
  have hp : x i ^ y i ≤ B ^ y i * ((∑ j ∈ S, x j) + L) := by
    have hn : y i - 1 + 1 = y i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hy)
    conv_lhs => rw [← hn, pow_succ]
    exact mul_le_mul ((pow_le_pow_left₀ (hx i) (hb i) _).trans
      (pow_le_pow_right₀ hB (Nat.sub_le _ _))) hiW (hx i) (pow_nonneg hB0 _)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => x j ^ y j) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => B ^ y j) (Finset.mem_univ i),
    mul_right_comm (B ^ y i)]
  exact mul_le_mul hp
    (Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hx j) _)
      (fun j _ => pow_le_pow_left₀ (hx j) (hb j) _))
    (Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _)
    (mul_nonneg (pow_nonneg hB0 _) (add_nonneg hW hL))

private theorem tail_drift (source target : Fin m → Fin d → ℕ)
    (M : Fin m → ℝ) (B : ℝ) (hM : ∀ e, 0 < M e) (hB : 1 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset (Fin d)) (L : ℝ), 0 ≤ L →
      ∀ (k : Fin m → ℝ) (x : Fin d → ℝ), InRateBox 0 M k →
      (∀ i, 0 ≤ x i) → (∀ i, x i ≤ B) →
      (∀ i ∈ S, ∀ e, source e i < target e i →
        (∀ j ∈ S, source e j = 0) → (∏ j, x j ^ source e j) ≤ L) →
      (∑ i ∈ S, massAction source target k x i) ≤ K * ((∑ i ∈ S, x i) + L) := by
  let D := fun (i : Fin d) (e : Fin m) => M e * (∏ j, B ^ source e j) * (target e i : ℝ)
  have hD (i : Fin d) (e : Fin m) : 0 ≤ D i e :=
    mul_nonneg (mul_nonneg (hM e).le
      (Finset.prod_nonneg fun j _ => pow_nonneg (zero_le_one.trans hB) _)) (Nat.cast_nonneg _)
  have hsum (i : Fin d) : 0 ≤ ∑ e, D i e := Finset.sum_nonneg fun e _ => hD i e
  refine ⟨∑ i, ∑ e, D i e, Finset.sum_nonneg (fun i _ => hsum i), ?_⟩
  intro S L hL k x hk hx hb hin
  let W := (∑ i ∈ S, x i) + L
  have hW : 0 ≤ W := add_nonneg (Finset.sum_nonneg (fun i _ => hx i)) hL
  have hsub : (∑ i ∈ S, ∑ e, D i e) ≤ ∑ i, ∑ e, D i e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hsum i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsub hW)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  unfold massAction
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  have hk0 : 0 ≤ k e := (hk e).1
  have hp : 0 ≤ ∏ j, x j ^ source e j := Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _
  by_cases he : source e i < target e i
  · have hm := tail_monomial (source e) x S B L hB hL hx hb (hin i hi e he)
    calc
      _ ≤ k e * (∏ j, x j ^ source e j) * (target e i : ℝ) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (mul_nonneg hk0 hp)
      _ ≤ M e * ((∏ j, B ^ source e j) * W) * (target e i : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hk e).2 hm hp (hM e).le) (Nat.cast_nonneg _)
      _ = D i e * W := by unfold D; ring
  · have hd : (target e i : ℝ) ≤ source e i := Nat.cast_le.mpr (le_of_not_gt he)
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk0 hp)
      (sub_nonpos.mpr hd)).trans (mul_nonneg (hD i e) hW)

/-- One constant controls growth for every subset, including sets that
receive production from outside. The incoming bound need only be checked
on reactions whose source is disjoint from the subset. -/
theorem window_tail (source target : Fin m → Fin d → ℕ)
    (M η : Fin m → ℝ) (τ B : ℝ) (hM : ∀ e, 0 < M e) (hB : 1 ≤ B) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ),
      WindowRates M η τ k → WindowPath source target B k x → TailBound source target x τ G := by
  obtain ⟨K, hK, hd⟩ := tail_drift source target M B hM hB
  let H := ((d : ℝ) + 1) * τ
  refine ⟨max 1 (Real.exp (K*H)), le_max_left _ _, ?_⟩
  intro k x hk hx s hs S L hL hin r hr
  let A : (Fin d → ℝ) →L[ℝ] ℝ := ∑ i ∈ S, ContinuousLinearMap.proj i
  have hA (z : Fin d → ℝ) : A z = ∑ i ∈ S, z i := by
    simp [A]
  have hac : AbsolutelyContinuousOnInterval (fun t => A (x t)) s r :=
    A.lipschitzWith.comp_absolutelyContinuousOnInterval (hx.ac _ _ hs hr.1)
  have hconst : AbsolutelyContinuousOnInterval (fun _ => L) s r :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hcmp := intermittent_exp_comparison (a := s) (b := r) (C := -K)
    (x := fun t => -(A (x t) + L))
    (v := fun t => -A (massAction source target (k t) (x t))) (f := fun _ => 0)
    hr.1 (hac.add hconst).neg
    (by
      filter_upwards [hx.ode] with t ht hmem
      exact ((A.hasFDerivAt.comp_hasDerivAt t (ht (hs.trans hmem.1))).add_const L).neg)
    intervalIntegrable_const
    (by
      filter_upwards [hk.box] with t ht hmem
      have ht0 := hs.trans hmem.1
      apply mul_nonneg (Real.exp_pos _).le
      rw [hA, hA, neg_mul_neg, ← sub_eq_add_neg]
      exact sub_nonneg.mpr (hd S L hL _ _ (ht ht0) (fun i => (hx.pos t ht0 i).le)
        (hx.bound t ht0) (hin t ⟨hmem.1, hmem.2.trans hr.2⟩)))
  simp only [intervalIntegral.integral_zero, add_zero, neg_mul, Real.exp_neg, mul_neg,
    neg_le_neg_iff, hA] at hcmp
  have hgr := (inv_mul_le_iff₀ (Real.exp_pos (K*(r-s)))).mp hcmp
  have hle : Real.exp (K*(r-s)) ≤ Real.exp (K*H) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [show r ≤ s + H from hr.2]) hK)
  exact (le_add_of_nonneg_right hL).trans (hgr.trans
    (mul_le_mul_of_nonneg_right (hle.trans (le_max_right _ _))
      (add_nonneg (Finset.sum_nonneg (fun i _ => (hx.pos s hs i).le)) hL)))

end Maths.Reaction
