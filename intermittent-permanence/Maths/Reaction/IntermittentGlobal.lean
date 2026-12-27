import Maths.Reaction.IntermittentData
import Maths.Reaction.MassActionGlobal

/-!
A strictly positive conservation vector bounds the whole positive class.
This gives a uniform continuation bound even when some rates vanish.
-/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators NNReal

/-- A coordinate of a positive state is bounded by its conserved total
divided by that coordinate's weight. Summing these bounds avoids any
nonempty dimension hypothesis. -/
private theorem conserved_class_bound {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (c w : Fin d → ℝ) (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i)
    (hcons : ∀ e, (∑ i, w i * reactionVector source target e i) = 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ positiveStoichiometricClass source target c, ‖z‖ ≤ B := by
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∑ i, w i * z i
      map_add' := by
        intro x y
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        change (∑ i, w i * (a * x i)) = a * ∑ i, w i * x i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _ }
  have hker : stoichiometricSpace source target ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, rfl⟩
    exact LinearMap.mem_ker.mpr (hcons e)
  have hmass : 0 ≤ L c := by
    change 0 ≤ ∑ i, w i * c i
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hc i).le
  let B := max 1 (∑ i, L c / w i)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB, ?_⟩
  intro z hz
  have htotal : L (z - c) = 0 := LinearMap.mem_ker.mp (hker hz.2)
  rw [map_sub, sub_eq_zero] at htotal
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_pos (hz.1 i)]
  calc
    z i ≤ L c / w i := by
      rw [le_div_iff₀ (hw i), mul_comm, ← htotal]
      exact Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (hz.1 j).le)
        (Finset.mem_univ i)
    _ ≤ ∑ j, L c / w j := Finset.single_le_sum
      (fun j _ => div_nonneg hmass (hw j).le) (Finset.mem_univ i)
    _ ≤ B := le_max_right _ _

/-- The common upper bound is chosen before the schedule and initial state.
Only the a.e. rate box and measurability are needed for global
existence and uniqueness. -/
theorem window_global {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (M η : Fin m → ℝ) (τ : ℝ) (c w : Fin d → ℝ)
    (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i)
    (hcons : ∀ e, (∑ i, w i * reactionVector source target e i) = 0)
    (hM : ∀ e, 0 < M e) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (k : ℝ → Fin m → ℝ), WindowRates M η τ k →
      ∀ x₀ ∈ positiveStoichiometricClass source target c,
        ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧ WindowPath source target B k x ∧
          (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
          (∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
            (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
            (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
            ∀ t, 0 ≤ t → y t = x t) := by
  obtain ⟨B, hB, hbound⟩ := conserved_class_bound source target c w hc hw hcons
  refine ⟨B, hB, ?_⟩
  intro k hk x₀ hx₀
  let R : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  have hkb : ∀ᵐ t, 0 ≤ t → ‖k t‖ ≤ ‖M‖ := by
    filter_upwards [hk.box] with t ht ht0
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr
    intro e
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ k t e from (ht ht0 e).1)]
    apply (ht ht0 e).2.trans
    simpa only [Real.norm_eq_abs, abs_of_pos (hM e)] using norm_le_pi_norm M e
  have hfinite : ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin d → ℝ, x 0 = x₀ →
      AbsolutelyContinuousOnInterval x 0 T →
      (∀ᵐ t, t ∈ Icc 0 T → HasDerivAt x (massAction source target (k t) (x t)) t) →
      ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R := by
    intro T hT x hinit hac hode t ht
    exact hbound _ (massAction_positive_class_on source target 0 M (fun _ => le_rfl) c hT
      (by filter_upwards [hk.box] with r hr hmem; exact hr hmem.1)
      (by simpa [hinit] using hx₀) hac hode t ht)
  obtain ⟨x, hinit, hac, hode, hnorm⟩ := massAction_global_of_finite_bound source target k x₀
    ‖M‖₊ R hk.meas hkb (hbound _ hx₀) hfinite
  have hclass : ∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c := by
    intro t ht
    exact massAction_positive_class_on source target 0 M (fun _ => le_rfl) c ht
      (by filter_upwards [hk.box] with s hs hmem; exact hs hmem.1)
      (by simpa [hinit] using hx₀) (hac 0 t le_rfl ht)
      (by filter_upwards [hode] with s hs hmem; exact hs hmem.1) t ⟨ht, le_rfl⟩
  refine ⟨x, hinit, ⟨hac, hode, fun t ht => (hclass t ht).1, ?_⟩, hclass, ?_⟩
  · intro t ht i
    exact (le_abs_self _).trans ((norm_le_pi_norm (x t) i).trans (hnorm t ht))
  · intro y hyinit hyac hyode t ht
    apply massAction_unique_ae_rates source target ht
      (by filter_upwards [hkb] with s hs hmem; exact hs hmem.1)
      (Filter.Eventually.of_forall (fun _ _ => rfl)) (hyac 0 t le_rfl ht) (hac 0 t le_rfl ht)
      (by filter_upwards [hyode] with s hs hmem; exact hs hmem.1)
      (by filter_upwards [hode] with s hs hmem; exact hs hmem.1)
      (hyinit.trans hinit.symm) t ⟨ht, le_rfl⟩

end Maths.Reaction
