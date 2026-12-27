import Maths.Reaction.MassActionContinuation
import Maths.Reaction.Permanence

namespace Maths.Reaction

open Set Filter MeasureTheory Metric Function
open scoped BigOperators Topology NNReal

/-- A priori bounds for all finite-time solutions close the global-existence
argument. Local solutions are constructed, continued on a common time step,
and identified on overlaps by the proved a.e. uniqueness theorem. -/
theorem massAction_global_of_finite_bound {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (k : ℝ → Fin m → ℝ)
    (x₀ : Fin d → ℝ) (B R : ℝ≥0)
    (hk : AEStronglyMeasurable k volume)
    (hkb : ∀ᵐ t, 0 ≤ t → ‖k t‖ ≤ B) (hx₀ : ‖x₀‖ ≤ R)
    (hbounded : ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin d → ℝ, x 0 = x₀ →
      AbsolutelyContinuousOnInterval x 0 T →
      (∀ᵐ t, t ∈ Icc 0 T → HasDerivAt x (massAction source target (k t) (x t)) t) →
      ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) :
    ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
      (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
      (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
      (∀ t, 0 ≤ t → ‖x t‖ ≤ R) := by
  obtain ⟨τ₀, hτ₀, L, hlocal⟩ := massAction_uniform_local_existence source target B R
  obtain ⟨τ, hτ, hcontinue⟩ := massAction_continue_of_bounded source target B R
  let endpoint (n : ℕ) : ℝ := τ₀+(n : ℝ)*τ
  have hepos (n : ℕ) : 0 < endpoint n := by
    dsimp [endpoint]
    positivity
  have hstep (n : ℕ) : endpoint (n+1) = endpoint n+τ := by
    simp [endpoint, Nat.cast_add, add_mul]
    ring
  let Good (T : ℝ) (x : ℝ → Fin d → ℝ) : Prop :=
    x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 T ∧
      (∀ᵐ t, t ∈ Icc 0 T → HasDerivAt x (massAction source target (k t) (x t)) t)
  have hfinite : ∀ n : ℕ, ∃ x, Good (endpoint n) x := by
    intro n
    induction n with
    | zero =>
      obtain ⟨x, hxinit, _, hxac, _, hxode⟩ := hlocal 0 k hk
        (by filter_upwards [hkb] with t ht hmem; exact ht hmem.1) x₀ hx₀
      exact ⟨x, hxinit, by simpa [endpoint] using hxac, by simpa [endpoint] using hxode⟩
    | succ n ih =>
      obtain ⟨x, hxinit, hxac, hxode⟩ := ih
      have hb := hbounded (endpoint n) (hepos n).le x hxinit hxac hxode
      obtain ⟨u, hux, huac, huode⟩ := hcontinue k hk hkb (endpoint n) (hepos n) x
        (fun t ht => hb t ⟨ht.1, ht.2.le⟩)
        (by
          intro a b ha hab hb
          apply hxac.mono
          rw [uIcc_of_le hab, uIcc_of_le (hepos n).le]
          exact Icc_subset_Icc ha hb.le)
        (by filter_upwards [hxode] with t ht hmem; exact ht ⟨hmem.1, hmem.2.le⟩)
      refine ⟨u, (hux ⟨le_rfl, hepos n⟩).trans hxinit, ?_, ?_⟩
      · simpa [hstep] using huac
      · simpa [hstep] using huode
  choose xs hxs using hfinite
  have hoverlap (n m : ℕ) (t : ℝ) (ht : 0 ≤ t)
      (hn : t ≤ endpoint n) (hm : t ≤ endpoint m) : xs n t = xs m t := by
    have hnac : AbsolutelyContinuousOnInterval (xs n) 0 t := (hxs n).2.1.mono (by
      rw [uIcc_of_le ht, uIcc_of_le (hepos n).le]
      exact Icc_subset_Icc le_rfl hn)
    have hmac : AbsolutelyContinuousOnInterval (xs m) 0 t := (hxs m).2.1.mono (by
      rw [uIcc_of_le ht, uIcc_of_le (hepos m).le]
      exact Icc_subset_Icc le_rfl hm)
    apply massAction_unique_ae_rates source target ht
      (by filter_upwards [hkb] with s hs hmem; exact hs hmem.1)
      (Filter.Eventually.of_forall (fun _ _ => rfl)) hnac hmac
      (by filter_upwards [(hxs n).2.2] with s hs hmem; exact hs ⟨hmem.1, hmem.2.trans hn⟩)
      (by filter_upwards [(hxs m).2.2] with s hs hmem; exact hs ⟨hmem.1, hmem.2.trans hm⟩)
      ((hxs n).1.trans (hxs m).1.symm) t ⟨ht, le_rfl⟩
  have hcover : ∀ t : ℝ, ∃ n : ℕ, t < endpoint n := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt ((t-τ₀)/τ)
    have hmul := (div_lt_iff₀ hτ).mp hn
    exact ⟨n, by dsimp [endpoint]; linarith⟩
  let idx (t : ℝ) : ℕ := Classical.choose (hcover t)
  have hidx (t : ℝ) : t < endpoint (idx t) := Classical.choose_spec (hcover t)
  let x : ℝ → Fin d → ℝ := fun t => xs (idx t) t
  have heq (n : ℕ) : EqOn x (xs n) (Icc 0 (endpoint n)) := by
    intro t ht
    exact hoverlap (idx t) n t ht.1 (hidx t).le ht.2
  refine ⟨x, (heq 0 ⟨le_rfl, (hepos 0).le⟩).trans (hxs 0).1, ?_, ?_, ?_⟩
  · intro a b ha hab
    obtain ⟨n, hn⟩ := hcover b
    have hsub : uIcc a b ⊆ uIcc 0 (endpoint n) := by
      rw [uIcc_of_le hab, uIcc_of_le (hepos n).le]
      exact Icc_subset_Icc ha hn.le
    apply ((hxs n).2.1.mono hsub).congr
    intro t ht
    have hI : t ∈ Icc 0 (endpoint n) := by
      simpa [uIcc_of_le (hepos n).le] using hsub ht
    exact (heq n hI).symm
  · have hall : ∀ᵐ t, ∀ n, t ∈ Icc 0 (endpoint n) →
        HasDerivAt (xs n) (massAction source target (k t) (xs n t)) t :=
      ae_all_iff.mpr (fun n => (hxs n).2.2)
    filter_upwards [hall, volume.ae_ne 0] with t ht hne ht0
    obtain ⟨n, hn⟩ := hcover t
    have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
    have he : x =ᶠ[𝓝 t] xs n := by
      filter_upwards [Ioo_mem_nhds hpos hn] with s hs
      exact heq n ⟨hs.1.le, hs.2.le⟩
    rw [heq n ⟨ht0, hn.le⟩]
    exact (ht n ⟨ht0, hn.le⟩).congr_of_eventuallyEq he
  · intro t ht
    obtain ⟨n, hn⟩ := hcover t
    rw [heq n ⟨ht, hn.le⟩]
    exact hbounded (endpoint n) (hepos n).le (xs n) (hxs n).1 (hxs n).2.1 (hxs n).2.2
      t ⟨ht, hn.le⟩

/-- Positive stoichiometric-class preservation on a specified finite
interval. This version can be used before global existence is established. -/
theorem massAction_positive_class_on {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ)
    (hlo : ∀ e, 0 ≤ lo e) (c₀ : Fin d → ℝ)
    {k : ℝ → Fin m → ℝ} {x : ℝ → Fin d → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hbox : ∀ᵐ t, t ∈ Icc 0 T → InRateBox lo hi (k t))
    (hinit : x 0 ∈ positiveStoichiometricClass source target c₀)
    (hac : AbsolutelyContinuousOnInterval x 0 T)
    (hode : ∀ᵐ t, t ∈ Icc 0 T → HasDerivAt x (massAction source target (k t) (x t)) t) :
    ∀ t ∈ Icc 0 T, x t ∈ positiveStoichiometricClass source target c₀ := by
  have hpos := massAction_positive_on source target hi hT hac hode
    (by
      filter_upwards [hbox] with t ht hmem e
      exact ⟨(hlo e).trans (ht hmem e).1, (ht hmem e).2⟩) hinit.1
  intro t ht
  have hS : x t-x 0 ∈ stoichiometricSpace source target := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    let A : (Fin d → ℝ) →L[ℝ] ℝ := φ.toContinuousLinearMap
    have hzero : ∀ z ∈ stoichiometricSpace source target, A z = 0 :=
      (Submodule.mem_dualAnnihilator φ).mp hφ
    have hc := conserved_linear_functional A ht.1
      (hac.mono (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]
        exact Icc_subset_Icc le_rfl ht.2))
      (by filter_upwards [hode] with s hs hmem; exact hs ⟨hmem.1, hmem.2.trans ht.2⟩)
      (Filter.Eventually.of_forall (fun s _ =>
        hzero _ (massAction_mem_stoichiometricSpace source target (k s) (x s))))
    change φ (x t-x 0) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hc
  refine ⟨hpos t ht, ?_⟩
  simpa only [sub_add_sub_cancel] using
    (stoichiometricSpace source target).add_mem hS hinit.2

/-- Common spatial certificates now supply their own global solution.
Finite-time invariance gives the a priori bound needed by continuation;
no global trajectory or global-existence theorem is an input. -/
theorem massAction_global_from_certificate {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ)
    (hlo : ∀ e, 0 ≤ lo e) (c : Fin d → ℝ)
    (C : CommonCertificate (Fin d → ℝ) (positiveStoichiometricClass source target c))
    (inward : ∀ n k, InRateBox lo hi k →
      ∀ z ∈ positiveStoichiometricClass source target c, z ∈ (C.scale n).box → ∀ i,
      (C.scale n).linear i z+(C.scale n).offset i=(C.scale n).value z →
      0 ≤ (C.scale n).linear i (massAction source target k z))
    (k : ℝ → Fin m → ℝ) (hk : AEStronglyMeasurable k volume)
    (hbox : ∀ᵐ t, 0 ≤ t → InRateBox lo hi (k t))
    (x₀ : Fin d → ℝ) (hx₀ : x₀ ∈ positiveStoichiometricClass source target c) :
    ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
      (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
      (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
      (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
      (∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
        (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
        (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
        ∀ t, 0 ≤ t → y t = x t) := by
  obtain ⟨n, hn⟩ := C.cover x₀ hx₀
  obtain ⟨M, hM⟩ := (C.compact n).exists_bound_of_continuousOn continuous_id.continuousOn
  let R : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  have hR : ∀ z ∈ (C.scale n).plateau, ‖z‖ ≤ R := by
    intro z hz
    exact (hM z hz).trans (le_max_right _ _)
  have hkb : ∀ᵐ t, 0 ≤ t → ‖k t‖ ≤ ‖hi‖ := by
    filter_upwards [hbox] with t ht ht0
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg hi)).mpr
    intro e
    rw [Real.norm_eq_abs, abs_of_nonneg ((hlo e).trans (ht ht0 e).1)]
    exact (ht ht0 e).2.trans ((le_abs_self _).trans (norm_le_pi_norm hi e))
  have hfinite : ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin d → ℝ, x 0 = x₀ →
      AbsolutelyContinuousOnInterval x 0 T →
      (∀ᵐ t, t ∈ Icc 0 T → HasDerivAt x (massAction source target (k t) (x t)) t) →
      ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R := by
    intro T hT x hinit hac hode
    have hclass := massAction_positive_class_on source target lo hi hlo c hT
      (by filter_upwards [hbox] with t ht hmem; exact ht hmem.1)
      (by simpa [hinit] using hx₀) hac hode
    intro t ht
    apply hR (x t)
    apply (C.scale n).invariant_on ht.1
      (hac.mono (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]
        exact Icc_subset_Icc le_rfl ht.2))
      (by filter_upwards [hode] with s hs hmem; exact hs ⟨hmem.1, hmem.2.trans ht.2⟩)
      (by
        filter_upwards [hbox] with s hs hmem hstate i hi'
        exact inward n (k s) (hs hmem.1) (x s)
          (hclass s ⟨hmem.1, hmem.2.trans ht.2⟩) hstate i hi')
      (by simpa [hinit] using hn)
  obtain ⟨x, hinit, hac, hode, _⟩ := massAction_global_of_finite_bound source target k x₀
    ‖hi‖₊ R hk hkb (hR x₀ hn) hfinite
  refine ⟨x, hinit, hac, hode, ?_, ?_⟩
  · intro t ht
    exact massAction_positive_class_on source target lo hi hlo c ht
      (by filter_upwards [hbox] with s hs hmem; exact hs hmem.1)
      (by simpa [hinit] using hx₀) (hac 0 t le_rfl ht)
      (by filter_upwards [hode] with s hs hmem; exact hs hmem.1) t ⟨ht, le_rfl⟩
  · intro y hyinit hyac hyode t ht
    apply massAction_unique_ae_rates source target ht
      (by filter_upwards [hkb] with s hs hmem; exact hs hmem.1)
      (Filter.Eventually.of_forall (fun _ _ => rfl)) (hyac 0 t le_rfl ht) (hac 0 t le_rfl ht)
      (by filter_upwards [hyode] with s hs hmem; exact hs hmem.1)
      (by filter_upwards [hode] with s hs hmem; exact hs hmem.1)
      (hyinit.trans hinit.symm) t ⟨ht, le_rfl⟩

/-- The measurable-rate extension with its analytic existence gap closed.
The common concentration bounds and entry time are chosen before the rate
schedule and initial point. The spatial certificate and its geometric/drift
properties remain hypotheses; existence, positivity and uniqueness do not. -/
theorem measurable_rate_permanence_exists {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ)
    (hlo : ∀ e, 0 ≤ lo e) (c : Fin d → ℝ) (Q : Set (Fin d → ℝ))
    (C : CommonCertificate (Fin d → ℝ) (positiveStoichiometricClass source target c))
    (hpositive : ∀ z ∈ (C.scale 0).plateau, ∀ i, 0 < z i)
    (hQ : IsCompact Q) (hQP : Q ⊆ positiveStoichiometricClass source target c)
    (hcover : ∀ z ∈ Q, ∃ n, z ∈ interior (C.scale n).plateau)
    (inward : ∀ n k, InRateBox lo hi k →
      ∀ z ∈ positiveStoichiometricClass source target c, z ∈ (C.scale n).box → ∀ i,
      (C.scale n).linear i z+(C.scale n).offset i=(C.scale n).value z →
      0 ≤ (C.scale n).linear i (massAction source target k z) ∧
      ((C.scale n).value z < (C.scale n).ceiling →
        (C.scale n).gap ≤ (C.scale n).linear i (massAction source target k z))) :
    ∃ ε T : ℝ, 0 < ε ∧ ε < 1 ∧ 0 ≤ T ∧
      ∀ k : ℝ → Fin m → ℝ, AEStronglyMeasurable k volume →
      (∀ᵐ t, 0 ≤ t → InRateBox lo hi (k t)) →
      ∀ x₀ ∈ Q, ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
        (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
        (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
        (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
        (∀ t, T ≤ t → ∀ i, ε ≤ x t i ∧ x t i ≤ ε⁻¹) ∧
        (∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
          (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
          (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
          ∀ t, 0 ≤ t → y t = x t) := by
  obtain ⟨ε, T, he, he1, hT, hperm⟩ := measurable_rate_permanence_in_class
    source target lo hi c hlo Q C hpositive hQ hQP hcover inward
  refine ⟨ε, T, he, he1, hT, ?_⟩
  intro k hk hbox x₀ hx₀
  obtain ⟨x, hinit, hac, hode, hclass, huniq⟩ := massAction_global_from_certificate
    source target lo hi hlo c C
    (fun n k hk z hz hbox i hi' => (inward n k hk z hz hbox i hi').1)
    k hk hbox x₀ (hQP hx₀)
  refine ⟨x, hinit, hac, hode, hclass, ?_, huniq⟩
  exact hperm k x (by simpa [hinit] using hx₀) hbox hac hode

end Maths.Reaction
