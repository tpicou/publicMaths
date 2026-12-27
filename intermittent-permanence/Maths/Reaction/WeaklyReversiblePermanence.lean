import Maths.Reaction.NetworkCertificate

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- End-to-end measurable-rate permanence. The compact convex absorbing
set and coordinate bounds are chosen before the compact initial set, the
measurable schedule, and the initial point. Only the entry time depends on
the compact initial set. No affine certificate, trajectory, or existence
assertion is assumed. Uniqueness is on nonnegative times. -/
theorem endotactic_measurable_common_absorber {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (hendo : Endotactic source target)
    (lo hi : Fin m → ℝ) (hlo : ∀ e, 0 < lo e) (hbox : ∀ e, lo e ≤ hi e)
    (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ (K : Set (Fin d → ℝ)) (ε : ℝ),
      IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧
      K ⊆ positiveStoichiometricClass source target c ∧ 0 < ε ∧ ε < 1 ∧
      (∀ z ∈ K, ∀ i, ε ≤ z i ∧ z i ≤ ε⁻¹) ∧
      ∀ Q : Set (Fin d → ℝ), IsCompact Q → Q ⊆ positiveStoichiometricClass source target c →
        ∃ T : ℝ, 0 ≤ T ∧
          ∀ k : ℝ → Fin m → ℝ, AEStronglyMeasurable k volume →
          (∀ᵐ t, 0 ≤ t → InRateBox lo hi (k t)) →
          ∀ x₀ ∈ Q, ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
            (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
            (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
            (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
            (∀ t, T ≤ t → x t ∈ K) ∧
            (x₀ ∈ K → ∀ t, 0 ≤ t → x t ∈ K) ∧
            (∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
              (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
              (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
              ∀ t, 0 ≤ t → y t = x t) := by
  obtain ⟨A⟩ := exists_networkAffineData source target lo hi hlo c hc
  let C := A.certificate hendo hlo hbox
  let S : Set (Fin d → ℝ) := {z | z-c ∈ stoichiometricSpace source target}
  let K := (C.scale 0).plateau ∩ S
  have hSclosed : IsClosed S :=
    (stoichiometricSpace source target).closed_of_finiteDimensional.preimage
      (continuous_id.sub continuous_const)
  have hSconvex : Convex ℝ S := by
    intro x hx y hy a b _ _ hab
    have hh := (stoichiometricSpace source target).add_mem
      ((stoichiometricSpace source target).smul_mem a hx)
      ((stoichiometricSpace source target).smul_mem b hy)
    have he : a • (x-c)+b • (y-c) = (a • x+b • y)-c := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [he] at hh
    exact hh
  have hKcompact : IsCompact K := (C.compact 0).inter_right hSclosed
  have hpositive : ∀ z ∈ (C.scale 0).plateau, ∀ i, 0 < z i := by
    intro z hz i
    have hb := interior_subset (A.plateau_subset_interior
      (A.parameter_pos 0) (A.parameter_le 0) hz)
    exact (A.parameter_pos 0).trans_le (hb.1 i)
  have hKP : K ⊆ positiveStoichiometricClass source target c :=
    fun z hz => ⟨hpositive z hz.1, hz.2⟩
  obtain ⟨ε, he, he1, hε⟩ := compact_positive_coordinate_bounds hKcompact
    (fun z hz => (hKP hz).1)
  refine ⟨K, ε, hKcompact, (C.convex 0).inter hSconvex,
    ⟨c, rfl, by simp [S]⟩, hKP, he, he1, hε, ?_⟩
  intro Q hQ hQP
  obtain ⟨T, hT, habs⟩ := C.uniform_absorption_compact hQ
    (fun z hz => A.scale_interior_cover hendo hlo hbox z (hQP hz).1)
  refine ⟨T, hT, ?_⟩
  intro k hk hkbox x₀ hx₀
  obtain ⟨x, hinit, hac, hode, hclass, huniq⟩ := massAction_global_from_certificate
    source target lo hi (fun e => (hlo e).le) c C
    (fun n k hk z hz hb j hj =>
      (A.toScale_inward (A.parameter_pos n) (A.parameter_le n)
        hendo hlo hbox k hk z hz hb j hj).1) k hk hkbox x₀ (hQP hx₀)
  have hin : ∀ n, (C.scale n).Inward x (fun t => massAction source target (k t) (x t)) := by
    intro n
    filter_upwards [hkbox] with t ht ht0 hb j hj
    exact A.toScale_inward (A.parameter_pos n) (A.parameter_le n)
      hendo hlo hbox (k t) (ht ht0) (x t) (hclass t ht0) hb j hj
  refine ⟨x, hinit, hac, hode, hclass, ?_, ?_, huniq⟩
  · intro t ht
    exact ⟨habs x _ (by simpa [hinit] using hx₀) hac hode hin t ht,
      (hclass t (hT.trans ht)).2⟩
  · intro hstart t ht
    exact ⟨(C.scale 0).invariant hac hode (hin 0) le_rfl ht
      (by simpa [hinit] using hstart.1), (hclass t ht).2⟩

/-- The weakly reversible specialization follows by taking a return path. -/
theorem weaklyReversible_measurable_common_absorber {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (hweak : WeaklyReversible source target)
    (lo hi : Fin m → ℝ) (hlo : ∀ e, 0 < lo e) (hbox : ∀ e, lo e ≤ hi e)
    (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ (K : Set (Fin d → ℝ)) (ε : ℝ),
      IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧
      K ⊆ positiveStoichiometricClass source target c ∧ 0 < ε ∧ ε < 1 ∧
      (∀ z ∈ K, ∀ i, ε ≤ z i ∧ z i ≤ ε⁻¹) ∧
      ∀ Q : Set (Fin d → ℝ), IsCompact Q → Q ⊆ positiveStoichiometricClass source target c →
        ∃ T : ℝ, 0 ≤ T ∧
          ∀ k : ℝ → Fin m → ℝ, AEStronglyMeasurable k volume →
          (∀ᵐ t, 0 ≤ t → InRateBox lo hi (k t)) →
          ∀ x₀ ∈ Q, ∃ x : ℝ → Fin d → ℝ, x 0 = x₀ ∧
            (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
            (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
            (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
            (∀ t, T ≤ t → x t ∈ K) ∧
            (x₀ ∈ K → ∀ t, 0 ≤ t → x t ∈ K) ∧
            (∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
              (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
              (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
              ∀ t, 0 ≤ t → y t = x t) :=
  endotactic_measurable_common_absorber source target hweak.endotactic
    lo hi hlo hbox c hc

/-- Coordinate form of the theorem: one positive lower bound and reciprocal
upper bound work for the whole positive class and every measurable schedule;
entry times are uniform on each compact initial set. -/
theorem weaklyReversible_measurable_permanence {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (hweak : WeaklyReversible source target)
    (lo hi : Fin m → ℝ) (hlo : ∀ e, 0 < lo e) (hbox : ∀ e, lo e ≤ hi e)
    (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ Q : Set (Fin d → ℝ), IsCompact Q → Q ⊆ positiveStoichiometricClass source target c →
        ∃ T : ℝ, 0 ≤ T ∧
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
  obtain ⟨K, ε, _, _, _, _, he, he1, hε, hall⟩ :=
    weaklyReversible_measurable_common_absorber source target hweak lo hi hlo hbox c hc
  refine ⟨ε, he, he1, ?_⟩
  intro Q hQ hQP
  obtain ⟨T, hT, hsol⟩ := hall Q hQ hQP
  refine ⟨T, hT, ?_⟩
  intro k hk hkbox x₀ hx₀
  obtain ⟨x, hinit, hac, hode, hclass, habs, _, huniq⟩ := hsol k hk hkbox x₀ hx₀
  exact ⟨x, hinit, hac, hode, hclass, fun t ht => hε (x t) (habs t ht), huniq⟩

end Maths.Reaction
