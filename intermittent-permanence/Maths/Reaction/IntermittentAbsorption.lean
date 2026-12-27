import Maths.Reaction.WeaklyReversiblePermanence

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators Topology

/-- The positive-rate certificate applies directly to an existing AC
trajectory. Only the a.e. box constraint is needed on its coefficients.
The compact set can enclose initial averages in several classes, provided
the trajectory under consideration starts in the class of `c`. -/
theorem endotactic_window_absorption {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (hendo : Endotactic source target)
    (lo hi : Fin m → ℝ) (hlo : ∀ e, 0 < lo e) (hbox : ∀ e, lo e ≤ hi e)
    (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Q : Set (Fin d → ℝ), IsCompact Q → (∀ z ∈ Q, ∀ i, 0 < z i) →
        ∃ T : ℝ, 0 ≤ T ∧
          ∀ (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ),
            (∀ᵐ t, 0 ≤ t → InRateBox lo hi (k t)) →
            (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) →
            (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) →
            x 0 ∈ positiveStoichiometricClass source target c → x 0 ∈ Q →
            ∀ t, T ≤ t → ∀ i, ε ≤ x t i := by
  obtain ⟨A⟩ := exists_networkAffineData source target lo hi hlo c hc
  let C := A.certificate hendo hlo hbox
  refine ⟨A.parameter 0, A.parameter_pos 0, ?_⟩
  intro Q hQ hpos
  obtain ⟨T, hT, habs⟩ := C.uniform_absorption_compact hQ
    (fun z hz => A.scale_interior_cover hendo hlo hbox z (hpos z hz))
  refine ⟨T, hT, ?_⟩
  intro k x hk hac hode hinit hx t ht i
  have hclass (r : ℝ) (hr : 0 ≤ r) :
      x r ∈ positiveStoichiometricClass source target c :=
    massAction_positive_class_on source target lo hi (fun e => (hlo e).le) c hr
      (by filter_upwards [hk] with s hs hmem; exact hs hmem.1)
      hinit (hac 0 r le_rfl hr)
      (by filter_upwards [hode] with s hs hmem; exact hs hmem.1) r ⟨hr, le_rfl⟩
  have hin : ∀ n, (C.scale n).Inward x (fun r => massAction source target (k r) (x r)) := by
    intro n
    filter_upwards [hk] with r hr hr0 hb j hj
    exact A.toScale_inward (A.parameter_pos n) (A.parameter_le n)
      hendo hlo hbox (k r) (hr hr0) (x r) (hclass r hr0) hb j hj
  have hz := habs x _ hx hac hode hin t ht
  exact (interior_subset (A.plateau_subset_interior
    (A.parameter_pos 0) (A.parameter_le 0) hz)).1 i

/-- The weakly reversible specialization follows by taking a return path. -/
theorem window_absorption {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (hweak : WeaklyReversible source target)
    (lo hi : Fin m → ℝ) (hlo : ∀ e, 0 < lo e) (hbox : ∀ e, lo e ≤ hi e)
    (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Q : Set (Fin d → ℝ), IsCompact Q → (∀ z ∈ Q, ∀ i, 0 < z i) →
        ∃ T : ℝ, 0 ≤ T ∧
          ∀ (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ),
            (∀ᵐ t, 0 ≤ t → InRateBox lo hi (k t)) →
            (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) →
            (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) →
            x 0 ∈ positiveStoichiometricClass source target c → x 0 ∈ Q →
            ∀ t, T ≤ t → ∀ i, ε ≤ x t i :=
  endotactic_window_absorption source target hweak.endotactic
    lo hi hlo hbox c hc

end Maths.Reaction
