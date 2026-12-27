import Maths.Reaction.RateBox
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Conservation for absolutely continuous mass-action trajectories. The rates
may vary arbitrarily in time. No class-membership hypothesis is used to
prove preservation of the affine stoichiometric class.
-/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators

def reactionVector {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (e : Fin m) : Fin d → ℝ := fun i => (target e i : ℝ) - (source e i : ℝ)

def stoichiometricSpace {d m : ℕ} (source target : Fin m → Fin d → ℕ) :
    Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range (reactionVector source target))

theorem massAction_eq_sum {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (k : Fin m → ℝ) (x : Fin d → ℝ) :
    massAction source target k x =
      ∑ e, (k e * ∏ j, x j ^ source e j) • reactionVector source target e := by
  ext i
  simp [massAction, reactionVector, Finset.sum_apply]

theorem massAction_mem_stoichiometricSpace {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (k : Fin m → ℝ) (x : Fin d → ℝ) :
    massAction source target k x ∈ stoichiometricSpace source target := by
  rw [massAction_eq_sum]
  apply Submodule.sum_mem
  intro e _
  apply Submodule.smul_mem
  exact Submodule.subset_span (Set.mem_range_self e)

/-- An annihilating linear functional is conserved by an a.e. ODE. -/
theorem conserved_linear_functional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] ℝ) {x v : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, t ∈ Icc a b → HasDerivAt x (v t) t)
    (hzero : ∀ᵐ t, t ∈ Icc a b → L (v t) = 0) : L (x b) = L (x a) := by
  have hf := L.lipschitzWith.comp_absolutelyContinuousOnInterval hac
  obtain ⟨c, hc⟩ := hf.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hode, hzero] with t ht hz hmem
    rw [uIcc_of_le hab] at hmem
    simpa only [hz hmem] using L.hasFDerivAt.comp_hasDerivAt t (ht hmem))
  exact (hc b (right_mem_uIcc)).trans (hc a (left_mem_uIcc)).symm

/-- Affine class preservation is a conclusion, for every specified global
Carathéodory trajectory. Positivity and existence are separate questions. -/
theorem stoichiometric_class_preserved {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (k : ℝ → Fin m → ℝ)
    (x : ℝ → Fin d → ℝ)
    (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t)
    {t : ℝ} (ht : 0 ≤ t) : x t - x 0 ∈ stoichiometricSpace source target := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  let L : (Fin d → ℝ) →L[ℝ] ℝ := φ.toContinuousLinearMap
  have hzero : ∀ z ∈ stoichiometricSpace source target, L z = 0 :=
    (Submodule.mem_dualAnnihilator φ).mp hφ
  have hc := conserved_linear_functional L ht (hac 0 t le_rfl ht)
    (by filter_upwards [hode] with s hs hst; exact hs hst.1)
    (Filter.Eventually.of_forall (fun s _ =>
      hzero _ (massAction_mem_stoichiometricSpace source target (k s) (x s))))
  change φ (x t - x 0) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hc

def positiveStoichiometricClass {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z | (∀ i, 0 < z i) ∧ z-c ∈ stoichiometricSpace source target}

/-- Positivity plus the proved conservation law gives membership in the
positive stoichiometric class of any fixed representative. -/
theorem positive_class_preserved {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ) (c : Fin d → ℝ)
    (hinit : x 0 ∈ positiveStoichiometricClass source target c)
    (hpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i)
    (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ positiveStoichiometricClass source target c := by
  refine ⟨hpos t ht, ?_⟩
  have h := (stoichiometricSpace source target).add_mem
    (stoichiometric_class_preserved source target k x hac hode ht) hinit.2
  simpa only [sub_add_sub_cancel] using h

end Maths.Reaction
