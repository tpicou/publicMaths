import Maths.Reaction.Conservation
import Maths.Reaction.MassActionPositivity
import Mathlib.Topology.Order.Compact

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators
open scoped Topology

/-- If every active branch at a plateau point is constant, the point is
interior to the plateau. Finiteness excludes all inactive branches locally. -/
theorem BarrierScale.interior_plateau_of_active_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (C : BarrierScale X) {z : X}
    (hz : z ∈ C.plateau)
    (hzero : ∀ i, C.linear i z + C.offset i = C.value z → C.linear i = 0) :
    z ∈ interior C.plateau := by
  have he : C.value z = C.ceiling := hz
  have hlocal : ∀ i, ∀ᶠ y in 𝓝 z, C.ceiling ≤ C.linear i y + C.offset i := by
    intro i
    by_cases hi : C.linear i z + C.offset i = C.value z
    · have hL := hzero i hi
      have hb : C.offset i = C.ceiling := by simpa [hL, he] using hi
      exact Filter.Eventually.of_forall (by intro y; simp [hL, hb])
    · have hlt : C.ceiling < C.linear i z + C.offset i :=
        lt_of_le_of_ne (he ▸ affineMin_le C.n_pos C.linear C.offset z i) (Ne.symm (he ▸ hi))
      exact ((C.linear i).continuous.add_const (C.offset i)).continuousAt.eventually
        (eventually_gt_nhds hlt) |>.mono (fun _ h => h.le)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [Filter.eventually_all.mpr hlocal] with y hy
  apply le_antisymm (C.below_ceiling y)
  obtain ⟨i, hi⟩ := affineMin_attained C.n_pos C.linear C.offset y
  change C.ceiling ≤ affineMin C.n_pos C.linear C.offset y
  rw [← hi]
  exact hy i

/-- Compactness inside the strictly positive orthant gives genuine common
coordinate bounds. Merely being compact in the closed orthant would not. -/
theorem compact_positive_coordinate_bounds {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hpos : ∀ z ∈ K, ∀ i, 0 < z i) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ z ∈ K, ∀ i, ε ≤ z i ∧ z i ≤ ε⁻¹ := by
  let V : Set ℝ := ⋃ i : Fin d, (fun z : Fin d → ℝ => z i) '' K
  have hV : IsCompact V := isCompact_iUnion (fun i => hK.image (continuous_apply i))
  have hVp : ∀ y ∈ V, 0 < y := by
    intro y hy
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hy
    exact hpos z hz i
  obtain ⟨l, hl, hlow⟩ := hV.exists_forall_le' continuous_id.continuousOn hVp
  obtain ⟨M, hM⟩ := hV.bddAbove
  let U : ℝ := max 1 M
  have hU : 0 < U := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let ε : ℝ := min (1/2) (min l U⁻¹)
  have he : 0 < ε := lt_min (by norm_num) (lt_min hl (inv_pos.mpr hU))
  refine ⟨ε, he, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro z hz i
  have hv : z i ∈ V := mem_iUnion.mpr ⟨i, z, hz, rfl⟩
  refine ⟨(min_le_right _ _).trans ((min_le_left _ _).trans (hlow _ hv)), ?_⟩
  have hεU : ε ≤ U⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hUε : U ≤ ε⁻¹ := (le_inv_comm₀ hU he).mpr hεU
  exact (hM hv).trans ((le_max_right _ _).trans hUε)

namespace CommonCertificate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite cover is enough; the initial set need not fit in one plateau,
and the plateaus need not be nested. -/
theorem uniform_absorption_finite_cover {P Q : Set X} (C : CommonCertificate X P)
    (I : Finset ℕ) (hQ : ∀ z ∈ Q, ∃ n ∈ I, z ∈ (C.scale n).plateau) :
    ∃ T, 0 ≤ T ∧ ∀ x v : ℝ → X, x 0 ∈ Q →
      (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) →
      (∀ᵐ t, 0 ≤ t → HasDerivAt x (v t) t) →
      (∀ n, (C.scale n).Inward x v) →
      ∀ t, T ≤ t → x t ∈ (C.scale 0).plateau := by
  classical
  refine ⟨∑ n ∈ I, C.budget n, Finset.sum_nonneg (fun n _ => C.budget_nonneg n), ?_⟩
  intro x v hx hac hode hin t ht
  obtain ⟨n, hn, hstart⟩ := hQ (x 0) hx
  have hle : C.budget n ≤ ∑ j ∈ I, C.budget j :=
    Finset.single_le_sum (fun j _ => C.budget_nonneg j) hn
  apply (C.common_absorption hac hode hin n 0 le_rfl hstart).2 t
  simpa using hle.trans ht

/-- An open cover of a compact initial set supplies the missing uniformity
argument. Pointwise coverage by closed plateaus is not substituted here. -/
theorem uniform_absorption_compact {P Q : Set X} (C : CommonCertificate X P)
    (hQ : IsCompact Q) (hcover : ∀ z ∈ Q, ∃ n, z ∈ interior (C.scale n).plateau) :
    ∃ T, 0 ≤ T ∧ ∀ x v : ℝ → X, x 0 ∈ Q →
      (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) →
      (∀ᵐ t, 0 ≤ t → HasDerivAt x (v t) t) →
      (∀ n, (C.scale n).Inward x v) →
      ∀ t, T ≤ t → x t ∈ (C.scale 0).plateau := by
  obtain ⟨I, hI⟩ := hQ.elim_finite_subcover
    (fun n => interior (C.scale n).plateau) (fun _ => isOpen_interior)
    (by intro z hz; exact mem_iUnion.mpr (hcover z hz))
  apply C.uniform_absorption_finite_cover I
  intro z hz
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hI hz)
  obtain ⟨hnI, hnz⟩ := mem_iUnion.mp hn
  exact ⟨n, hnI, interior_subset hnz⟩

end CommonCertificate

/-- The coordinate-level permanence conclusion, with the order of its
quantifiers explicit. Positivity of the terminal compact plateau is a
spatial hypothesis, while trajectory class membership is still explicit. -/
theorem measurable_rate_uniform_permanence {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ)
    (P Q : Set (Fin d → ℝ)) (C : CommonCertificate (Fin d → ℝ) P)
    (hpositive : ∀ z ∈ (C.scale 0).plateau, ∀ i, 0 < z i)
    (hQ : IsCompact Q) (hcover : ∀ z ∈ Q, ∃ n, z ∈ interior (C.scale n).plateau)
    (inward : ∀ n k, InRateBox lo hi k → ∀ z ∈ P, z ∈ (C.scale n).box → ∀ i,
      (C.scale n).linear i z+(C.scale n).offset i=(C.scale n).value z →
      0 ≤ (C.scale n).linear i (massAction source target k z) ∧
      ((C.scale n).value z < (C.scale n).ceiling →
        (C.scale n).gap ≤ (C.scale n).linear i (massAction source target k z))) :
    ∃ ε T : ℝ, 0 < ε ∧ ε < 1 ∧ 0 ≤ T ∧
      ∀ (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ), x 0 ∈ Q →
      (∀ᵐ t, 0 ≤ t → InRateBox lo hi (k t)) →
      (∀ t, 0 ≤ t → x t ∈ P) →
      (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) →
      (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) →
      ∀ t, T ≤ t → ∀ i, ε ≤ x t i ∧ x t i ≤ ε⁻¹ := by
  obtain ⟨ε, he, he1, hb⟩ := compact_positive_coordinate_bounds (C.compact 0) hpositive
  obtain ⟨T, hT, hall⟩ := C.uniform_absorption_compact hQ hcover
  refine ⟨ε, T, he, he1, hT, ?_⟩
  intro k x hx hk hclass hac hode t ht i
  apply hb (x t) ?_ i
  apply hall x (fun t => massAction source target (k t) (x t)) hx hac hode ?_ t ht
  intro n
  filter_upwards [hk] with s hs hpos hbox hlabel hactive
  exact inward n (k s) (hs hpos) (x s) (hclass s hpos) hbox hlabel hactive

/-- Specialization to the actual positive stoichiometric class. Both affine
class preservation and positivity are proved from the initial condition and
the a.e. equation. Existence of a global AC solution remains an input. -/
theorem measurable_rate_permanence_in_class {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ) (c : Fin d → ℝ)
    (hlo : ∀ e, 0 ≤ lo e)
    (Q : Set (Fin d → ℝ))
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
      ∀ (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ), x 0 ∈ Q →
      (∀ᵐ t, 0 ≤ t → InRateBox lo hi (k t)) →
      (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) →
      (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) →
      ∀ t, T ≤ t → ∀ i, ε ≤ x t i ∧ x t i ≤ ε⁻¹ := by
  obtain ⟨ε, T, he, he1, hT, hall⟩ := measurable_rate_uniform_permanence source target lo hi
    (positiveStoichiometricClass source target c) Q C hpositive hQ hcover inward
  refine ⟨ε, T, he, he1, hT, ?_⟩
  intro k x hx hk hac hode
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i := by
    intro t ht
    apply massAction_positive_on source target hi ht (hac 0 t le_rfl ht)
      (by filter_upwards [hode] with s hs hmem; exact hs hmem.1)
      (by
        filter_upwards [hk] with s hs hmem e
        exact ⟨(hlo e).trans ((hs hmem.1 e).1), (hs hmem.1 e).2⟩)
      (hQP hx).1 t ⟨ht, le_rfl⟩
  exact hall k x hx hk
    (fun t ht => positive_class_preserved source target k x c (hQP hx) hpos hac hode ht)
    hac hode

end Maths.Reaction
