import Maths.Reaction.IntermittentIntegrated

/-! The four-species cycle 2A+B → 2B+C → 2C+D → 2D+A → 2A+B. -/

open Maths.Reaction Set Filter MeasureTheory
open scoped BigOperators

namespace IntermittentCycle

-- Rows index the reactions. Columns are A, B, C, D in that order.
def source : Fin 4 → Fin 4 → ℕ :=
  ![![2, 1, 0, 0], ![0, 2, 1, 0], ![0, 0, 2, 1], ![1, 0, 0, 2]]

def target : Fin 4 → Fin 4 → ℕ := ![source 1, source 2, source 3, source 0]

/-- The other three reactions form a directed return path for each edge. -/
theorem return_paths : WeaklyReversible source target := by
  let E := fun a b => ∃ i, source i = a ∧ target i = b
  have edge (i : Fin 4) : Relation.TransGen E (source i) (target i) :=
    .single ⟨i, rfl, rfl⟩
  intro i
  fin_cases i
  · exact ((edge 1).trans (edge 2)).trans (edge 3)
  · exact ((edge 2).trans (edge 3)).trans (edge 0)
  · exact ((edge 3).trans (edge 0)).trans (edge 1)
  · exact ((edge 0).trans (edge 1)).trans (edge 2)

theorem conserves_total (e : Fin 4) :
    (∑ i, reactionVector source target e i) = 0 := by
  fin_cases e <;> norm_num [reactionVector, target, source, Fin.sum_univ_succ]

/-- The first three reaction vectors already span the zero-total hyperplane. -/
theorem mem_space_iff (z : Fin 4 → ℝ) :
    z ∈ stoichiometricSpace source target ↔ (∑ i, z i) = 0 := by
  constructor
  · intro hz
    refine Submodule.span_induction (p := fun x _ => (∑ i, x i) = 0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨e, rfl⟩
      exact conserves_total e
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro r x _ hx
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx, mul_zero]
  · intro hz
    rw [Fin.sum_univ_four] at hz
    let a := (-4 * z 0 - z 1 - 2 * z 2) / 5
    let b := (-2 * z 0 - 3 * z 1 - z 2) / 5
    let g := (-3 * z 0 - 2 * z 1 - 4 * z 2) / 5
    let v := reactionVector source target
    let S := stoichiometricSpace source target
    have hv (e : Fin 4) : v e ∈ S := Submodule.subset_span (Set.mem_range_self e)
    have heq : z = a • v 0 + b • v 1 + g • v 2 := by
      funext i
      fin_cases i <;> norm_num [v, reactionVector, target, source, a, b, g] <;> linarith
    exact heq.symm ▸ S.add_mem (S.add_mem (S.smul_mem a (hv 0)) (S.smul_mem b (hv 1)))
      (S.smul_mem g (hv 2))

/-- The class is the entire relatively open simplex at the prescribed total. -/
theorem class_eq_simplex (c : Fin 4 → ℝ) :
    positiveStoichiometricClass source target c =
      {x | (∀ i, 0 < x i) ∧ (∑ i, x i) = ∑ i, c i} := by
  ext x
  simp only [positiveStoichiometricClass, Set.mem_ofPred_eq, mem_space_iff, Pi.sub_apply,
    Finset.sum_sub_distrib, sub_eq_zero]

/-- Choose the floor before the compact set, and the entry time before
the schedule and initial point. Rates have no instantaneous upper cap. -/
theorem cycle_permanence (c : Fin 4 → ℝ) (hc : ∀ i, 0 < c i)
    (U η : Fin 4 → ℝ) (τ : ℝ) (hη : ∀ e, 0 < η e)
    (hηU : ∀ e, η e ≤ U e) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Q : Set (Fin 4 → ℝ), IsCompact Q →
        Q ⊆ {x | (∀ i, 0 < x i) ∧ (∑ i, x i) = ∑ i, c i} →
        ∃ T : ℝ, 0 ≤ T ∧
          ∀ k : ℝ → Fin 4 → ℝ, (∀ᵐ t, 0 ≤ t → ∀ e, 0 ≤ k t e) →
            (∀ t, 0 ≤ t → ∀ e, (∫ r in t..t + τ, k r e) ∈ Icc (η e) (U e)) →
          ∀ x₀ ∈ Q, ∃ x : ℝ → Fin 4 → ℝ, x 0 = x₀ ∧
            (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
            (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
            (∀ t, 0 ≤ t → (∀ i, 0 < x t i) ∧ (∑ i, x t i) = ∑ i, c i) ∧
            (∀ t, T ≤ t → ∀ i, ε ≤ x t i) ∧
            (∀ y : ℝ → Fin 4 → ℝ, y 0 = x₀ →
              (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
              (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
              ∀ t, 0 ≤ t → y t = x t) := by
  have h := weaklyReversible_integrated_permanence source target return_paths
    c (fun _ => 1) hc (fun _ => zero_lt_one) (fun e => by simpa only [one_mul] using conserves_total e)
    U η τ hη hηU hτ
  rw [class_eq_simplex] at h
  obtain ⟨ε, hε, hQ⟩ := h
  refine ⟨ε, hε, ?_⟩
  intro Q hcompact hsub
  obtain ⟨T, hT, hsolve⟩ := hQ Q hcompact hsub
  refine ⟨T, hT, ?_⟩
  intro k hnonneg hwindow
  exact hsolve k ⟨hnonneg, fun t ht e => (hwindow t ht e).1,
    fun t ht e => (hwindow t ht e).2⟩

#print axioms weaklyReversible_integrated_permanence
#print axioms return_paths
#print axioms conserves_total
#print axioms mem_space_iff
#print axioms class_eq_simplex
#print axioms cycle_permanence

end IntermittentCycle
