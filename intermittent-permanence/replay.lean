import Maths.Reaction.IntermittentPeriodic
import Maths.Reaction.IntermittentSwitch
import Maths.Reaction.IntermittentEntry
import Maths.Reaction.IntermittentPulses
import Maths.Reaction.IntermittentSparse
import Maths.Reaction.IntermittentShortPulses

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

namespace IntermittentFork

/-! Two irreversible reactions, 2A → A+B ← 2B. Every nonhorizontal
direction has one rising and one falling arrow. Neither has a return path. -/

def source : Fin 2 → Fin 2 → ℕ := ![![2, 0], ![0, 2]]
def target : Fin 2 → Fin 2 → ℕ := fun _ => ![1, 1]

theorem no_return : ¬ WeaklyReversible source target := by
  intro hw
  obtain ⟨_, _, _, _, ht⟩ := Relation.TransGen.tail'_iff.mp (hw 0)
  have h := congrFun ht 0
  norm_num [target, source] at h

theorem endotactic : Endotactic source target := by
  intro r e he
  fin_cases e
  · refine ⟨1, ?_, ?_⟩ <;>
      norm_num [complexLevel, OAI.Problem326.dot, source, target, Fin.sum_univ_succ] at he ⊢ <;>
      linarith
  · refine ⟨0, ?_, ?_⟩ <;>
      norm_num [complexLevel, OAI.Problem326.dot, source, target, Fin.sum_univ_succ] at he ⊢ <;>
      linarith

theorem conserves (e : Fin 2) :
    (∑ i, (1 : ℝ) * reactionVector source target e i) = 0 := by
  fin_cases e <;> norm_num [reactionVector, target, source, Fin.sum_univ_succ]

theorem periodic (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i)
    (k : ℝ → Fin 2 → ℝ) (T : ℝ) (hT : 0 < T)
    (hnn : ∀ᵐ t, 0 ≤ t → ∀ e, 0 ≤ k t e)
    (hper : ∀ᵐ t, 0 ≤ t → k (t + T) = k t)
    (hpos : ∀ e, 0 < ∫ t in (0:ℝ)..T, k t e) :
    ∃ x : ℝ → Fin 2 → ℝ,
      (∀ s t, 0 ≤ s → s ≤ t → AbsolutelyContinuousOnInterval x s t) ∧
      (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) ∧
      (∀ t, 0 ≤ t → x t ∈ positiveStoichiometricClass source target c) ∧
      (∀ t, 0 ≤ t → x (t + T) = x t) :=
  endotactic_periodic_solution source target endotactic c (fun _ => 1) hc
    (fun _ => zero_lt_one) conserves k T hT hnn hper hpos

#print axioms no_return
#print axioms endotactic
#print axioms periodic

end IntermittentFork

namespace IntermittentCycle

/-! A single preliminary window does not suffice. Work with positive
trajectories throughout. Before the last slot, C+D can grow only
proportionally to itself. During the last slot D cannot increase. -/

private theorem upper_growth {k : ℝ → Fin 4 → ℝ} {x : ℝ → Fin 4 → ℝ}
    (hx : WindowPath source target 1 k x)
    (A : (Fin 4 → ℝ) →L[ℝ] ℝ) {a b K : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Ico a b, A (massAction source target (k t) (x t)) ≤ K * A (x t)) :
    A (x b) ≤ Real.exp (K * (b-a)) * A (x a) := by
  have hac : AbsolutelyContinuousOnInterval (fun t => A (x t)) a b :=
    A.lipschitzWith.comp_absolutelyContinuousOnInterval (hx.ac _ _ ha hab)
  have h := intermittent_exp_comparison (a := a) (b := b) (C := -K)
    (x := fun t => -A (x t)) (v := fun t => -A (massAction source target (k t) (x t)))
    (f := fun _ => 0) hab hac.neg
    (by
      filter_upwards [hx.ode] with t ht hmem
      exact (A.hasFDerivAt.comp_hasDerivAt t (ht (ha.trans hmem.1))).neg)
    intervalIntegrable_const
    (by
      filter_upwards [(volume : Measure ℝ).ae_ne b] with t ht hmem
      apply mul_nonneg (Real.exp_pos _).le
      rw [neg_mul_neg, ← sub_eq_add_neg]
      exact sub_nonneg.mpr (hf t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩))
  simp only [intervalIntegral.integral_zero, add_zero, neg_mul, Real.exp_neg, mul_neg,
    neg_le_neg_iff] at h
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp h

private theorem first_period {k : ℝ → Fin 4 → ℝ} {x : ℝ → Fin 4 → ℝ}
    (hx : WindowPath source target 1 k x) (hk : ∀ t, InRateBox 0 1 (k t))
    (h0 : ∀ t ∈ Ico (0:ℝ) (3/4), k t 0 = 0)
    (h12 : ∀ t ∈ Ico (3/4:ℝ) 1, k t 1 = 0 ∧ k t 2 = 0) :
    x 1 3 ≤ Real.exp (2*(3/4)) * (x 0 2 + x 0 3) := by
  let coord (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hCD := upper_growth hx (coord 2 + coord 3)
    (K := 2) (a := 0) (b := 3/4) le_rfl (by norm_num) (by
      intro t ht
      have hp := hx.pos t ht.1
      have hB := hx.bound t ht.1
      have hk1 : k t 1 * (x t 1 ^ 2 * x t 2) ≤ x t 2 := by
        have hsq := pow_le_one₀ (hp 1).le (hB 1) (n := 2)
        exact (mul_le_of_le_one_left (by have := hp 2; positivity) (hk t 1).2).trans
          (mul_le_of_le_one_left (hp 2).le hsq)
      have h2 : 0 ≤ k t 2 * (x t 2 ^ 2 * x t 3) :=
        mul_nonneg (hk t 2).1 (mul_nonneg (sq_nonneg _) (hp 3).le)
      have h3 : 0 ≤ k t 3 * (x t 0 * x t 3 ^ 2) :=
        mul_nonneg (hk t 3).1 (mul_nonneg (hp 0).le (sq_nonneg _))
      change massAction source target (k t) (x t) 2 + massAction source target (k t) (x t) 3 ≤ 2 * (x t 2 + x t 3)
      norm_num [massAction, source, target, Fin.sum_univ_four, Fin.prod_univ_four, h0 t ht]
      linarith only [hp 3, hk1, h2, h3])
  have hD := upper_growth hx (coord 3)
    (K := 0) (a := 3/4) (b := 1) (by norm_num) (by norm_num) (by
      intro t ht
      have hp := hx.pos t (by linarith [ht.1])
      have h3 : 0 ≤ k t 3 * (x t 0 * x t 3 ^ 2) :=
        mul_nonneg (hk t 3).1 (mul_nonneg (hp 0).le (sq_nonneg _))
      change massAction source target (k t) (x t) 3 ≤ 0 * x t 3
      norm_num [massAction, source, target, Fin.sum_univ_four, Fin.prod_univ_four,
        (h12 t ht).1, (h12 t ht).2]
      linarith only [h3])
  change x 1 3 ≤ Real.exp (0 * (1 - 3/4)) * x (3/4) 3 at hD
  change x (3/4) 2 + x (3/4) 3 ≤ Real.exp (2 * (3/4 - 0)) * (x 0 2 + x 0 3) at hCD
  simp at hD hCD
  exact hD.trans ((le_add_of_nonneg_left (hx.pos (3/4) (by norm_num) 2).le).trans hCD)

/-- Uniform production in the first two periods. The initial sizes
of C and D do not enter this lower bound. -/
private theorem second_period {x : ℝ → Fin 4 → ℝ}
    {G : ℝ} (hG : 0 < G)
    (hr : Retains x 1 G) (hp : Produces source target x 1 G)
    (hA : 1/4 ≤ x 0 0) (hB : 1/4 ≤ x 0 1) :
    ((1/4/G)^2 * ((1/4)^2 * (1/4) / G)) / G ≤ x 2 3 := by
  have hB1 : 1/4/G ≤ x 1 1 :=
    (div_le_iff₀' hG).mpr (hB.trans (hr 0 1 le_rfl zero_le_one (by norm_num) 1))
  have hC := hp 0 le_rfl 0 2 (by decide)
  have hD := hp 1 zero_le_one 1 3 (by decide)
  norm_num [source, Fin.prod_univ_four] at hC hD
  have hC1 : (1/4)^2 * (1/4) / G ≤ x 1 2 :=
    (div_le_iff₀' hG).mpr ((mul_le_mul (pow_le_pow_left₀ (by norm_num) hA 2) hB
      (by norm_num) (sq_nonneg _)).trans hC)
  exact (div_le_iff₀' hG).mpr ((mul_le_mul (pow_le_pow_left₀ (by positivity) hB1 2)
    hC1 (by positivity) (sq_nonneg _)).trans hD)

/-- The same unit-periodic rates work for every proposed comparison
constant. All starts are strictly positive and have total mass one. -/
theorem one_window_fails (R : ℝ) (hR : 0 < R) :
    ∃ x : ℝ → Fin 4 → ℝ, WindowPath source target 1 reversePulses x ∧
      (∀ t, 0 ≤ t → (∑ i, x t i) = 1) ∧ R * x 1 3 < x 2 3 := by
  obtain ⟨G, hG1, hp⟩ := window_production source target 1 (fun _ => 1/4) 1 1
    (fun _ => zero_lt_one) (by intro; norm_num) zero_lt_one le_rfl
  have hG := zero_lt_one.trans_le hG1
  let L := ((1/4/G)^2 * ((1/4)^2 * (1/4) / G)) / G
  let E := Real.exp (2 * (3/4))
  have hL : 0 < L := by unfold L; positivity
  have hE : 0 < E := Real.exp_pos _
  obtain ⟨r, hr, hr'⟩ := exists_between (show (0:ℝ) < min (1/4) (L / (2 * R * E)) from
    lt_min (by norm_num) (by positivity))
  obtain ⟨hr4, hrL⟩ := lt_min_iff.mp hr'
  let c : Fin 4 → ℝ := ![1/2-r, 1/2-r, r, r]
  have hc : ∀ i, 0 < c i := by intro i; fin_cases i <;> norm_num [c] <;> linarith
  have hmass : (∑ i, c i) = 1 := by simp [c, Fin.sum_univ_four]; ring
  obtain ⟨_, _, hq⟩ := cycle_permanence c hc (fun _ => 1/4) (fun _ => 1/4) 1
    (by intro; norm_num) (fun _ => le_rfl) zero_lt_one
  obtain ⟨_, _, hsolve⟩ := hq {c} isCompact_singleton (singleton_subset_iff.mpr ⟨hc, rfl⟩)
  obtain ⟨x, hx0, hac, hode, hclass, _, _⟩ := hsolve reversePulses
    (Eventually.of_forall (fun t _ i => (reversePulses_box t i).1))
    (fun t _ i => by rw [reversePulses_sliding]; exact ⟨le_rfl, le_rfl⟩) c rfl
  have htotal : ∀ t, 0 ≤ t → (∑ i, x t i) = 1 :=
    fun t ht => (hclass t ht).2.trans hmass
  have hx : WindowPath source target 1 reversePulses x := by
    refine ⟨hac, hode, fun t ht => (hclass t ht).1, fun t ht i => ?_⟩
    exact (Finset.single_le_sum (f := x t) (fun j _ => ((hclass t ht).1 j).le)
      (Finset.mem_univ i)).trans_eq (htotal t ht)
  refine ⟨x, hx, htotal, ?_⟩
  have hfirst := first_period hx reversePulses_box
    (by
      intro t ht
      have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      norm_num [reversePulses, Int.fract_eq_self.mpr ht', not_le.mpr ht.2])
    (by
      intro t ht
      have ht' : t ∈ Ico (0:ℝ) 1 := ⟨le_trans (by norm_num) ht.1, ht.2⟩
      constructor <;> unfold reversePulses <;> rw [ite_eq_right] <;>
        norm_num [Int.fract_eq_self.mpr ht', Set.mem_Ico] <;> intro <;> linarith [ht.1])
  rw [hx0] at hfirst
  change x 1 3 ≤ E * (r + r) at hfirst
  obtain ⟨hret, hprod⟩ := hp _ _ reversePulses_window hx
  have hsecond : L ≤ x 2 3 := second_period hG hret hprod
    (by rw [hx0]; change 1/4 ≤ 1/2-r; linarith)
    (by rw [hx0]; change 1/4 ≤ 1/2-r; linarith)
  apply lt_of_lt_of_le _ hsecond
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hfirst hR.le)
  linarith only [(lt_div_iff₀ (show 0 < 2 * R * E by positivity)).mp hrL]

#print axioms reversePulses_sliding
#print axioms one_window_fails

end IntermittentCycle

#print axioms IntermittentSwitch.day_ac
#print axioms IntermittentSwitch.day_ode
#print axioms IntermittentSwitch.leaves_compact
#print axioms IntermittentSwitch.actual_to_frozen_flux
#print axioms IntermittentEntry.arbitrarily_late_entry
#print axioms IntermittentEntry.no_uniform_entry
#print axioms shortPulses_activity
#print axioms shortPulses_volume
#print axioms squarePulses_positive_volume
#print axioms squarePulses_no_floor
#print axioms equal_rates_constant
