import Maths.Reaction.RateBox
import Maths.Reaction.Conservation
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

namespace Maths.Reaction

open Set
open scoped BigOperators

/-- A rate-box vertex chooses one endpoint independently for each reaction. -/
def rateVertex {m : ℕ} (lo hi : Fin m → ℝ) (s : Fin m → Bool) : Fin m → ℝ :=
  fun e => if s e then hi e else lo e

theorem rateVertex_mem {m : ℕ} (lo hi : Fin m → ℝ)
    (hbox : ∀ e, lo e ≤ hi e) (s : Fin m → Bool) :
    InRateBox lo hi (rateVertex lo hi s) := by
  intro e
  simp only [rateVertex]
  split <;> exact ⟨by first | exact hbox e | rfl, by first | exact hbox e | rfl⟩

/-- The minimizing corner may depend on the coefficients, hence on the
state and active slope; all corners together give an exact finite test. -/
theorem linear_lower_bound_iff_vertices {m : ℕ} (lo hi c : Fin m → ℝ)
    (hbox : ∀ e, lo e ≤ hi e) (δ : ℝ) :
    (∀ k, InRateBox lo hi k → δ ≤ ∑ e, k e * c e) ↔
      (∀ s : Fin m → Bool, δ ≤ ∑ e, rateVertex lo hi s e * c e) := by
  classical
  constructor
  · intro h s
    exact h _ (rateVertex_mem lo hi hbox s)
  · intro h k hk
    let s : Fin m → Bool := fun e => decide (c e < 0)
    apply (h s).trans
    apply Finset.sum_le_sum
    intro e _
    by_cases hc : c e < 0
    · simp only [rateVertex, s, hc, decide_true, ite_true]
      exact mul_le_mul_of_nonpos_right (hk e).2 hc.le
    · simp only [rateVertex, s, hc, decide_false, Bool.false_eq_true, ite_false]
      exact mul_le_mul_of_nonneg_right (hk e).1 (le_of_not_gt hc)

theorem linear_massAction_rates {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (L : (Fin d → ℝ) →L[ℝ] ℝ) (k : Fin m → ℝ) (x : Fin d → ℝ) :
    L (massAction source target k x) =
      ∑ e, k e * ((∏ j, x j ^ source e j) * L (reactionVector source target e)) := by
  rw [massAction_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [map_smul, smul_eq_mul]
  ring

/-- Exactly 2^m corner inequalities suffice at each state and slope.
There is no discretization or interpolation error in the rate variables. -/
theorem massAction_lower_bound_iff_vertices {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ)
    (hbox : ∀ e, lo e ≤ hi e) (L : (Fin d → ℝ) →L[ℝ] ℝ)
    (x : Fin d → ℝ) (δ : ℝ) :
    (∀ k, InRateBox lo hi k → δ ≤ L (massAction source target k x)) ↔
      (∀ s : Fin m → Bool, δ ≤ L (massAction source target (rateVertex lo hi s) x)) := by
  simp only [linear_massAction_rates]
  exact linear_lower_bound_iff_vertices lo hi _ hbox δ

/-- A strict spatial sign on a compact state/rate set supplies one positive
drift gap. Compactness, not time continuity of the rates, does the work. -/
theorem uniform_gap_on_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (g : X → ℝ)
    (hg : ContinuousOn g K) (hpos : ∀ x ∈ K, 0 < g x) :
    ∃ δ, 0 < δ ∧ ∀ x ∈ K, δ ≤ g x :=
  hK.exists_forall_le' hg hpos

theorem continuous_massAction {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (k : Fin m → ℝ) : Continuous (massAction source target k) := by
  unfold massAction
  fun_prop

/-- Strict positivity on the compact active sets, at every rate-box
vertex, supplies one gap shared by every eligible branch, state, and rate.
Empty active sets and even an empty family of eligible branches are allowed. -/
theorem uniform_massAction_gap_of_vertices {d m n : ℕ}
    (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ)
    (hbox : ∀ e, lo e ≤ hi e)
    (L : Fin n → (Fin d → ℝ) →L[ℝ] ℝ) (K : Fin n → Set (Fin d → ℝ))
    (hK : ∀ i, IsCompact (K i))
    (hpos : ∀ i z, z ∈ K i → ∀ s : Fin m → Bool,
      0 < L i (massAction source target (rateVertex lo hi s) z)) :
    ∃ δ, 0 < δ ∧ ∀ i z, z ∈ K i → ∀ k, InRateBox lo hi k →
      δ ≤ L i (massAction source target k z) := by
  let g : (Fin n × (Fin m → Bool)) → (Fin d → ℝ) → ℝ :=
    fun p z => L p.1 (massAction source target (rateVertex lo hi p.2) z)
  let V : Set ℝ := ⋃ p, g p '' K p.1
  have hg : ∀ p, Continuous (g p) := fun p =>
    (L p.1).continuous.comp (continuous_massAction source target _)
  have hV : IsCompact V := isCompact_iUnion (fun p => (hK p.1).image (hg p))
  have hVp : ∀ y ∈ V, 0 < y := by
    intro y hy
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.mp hy
    exact hpos p.1 z hz p.2
  obtain ⟨δ, hδ, hlow⟩ := uniform_gap_on_compact hV id continuous_id.continuousOn hVp
  refine ⟨δ, hδ, ?_⟩
  intro i z hz
  apply (massAction_lower_bound_iff_vertices source target lo hi hbox (L i) z δ).mpr
  intro s
  exact hlow _ (mem_iUnion.mpr ⟨(i,s), z, hz, rfl⟩)

end Maths.Reaction
