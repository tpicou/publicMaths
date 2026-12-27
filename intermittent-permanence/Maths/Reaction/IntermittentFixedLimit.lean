import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

namespace Maths.Reaction

open Set

/-- The parameters admitting a fixed point in a common compact set form
a closed set, since they are the projection of a compact set of pairs. -/
theorem fixed_point_at_zero {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    (hc : ContinuousOn (fun p : ℝ × (Fin d → ℝ) => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ K))
    (h : ∀ a ∈ Ioc (0 : ℝ) 1, ∃ z ∈ K, F a z = z) :
    ∃ z ∈ K, F 0 z = z := by
  let S := {p ∈ Icc (0 : ℝ) 1 ×ˢ K | F p.1 p.2 = p.2}
  have hprod : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have hS : IsCompact S := hprod.of_isClosed_subset
    (hprod.isClosed.isClosed_eq hc continuous_snd.continuousOn) (fun _ hp => hp.1)
  have hsub : Ioc (0 : ℝ) 1 ⊆ Prod.fst '' S := by
    intro a ha
    obtain ⟨z, hz, heq⟩ := h a ha
    exact ⟨(a, z), ⟨⟨Ioc_subset_Icc_self ha, hz⟩, heq⟩, rfl⟩
  have hlim := closure_minimal hsub (hS.image continuous_fst).isClosed
  rw [closure_Ioc zero_ne_one] at hlim
  obtain ⟨⟨a, z⟩, hp, ha⟩ := hlim (left_mem_Icc.mpr zero_le_one)
  change a = 0 at ha
  subst a
  exact ⟨z, hp.1.2, hp.2⟩

end Maths.Reaction
