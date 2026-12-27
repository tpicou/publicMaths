import Maths.Reaction.MeasurableBarrier

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators

noncomputable def massAction {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (k : Fin m → ℝ) (x : Fin d → ℝ) : Fin d → ℝ := fun i =>
  ∑ e, k e * (∏ j, x j ^ source e j) * ((target e i : ℝ)-(source e i : ℝ))

def InRateBox {m : ℕ} (lo hi k : Fin m → ℝ) : Prop := ∀ e, lo e ≤ k e ∧ k e ≤ hi e

/-- The sole rate-dependent domination inequality is uniform on a box. -/
theorem uniform_rate_gap {m : ℕ} (lo hi k : Fin m → ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hk : InRateBox lo hi k)
    (hgap : ∀ e, q*(∑ j, hi j) < lo e) : ∀ e, q*(∑ j, k j) < k e := by
  intro e
  have hs : (∑ j, k j) ≤ ∑ j, hi j := Finset.sum_le_sum (fun j _ => (hk j).2)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs hq) ((hgap e).trans_le (hk e).1)

/-- R4's critical mixing inequality: at a minimizing node, scalar nonnegative
mixing cannot decrease the active affine branch. -/
theorem mixing_inward {N : ℕ} (γ values : Fin N → ℝ) (j : Fin N)
    (hγ : ∀ i, 0 ≤ γ i) (hj : ∀ i, values j ≤ values i) :
    0 ≤ ∑ i, γ i*(values i-values j) := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hγ i) (sub_nonneg.mpr (hj i))

/-- Conditional measurable-rate permanence. Spatial certificate construction
is an explicit input. Neither existence of that certificate for every weakly
reversible network nor ODE existence is asserted by this theorem. There is
no continuity assumption on the rate schedule. -/
theorem measurable_rate_common_absorption {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ)
    (P : Set (Fin d → ℝ)) (C : CommonCertificate (Fin d → ℝ) P)
    (inward : ∀ n k, InRateBox lo hi k → ∀ z ∈ P, z ∈ (C.scale n).box → ∀ i,
      (C.scale n).linear i z+(C.scale n).offset i=(C.scale n).value z →
      0 ≤ (C.scale n).linear i (massAction source target k z) ∧
      ((C.scale n).value z < (C.scale n).ceiling →
        (C.scale n).gap ≤ (C.scale n).linear i (massAction source target k z)))
    (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ)
    (hk : ∀ᵐ t, 0 ≤ t → InRateBox lo hi (k t))
    (hclass : ∀ t, 0 ≤ t → x t ∈ P)
    (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → x t ∈ (C.scale 0).plateau := by
  apply C.eventually_common_plateau (hclass 0 le_rfl) hac hode
  intro n
  filter_upwards [hk] with t ht hpos hbox i hactive
  exact inward n (k t) (ht hpos) (x t) (hclass t hpos) hbox i hactive

/-- A single entry time for all a.e. box-valued rate schedules and all
initial points in a prescribed common scale. The time quantifier precedes
the rate schedule and trajectory quantifiers. -/
theorem measurable_rate_uniform_absorption {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (lo hi : Fin m → ℝ)
    (P Q : Set (Fin d → ℝ)) (C : CommonCertificate (Fin d → ℝ) P)
    (hQ : ∃ n, Q ⊆ (C.scale n).plateau)
    (inward : ∀ n k, InRateBox lo hi k → ∀ z ∈ P, z ∈ (C.scale n).box → ∀ i,
      (C.scale n).linear i z+(C.scale n).offset i=(C.scale n).value z →
      0 ≤ (C.scale n).linear i (massAction source target k z) ∧
      ((C.scale n).value z < (C.scale n).ceiling →
        (C.scale n).gap ≤ (C.scale n).linear i (massAction source target k z))) :
    ∃ T, 0 ≤ T ∧ ∀ (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ),
      x 0 ∈ Q →
      (∀ᵐ t, 0 ≤ t → InRateBox lo hi (k t)) →
      (∀ t, 0 ≤ t → x t ∈ P) →
      (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) →
      (∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t) →
      ∀ t, T ≤ t → x t ∈ (C.scale 0).plateau := by
  obtain ⟨T, hT, hall⟩ := C.uniform_absorption hQ
  refine ⟨T, hT, ?_⟩
  intro k x hx hk hclass hac hode
  apply hall x (fun t => massAction source target (k t) (x t)) hx hac hode
  intro n
  filter_upwards [hk] with t ht hpos hbox i hactive
  exact inward n (k t) (ht hpos) (x t) (hclass t hpos) hbox i hactive

/-- R6's completed-square identity, including all constants. -/
theorem cyclic_barrier_identity (m M T a b : ℝ) (hm : m ≠ 0) :
    m*b^2 + m*a*(T-a-b)-M*a*b-M*a^2 =
      m*T*a-(m+M+(m+M)^2/(4*m))*a^2 + m*(b-(m+M)*a/(2*m))^2 := by
  field_simp
  <;> ring

/-- R6: arbitrary instantaneous rates in the stated box obey a logistic
lower differential inequality. This is pointwise in the rates. -/
theorem cyclic_logistic_bound {m M T a b c k1 k2 k5 k6 : ℝ}
    (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hmass : a+b+c=T) (h1 : k1 ≤ M) (h2 : m ≤ k2)
    (h5 : m ≤ k5) (h6 : k6 ≤ M) :
    m*T*a-(m+M+(m+M)^2/(4*m))*a^2 ≤ -k1*a*b+k2*b^2+k5*c*a-k6*a^2 := by
  have h := cyclic_barrier_identity m M T a b (ne_of_gt hm)
  have hsq := mul_nonneg hm.le (sq_nonneg (b-(m+M)*a/(2*m)))
  have ha2 := sq_nonneg a
  have hb2 := sq_nonneg b
  have hab := mul_nonneg ha hb
  have hca := mul_nonneg hc ha
  have hk1 := mul_le_mul_of_nonneg_right h1 hab
  have hk2 := mul_le_mul_of_nonneg_right h2 hb2
  have hk5 := mul_le_mul_of_nonneg_right h5 hca
  have hk6 := mul_le_mul_of_nonneg_right h6 ha2
  have hmass' : m*a*c=m*a*(T-a-b) := by rw [show c=T-a-b by linarith]
  nlinarith

theorem cyclic_constants :
    (1/5+5+((1/5:ℝ)+5)^2/(4*(1/5)))=39 ∧
    ((1/5:ℝ)/39)=1/195 ∧ ((1/195:ℝ)/2)=1/390 := by norm_num

end Maths.Reaction
