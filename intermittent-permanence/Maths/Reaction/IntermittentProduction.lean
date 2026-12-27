import Maths.Reaction.IntermittentData
import Maths.Reaction.IntermittentFactor
import Maths.Reaction.MassActionPositivity

/-!
Uniform retention and production bounds for a trajectory in a bounded
positive class. A single loss constant controls every admissible schedule.
Keeping one production term then brings the integral lower bound into play.
-/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators Topology

variable {d m : ℕ}

private theorem window_loss_constant (source : Fin m → Fin d → ℕ) (M : Fin m → ℝ)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, InRateBox 0 M k → (∀ i, 0 < x i) →
      (∀ i, x i ≤ B) → ∀ i, lossCoefficient source k x i ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := fun _ => B)
    ).exists_bound_of_continuousOn (continuous_lossCoefficient source M).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (hC 0 ⟨le_rfl, fun _ => zero_le_one.trans hB⟩)
  refine ⟨C, hC0, ?_⟩
  intro k x hk hx hb i
  have hx0 : ∀ j, 0 ≤ x j := fun j => (hx j).le
  have hl : lossCoefficient source k x i ≤ lossCoefficient source M x i := by
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hk e).2 (Nat.cast_nonneg _))
      (monomialTail_nonneg _ _ hx0)
  exact hl.trans ((le_abs_self _).trans ((norm_le_pi_norm _ i).trans (hC x ⟨hx0, hb⟩)))

private theorem window_rate_integrable {M η : Fin m → ℝ} {τ : ℝ}
    {k : ℝ → Fin m → ℝ} (hk : WindowRates M η τ k) (hM : ∀ e, 0 < M e)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (e : Fin m) :
    IntervalIntegrable (fun r => k r e) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  apply IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    ((continuous_apply e).comp_aestronglyMeasurable hk.meas.restrict) ‖M e‖
  filter_upwards [ae_restrict_of_ae hk.box, ae_restrict_mem measurableSet_Icc] with r hr hr'
  have he := hr (hs.trans hr'.1) e
  simpa only [Real.norm_eq_abs, abs_of_pos (hM e), abs_of_nonneg (show 0 ≤ k r e from he.1)]
    using he.2

/-- Integrate any nonnegative portion of the total production in one
coordinate. The zero portion gives the retention estimate. -/
private theorem window_forcing_bound {source target : Fin m → Fin d → ℕ}
    {B C H : ℝ} {k : ℝ → Fin m → ℝ} {x : ℝ → Fin d → ℝ}
    (hx : WindowPath source target B k x) (hC : 0 ≤ C)
    (hloss : ∀ᵐ r, 0 ≤ r → ∀ i, lossCoefficient source (k r) (x r) i ≤ C)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ s + H) (i : Fin d)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume s t)
    (hbound : ∀ᵐ r, r ∈ Icc s t → 0 ≤ f r ∧ f r ≤
      ∑ e, k r e * (∏ j, x r j ^ source e j) * (target e i : ℝ)) :
    x s i + (∫ r in s..t, f r) ≤ Real.exp (C*H) * x t i := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hAC : AbsolutelyContinuousOnInterval (fun r => x r i) s t :=
    L.lipschitzWith.comp_absolutelyContinuousOnInterval (hx.ac s t hs hst)
  have hode : ∀ᵐ r, r ∈ Icc s t →
      HasDerivAt (fun u => x u i) (massAction source target (k r) (x r) i) r := by
    filter_upwards [hx.ode] with r hr hr'
    exact L.hasFDerivAt.comp_hasDerivAt r (hr (hs.trans hr'.1))
  refine (intermittent_exp_comparison (C := C) hst hAC hode hf ?_).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith : t - s ≤ H) hC)) (hx.pos t (hs.trans hst) i).le)
  filter_upwards [hloss, hbound] with r hl hb hr
  obtain ⟨hf0, hfp⟩ := hb hr
  have hr0 := hs.trans hr.1
  have he := Real.one_le_exp (mul_nonneg hC (sub_nonneg.mpr hr.1))
  refine (le_mul_of_one_le_left hf0 he).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [massAction_production_loss]
  have h := mul_le_mul_of_nonneg_left (hl hr0 i) (hx.pos r hr0 i).le
  linarith only [h, hfp]

private theorem window_inflow_nonneg (source target : Fin m → Fin d → ℕ)
    {M k : Fin m → ℝ} {x : Fin d → ℝ} (hk : InRateBox 0 M k) (hx : ∀ j, 0 < x j)
    (i : Fin d) (e : Fin m) :
    0 ≤ k e * (∏ j, x j ^ source e j) * (target e i : ℝ) :=
  mul_nonneg (mul_nonneg (hk e).1
    (Finset.prod_nonneg (fun j _ => pow_nonneg (hx j).le _))) (Nat.cast_nonneg _)

/-- One common constant works for all schedules and trajectories. Each
input retains a bounded fraction of its initial value while a full window
supplies the required integral of the producing reaction's rate. -/
theorem window_production (source target : Fin m → Fin d → ℕ)
    (M η : Fin m → ℝ) (τ B : ℝ) (hM : ∀ e, 0 < M e) (hη : ∀ e, 0 < η e)
    (hτ : 0 < τ) (hB : 1 ≤ B) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (k : ℝ → Fin m → ℝ) (x : ℝ → Fin d → ℝ),
      WindowRates M η τ k → WindowPath source target B k x →
        Retains x τ G ∧ Produces source target x τ G := by
  obtain ⟨C, hC, hl⟩ := window_loss_constant source M hB
  let H := ((d : ℝ) + 1) * τ
  have hH : τ ≤ H := le_mul_of_one_le_left hτ.le (by simp)
  let A := Real.exp (C * H)
  have hA : 1 ≤ A := Real.one_le_exp (mul_nonneg hC (hτ.le.trans hH))
  have hA0 : 0 < A := Real.exp_pos _
  let W (e : Fin m) := ∏ j, A ^ source e j
  have hW (e : Fin m) : 0 < W e := Finset.prod_pos (fun _ _ => pow_pos hA0 _)
  let K (e : Fin m) := A * W e / η e
  have hK (e : Fin m) : 0 < K e := div_pos (mul_pos hA0 (hW e)) (hη e)
  let G := max A (∑ e, K e)
  have hAG : A ≤ G := le_max_left _ _
  have hKG (e : Fin m) : K e ≤ G :=
    (Finset.single_le_sum (fun f _ => (hK f).le) (Finset.mem_univ e)).trans (le_max_right _ _)
  refine ⟨G, hA.trans hAG, ?_⟩
  intro k x hk hx
  have hloss : ∀ᵐ r, 0 ≤ r → ∀ i, lossCoefficient source (k r) (x r) i ≤ C := by
    filter_upwards [hk.box] with r hr hr0
    exact hl _ _ (hr hr0) (hx.pos r hr0) (hx.bound r hr0)
  have hret : Retains x τ A := by
    intro s t hs hst ht i
    have h := window_forcing_bound hx hC hloss hs hst ht i
      (f := fun _ => 0) intervalIntegrable_const (by
        filter_upwards [hk.box] with r hr hr'
        have hr0 := hs.trans hr'.1
        exact ⟨le_rfl, Finset.sum_nonneg (fun e _ => window_inflow_nonneg source target
          (hr hr0) (hx.pos r hr0) i e)⟩)
    simpa [A, H] using h
  constructor
  · intro s t hs hst ht i
    exact (hret s t hs hst ht i).trans
      (mul_le_mul_of_nonneg_right hAG (hx.pos t (hs.trans hst) i).le)
  intro s hs e i hprod
  have hst := le_add_of_nonneg_right (a := s) hτ.le
  have ht := add_le_add_right hH s
  let P := ∏ j, x s j ^ source e j
  have hP : 0 < P := Finset.prod_pos (fun j _ => pow_pos (hx.pos s hs j) _)
  have hρ := div_pos hP (hW e)
  have hsrc (r : ℝ) (hr : r ∈ Icc s (s + τ)) :
      P / W e ≤ ∏ j, x r j ^ source e j := by
    rw [div_le_iff₀' (hW e)]
    unfold W
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hx.pos s hs j).le _) ?_
    intro j _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hx.pos s hs j).le (hret s r hs hr.1 (hr.2.trans ht) j) _
  have hforce := window_forcing_bound hx hC hloss hs hst ht i
    ((window_rate_integrable hk hM hs hst e).mul_const (P / W e)) (by
      filter_upwards [hk.box] with r hr hr'
      have hr0 := hs.trans hr'.1
      have hk0 : 0 ≤ k r e := (hr hr0 e).1
      have htarget : (1 : ℝ) ≤ target e i := by
        exact_mod_cast Nat.one_le_of_lt hprod
      refine ⟨mul_nonneg hk0 hρ.le, ?_⟩
      refine le_trans ?_ (Finset.single_le_sum (fun j _ =>
        window_inflow_nonneg source target (hr hr0) (hx.pos r hr0) i j) (Finset.mem_univ e))
      exact mul_le_mul_of_nonneg_left (hsrc r hr') hk0 |>.trans
        (le_mul_of_one_le_right (mul_nonneg hk0 (hρ.le.trans (hsrc r hr'))) htarget))
  rw [intervalIntegral.integral_mul_const] at hforce
  have hbound : η e * (P / W e) ≤ A * x (s + τ) i :=
    (mul_le_mul_of_nonneg_right (hk.lower s hs e) hρ.le).trans
      ((le_add_of_nonneg_left (hx.pos s hs i).le).trans hforce)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hKG e)
    (hx.pos _ (hs.trans hst) i).le)
  change P ≤ (A * W e / η e) * x (s + τ) i
  rw [div_mul_eq_mul_div, le_div_iff₀ (hη e)]
  calc
    P * η e = (η e * (P / W e)) * W e := by
      rw [mul_assoc, div_mul_cancel₀ _ (hW e).ne', mul_comm]
    _ ≤ (A * x (s + τ) i) * W e := mul_le_mul_of_nonneg_right hbound (hW e).le
    _ = A * W e * x (s + τ) i := by ring

end Maths.Reaction
