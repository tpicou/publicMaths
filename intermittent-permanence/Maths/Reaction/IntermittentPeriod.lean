import Maths.Reaction.IntermittentClockData

/-!
A periodic rate with positive one-period integral supplies exactly the
same activity on every sliding window of that length. A trajectory that
returns to its initial state after a period repeats by forward uniqueness.
Both statements allow periodicity only almost everywhere on forward time.
-/

namespace Maths.Reaction

open Set Filter MeasureTheory
open scoped BigOperators

variable {d m : ℕ} {T : ℝ} {k : ℝ → Fin m → ℝ} {a : Fin m → ℝ}

/-- Translating by one period preserves the integral on every forward
interval. First extend integrability by one period at a time. -/
private theorem periodic_window_integral {f : ℝ → ℝ} (hT : 0 < T)
    (hp : ∀ᵐ t, 0 ≤ t → f (t + T) = f t)
    (hi : IntervalIntegrable f volume 0 T) {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in s..s+T, f t) = ∫ t in (0:ℝ)..T, f t := by
  have heq (b : ℝ) (hb : 0 ≤ b) :
      f =ᵐ[volume.restrict (uIoc 0 b)] (fun t => f (t + T)) := by
    rw [uIoc_of_le hb]
    filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    exact (ht hmem.1.le).symm
  have hshift (b : ℝ) (hb : 0 ≤ b) (h : IntervalIntegrable f volume 0 b) :
      IntervalIntegrable f volume T (b + T) := by
    have h' := h.congr_ae (heq b hb)
    simpa only [zero_add] using (IntervalIntegrable.comp_add_right_iff).mp h'
  have hn (n : ℕ) : IntervalIntegrable f volume 0 (n * T) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact hi.trans (hshift _ (by positivity) ih)
  obtain ⟨n, hns⟩ := exists_nat_ge (s / T)
  have h0s : IntervalIntegrable f volume 0 s := (hn n).mono_set (by
    rw [uIcc_of_le hs, uIcc_of_le (by positivity : 0 ≤ (n : ℝ) * T)]
    exact Icc_subset_Icc le_rfl ((div_le_iff₀ hT).mp hns))
  have hTs := hshift s hs h0s
  have hperiod := intervalIntegral.integral_congr_ae_restrict (heq s hs)
  rw [intervalIntegral.integral_comp_add_right, zero_add] at hperiod
  have h := intervalIntegral.integral_interval_sub_interval_comm hi
    (h0s.symm.trans (hi.trans hTs)) h0s
  rw [hperiod, sub_self] at h
  exact (sub_eq_zero.mp h).symm

/-- A positive value of the one-period integral already gives interval
integrability in Lean. No bound on the instantaneous rate is needed. -/
theorem periodic_activity_rates (hT : 0 < T)
    (hnn : ∀ᵐ t, 0 ≤ t → ∀ e, 0 ≤ k t e)
    (hper : ∀ᵐ t, 0 ≤ t → k (t + T) = k t)
    (ha : ∀ e, 0 < a e) (hint : ∀ e, (∫ t in (0:ℝ)..T, k t e) = a e) :
    ActivityRates a a T k := by
  have heq (s : ℝ) (hs : 0 ≤ s) (e : Fin m) : (∫ t in s..s+T, k t e) = a e := by
    have hi : IntervalIntegrable (fun t => k t e) volume 0 T :=
      intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hint]; exact (ha e).ne')
    refine (periodic_window_integral hT ?_ hi hs).trans (hint e)
    filter_upwards [hper] with t ht ht0
    exact congrFun (ht ht0) e
  exact ⟨hnn, fun s hs e => (heq s hs e).ge, fun s hs e => (heq s hs e).le⟩

/-- Adding `δ` in the activity clock adds the original clock speed times
`δ` to each rate. The same window bounds work for the whole unit interval
of perturbation parameters. -/
theorem periodic_activity_perturb (hT : 0 < T)
    (hnn : ∀ᵐ t, 0 ≤ t → ∀ e, 0 ≤ k t e)
    (hper : ∀ᵐ t, 0 ≤ t → k (t + T) = k t)
    (ha : ∀ e, 0 < a e) (hint : ∀ e, (∫ t in (0:ℝ)..T, k t e) = a e)
    {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    ActivityRates (fun e => a e + (T + ∑ f, a f)) a T
      (fun t e => k t e + (1 + ∑ f, k t f) * δ) ∧
      (∀ᵐ t, 0 ≤ t → (fun e => k (t + T) e + (1 + ∑ f, k (t + T) f) * δ) =
        (fun e => k t e + (1 + ∑ f, k t f) * δ)) := by
  let g (t : ℝ) (e : Fin m) := k t e + (1 + ∑ f, k t f) * δ
  have hp : ∀ᵐ t, 0 ≤ t → g (t + T) = g t := by
    filter_upwards [hper] with t ht ht0
    unfold g
    rw [ht ht0]
  have hg : ∀ᵐ t, 0 ≤ t → ∀ e, 0 ≤ g t e := by
    filter_upwards [hnn] with t ht ht0 e
    exact add_nonneg (ht ht0 e) (mul_nonneg
      (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => ht ht0 j)) hδ.1)
  let W := T + ∑ f, a f
  have hW : 0 ≤ W := add_nonneg hT.le (Finset.sum_nonneg fun j _ => (ha j).le)
  have hi (e : Fin m) : IntervalIntegrable (fun t => k t e) volume 0 T :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hint]; exact (ha e).ne')
  have hsum : IntervalIntegrable (fun t => ∑ f, k t f) volume 0 T := by
    convert! IntervalIntegrable.sum Finset.univ (f := fun f t => k t f)
      (fun e _ => hi e) using 1
    funext t
    rw [Finset.sum_apply]
  have hint' (e : Fin m) : (∫ t in (0:ℝ)..T, g t e) = a e + W * δ := by
    unfold g W
    rw [intervalIntegral.integral_add (hi e) ((intervalIntegrable_const.add hsum).mul_const δ),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add intervalIntegrable_const hsum,
      intervalIntegral.integral_finsetSum (f := fun f t => k t f) (fun j _ => hi j)]
    simp only [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hle (e : Fin m) : a e ≤ a e + W * δ := le_add_of_nonneg_right (mul_nonneg hW hδ.1)
  have hk := periodic_activity_rates hT hg hp (fun e => (ha e).trans_le (hle e)) hint'
  exact ⟨⟨hg, fun t ht e => (hle e).trans (hk.lower t ht e), fun t ht e =>
    (hk.upper t ht e).trans (add_le_add le_rfl (mul_le_of_le_one_right hW hδ.2))⟩, hp⟩

/-- Translate a disjoint interval family without changing its total length. -/
private theorem periodic_ac_shift {x : ℝ → Fin d → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hx : AbsolutelyContinuousOnInterval x (s + T) (t + T)) :
    AbsolutelyContinuousOnInterval (fun r => x (r + T)) s t := by
  have hmap : MapsTo (fun r => r + T) (uIcc s t) (uIcc (s + T) (t + T)) := by
    rw [uIcc_of_le hst, uIcc_of_le (add_le_add_left hst T)]
    exact fun _ h => ⟨add_le_add_left h.1 T, add_le_add_left h.2 T⟩
  let u := OrderIso.addRight T
  have hI (a b : ℝ) : u '' uIoc a b = uIoc (a + T) (b + T) := by
    rw [uIoc, u.image_Ioc, u.monotone.map_min, u.monotone.map_max]
    rfl
  rw [absolutelyContinuousOnInterval_iff] at hx ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hx ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨n, I⟩ ⟨hm, hd⟩ hlen
  let J (i : ℕ) := ((I i).1 + T, (I i).2 + T)
  refine h (n, J) ⟨fun i hi => ⟨hmap (hm i hi).1, hmap (hm i hi).2⟩, ?_⟩ ?_
  · intro i hi j hj hij
    have hdis := Set.disjoint_image_of_injective u.injective (hd hi hj hij)
    rw [hI, hI] at hdis
    exact hdis
  · simpa only [J, dist_add_right] using hlen

/-- An a.e. periodic schedule and return at time `T` make the shifted
trajectory a second solution from the same point. -/
theorem periodic_solution_of_return (source target : Fin m → Fin d → ℕ)
    {x : ℝ → Fin d → ℝ} {x₀ : Fin d → ℝ} (hT : 0 < T)
    (hper : ∀ᵐ t, 0 ≤ t → k (t + T) = k t)
    (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, 0 ≤ t → HasDerivAt x (massAction source target (k t) (x t)) t)
    (huniq : ∀ y : ℝ → Fin d → ℝ, y 0 = x₀ →
      (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval y a b) →
      (∀ᵐ t, 0 ≤ t → HasDerivAt y (massAction source target (k t) (y t)) t) →
      ∀ t, 0 ≤ t → y t = x t)
    (hreturn : x T = x₀) :
    ∀ t, 0 ≤ t → x (t + T) = x t := by
  apply huniq (fun t => x (t + T)) (by simpa using hreturn)
  · intro a b ha hab
    exact periodic_ac_shift hab (hac _ _ (add_nonneg ha hT.le) (add_le_add_left hab T))
  · filter_upwards [hper, (measurePreserving_add_right volume T).quasiMeasurePreserving.ae hode]
      with t ht hs ht0
    have hd := hs (add_nonneg ht0 hT.le)
    rw [ht ht0] at hd
    have hu : HasDerivAt (fun s => s + T) 1 t := (hasDerivAt_id' t).add_const T
    simpa only [Function.comp_def, one_smul] using hd.scomp t hu

end Maths.Reaction
