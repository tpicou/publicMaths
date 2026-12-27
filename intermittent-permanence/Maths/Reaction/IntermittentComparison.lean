import Maths.Reaction.IntermittentData

/-!
Finite comparison for intermittent production. At each successive window
endpoint, choose a largest coordinate among the species still to be treated.
The bound for their sum controls this coordinate throughout the full interval,
even when these species can produce each other in cycles.
-/

namespace Maths.Reaction

open Set
open scoped BigOperators

variable {d m : ℕ}

/-- Only the coordinates actually used by a source need a comparison. -/
private theorem source_product_le {a b : Fin d → ℝ} {y : Fin d → ℕ} {C : ℝ} {D : ℕ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hC : 1 ≤ C) (hD : ∑ i, y i ≤ D)
    (hab : ∀ i, y i ≠ 0 → a i ≤ C * b i) :
    (∏ i, a i ^ y i) ≤ C ^ D * ∏ i, b i ^ y i := by
  calc
    _ ≤ ∏ i, (C * b i) ^ y i := by
      apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (ha i) _)
      intro i _
      by_cases hi : y i = 0
      · simp [hi]
      · exact pow_le_pow_left₀ (ha i) (hab i hi) _
    _ = C ^ (∑ i, y i) * ∏ i, b i ^ y i := by
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hD)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hb i) _)

/-- After `n` windows, all but `d - n` species are controlled by their own
values at the current endpoint. The constant precedes the path and start
time, while the remaining set may depend on both. -/
private theorem comparison_after_windows (source target : Fin m → Fin d → ℕ)
    (τ G : ℝ) (hτ : 0 < τ) (hG : 1 ≤ G) (n : ℕ) (hn : n ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ → Fin d → ℝ,
      (∀ t, 0 ≤ t → ∀ i, 0 < x t i) → Retains x τ G →
      Produces source target x τ G → TailBound source target x τ G →
      ∀ s : ℝ, 0 ≤ s → ∃ S : Finset (Fin d), S.card + n = d ∧
        ∀ i, i ∉ S → ∀ r ∈ Icc s (s + ((d : ℝ) + 1) * τ),
          x r i ≤ C * x (s + (n : ℝ) * τ) i := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun _ _ _ _ _ _ _ => ⟨Finset.univ, by simp, ?_⟩⟩
    exact fun i hi => (hi (Finset.mem_univ i)).elim
  | succ n ih =>
    obtain ⟨C, hC, hstep⟩ := ih (Nat.le_of_succ_le hn)
    let D := Finset.univ.sup (fun e => ∑ j, source e j)
    let K := G * ((d : ℝ) * G + C ^ D * G)
    refine ⟨max (C * G) K, (one_le_mul_of_one_le_of_one_le hC hG).trans (le_max_left ..), ?_⟩
    intro x hpos hret hprod htail s hs
    obtain ⟨S, hcard, hknown⟩ := hstep x hpos hret hprod htail s hs
    let t := s + (n : ℝ) * τ
    have hst : s ≤ t := le_add_of_nonneg_right (by positivity)
    have ht : 0 ≤ t := hs.trans hst
    have hnext : s + (↑(n + 1 : ℕ) : ℝ) * τ = t + τ := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    have hlength : t + τ ≤ s + ((d : ℝ) + 1) * τ := by
      rw [← hnext]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)) hτ.le)
    have ht' : t ≤ t + τ := le_add_of_nonneg_right hτ.le
    have hG₀ : 0 ≤ G := zero_le_one.trans hG
    have hC₀ : 0 ≤ C := zero_le_one.trans hC
    obtain ⟨j, hj, hmax⟩ := S.exists_max_image (x (t + τ))
      (Finset.card_pos.mp (by omega))
    let M := x (t + τ) j
    have hM : 0 ≤ M := (hpos _ (ht.trans ht') j).le
    have hsum : (∑ i ∈ S, x s i) ≤ d * G * M := by
      have hsize : (S.card : ℝ) ≤ d := Nat.cast_le.mpr (by omega)
      calc
        _ ≤ ∑ _i ∈ S, G * M := Finset.sum_le_sum fun i hi =>
          (hret s _ hs (hst.trans ht') hlength i).trans
            (mul_le_mul_of_nonneg_left (hmax i hi) hG₀)
        _ = (S.card : ℝ) * (G * M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ d * G * M := by
          rw [mul_assoc (d : ℝ)]
          exact mul_le_mul_of_nonneg_right hsize (mul_nonneg hG₀ hM)
    -- Each production term using only known species is controlled by M.
    have hgroup := htail s hs S (C ^ D * G * M) (by positivity) (by
      intro r hr i hi e hprod' hsupport
      have hD : (∑ k, source e k) ≤ D :=
        Finset.le_sup (f := fun f => ∑ k, source f k) (Finset.mem_univ e)
      have hmon := source_product_le
        (fun k => (hpos r (hs.trans hr.1) k).le) (fun k => (hpos t ht k).le)
        hC hD (fun k hk => hknown k (fun h => hk (hsupport k h)) r hr)
      exact hmon.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((hprod t ht e i hprod').trans (mul_le_mul_of_nonneg_left (hmax i hi) hG₀))
          (pow_nonneg hC₀ _)))
    refine ⟨S.erase j, by have := Finset.card_erase_add_one hj; omega, ?_⟩
    intro i hi r hr
    rw [hnext]
    by_cases heq : i = j
    · subst i
      calc
        x r j ≤ ∑ k ∈ S, x r k :=
          Finset.single_le_sum (fun k _ => (hpos r (hs.trans hr.1) k).le) hj
        _ ≤ _ := hgroup r hr
        _ ≤ G * (d * G * M + C ^ D * G * M) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum le_rfl) hG₀
        _ = K * M := by rw [← add_mul, ← mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hM
    · have hi' : i ∉ S := fun h => hi (Finset.mem_erase.mpr ⟨heq, h⟩)
      have hkeep := hret t _ ht ht'
        (hlength.trans (add_le_add hst le_rfl)) i
      calc
        x r i ≤ C * x t i := hknown i hi' r hr
        _ ≤ C * (G * x (t + τ) i) := mul_le_mul_of_nonneg_left hkeep hC₀
        _ = C * G * x (t + τ) i := (mul_assoc ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos _ (ht.trans ht') i).le

/-- Retention, one-window production and the bound on a sum of coordinates
give a uniform comparison of any two values in every window after time
`d * τ`. The constant is independent of the trajectory. -/
theorem windowRatio_of_bounds {d m : ℕ} (source target : Fin m → Fin d → ℕ)
    (τ G : ℝ) (hτ : 0 < τ) (hG : 1 ≤ G) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ → Fin d → ℝ,
      (∀ t, 0 ≤ t → ∀ i, 0 < x t i) → Retains x τ G →
      Produces source target x τ G → TailBound source target x τ G → WindowRatio x τ R := by
  obtain ⟨C, hC, hall⟩ := comparison_after_windows source target τ G hτ hG d le_rfl
  refine ⟨C * G, one_le_mul_of_one_le_of_one_le hC hG, ?_⟩
  intro x hpos hret hprod htail t ht r hr u hu i
  let s := t - d * τ
  have hs : 0 ≤ s := sub_nonneg.mpr ht
  have hst : s ≤ t := sub_le_self _ (by positivity)
  have heq : s + d * τ = t := sub_add_cancel _ _
  have hend : s + ((d : ℝ) + 1) * τ = t + τ := by
    rw [add_mul, one_mul, ← add_assoc, heq]
  obtain ⟨S, hcard, hknown⟩ := hall x hpos hret hprod htail s hs
  have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
  have hr' : r ∈ Icc s (s + ((d : ℝ) + 1) * τ) :=
    ⟨hst.trans hr.1, hr.2.trans hend.symm.le⟩
  have hkeep := hret t u (hs.trans hst) hu.1
    (hu.2.trans (hend.symm.le.trans (add_le_add hst le_rfl))) i
  calc
    x r i ≤ C * x (s + d * τ) i := hknown i (by simp [hempty]) r hr'
    _ = C * x t i := by rw [heq]
    _ ≤ C * (G * x u i) := mul_le_mul_of_nonneg_left hkeep (zero_le_one.trans hC)
    _ = C * G * x u i := (mul_assoc ..).symm

end Maths.Reaction
