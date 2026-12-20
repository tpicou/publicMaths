import GrauRibas.CubeRoot

/-!
# Oscillation of the second-order remainder for A113768

In the blocks with k = 2^(q+1), compare the entry with the term 3k/2 steps
later. The overshoot vanishes at these blocks. Keeping the quadratic term
in the expansion of (2n/3)^(3/2) gives two different limits.
-/

namespace GrauRibas

open Filter Topology

/-- The two indices in the block with k = 2^(q+1), for d = 0 and d = 1. -/
def sampleIndex (d q : ℕ) : ℕ := entry (2 ^ (q + 1)) + 3 * d * 2 ^ q

private theorem sample_formula (d q : ℕ) :
    2 * sampleIndex d q + 4 =
      3 * (2 ^ (q + 1)) ^ 2 + 3 * (d + 1) * 2 ^ (q + 1) + 2 * (q + 1) := by
  have h := entry_formula (show 0 < 2 ^ (q + 1) by positivity)
  rw [Nat.clog_pow _ _ (by decide : 1 < 2)] at h
  unfold sampleIndex
  rw [pow_succ] at h ⊢
  linarith

/-- Closed form for both subsequences, independent of the block recursion. -/
theorem sampleIndex_eq (d q : ℕ) :
    sampleIndex d q =
      (3 * (2 ^ (q + 1)) ^ 2 + 3 * 2 ^ (q + 1) + 2 * (q + 1) - 4) / 2 + 3 * d * 2 ^ q := by
  have h := entry_formula (show 0 < 2 ^ (q + 1) by positivity)
  rw [Nat.clog_pow _ _ (by decide : 1 < 2)] at h
  unfold sampleIndex
  omega

theorem sampleIndex_strictMono (d : ℕ) : StrictMono (sampleIndex d) := by
  intro p q hpq
  have h : 2 ^ (p + 1) ≤ 2 ^ (q + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hpq.le)
  have hs := Nat.pow_le_pow_left h 2
  have hm := Nat.mul_le_mul_left (3 * (d + 1)) h
  have hp := sample_formula d p
  have hq := sample_formula d q
  omega

private theorem sample_data (d q : ℕ) (hd : d ≤ 1) :
    let K : ℝ := 2 ^ (q + 1)
    let Q : ℝ := ↑(q + 1)
    let N : ℝ := sampleIndex d q
    0 < N ∧ 2 * N / 3 - K ^ 2 = (d + 1 : ℝ) * K + (2 * Q - 4) / 3 ∧
      (a (sampleIndex d q) : ℝ) = K ^ 3 + 3 / 2 * d * K ^ 2 := by
  have hj : 3 * d * 2 ^ q < width (2 ^ (q + 1)) := by
    have h := Nat.mul_le_mul_right (2 ^ q) (Nat.mul_le_mul_left 3 hd)
    unfold width
    rw [pow_succ]
    omega
  have ha := block_value (show 0 < 2 ^ (q + 1) by positivity) _ hj.le
  simp only [offset, Nat.clog_pow _ _ (by decide : 1 < 2), Nat.sub_self, Nat.add_zero] at ha
  have hn : 0 < sampleIndex d q := by
    have h := (sampleIndex_strictMono d).monotone (Nat.zero_le q)
    have h0 : sampleIndex d 0 ≥ 1 := by simp [sampleIndex, entry, width]; omega
    omega
  have hN := congrArg (Nat.cast : ℕ → ℝ) (sample_formula d q)
  dsimp only
  refine ⟨by exact_mod_cast hn, ?_, ?_⟩
  · push_cast at hN ⊢
    linarith
  · unfold sampleIndex
    rw [ha]
    push_cast
    rw [pow_succ]
    ring

/-- The second-order remainder Eₙ, before division by √n. -/
noncomputable def remainder (n : ℕ) : ℝ :=
  (a n : ℝ) - ((2 * (n : ℝ) / 3) * Real.sqrt (2 * (n : ℝ) / 3) - n
    - Real.sqrt (2 * (n : ℝ) / 3) * Real.logb 2 n / 2)

/-- The limiting value of Eₙ/√n when s/k tends to u on the chosen blocks. -/
noncomputable def oscillationLimit (u : ℝ) : ℝ :=
  (2 + 3 * u / 2 - 3 * u ^ 2 / 8 + Real.logb 2 (3 / 2) / 2) / Real.sqrt (3 / 2)

/-- An exact identity at the two sample points. Writing the logarithm in terms
of N/K² isolates the small factor Q/K, where Q = log₂ K. -/
private theorem normalized_identity (K Q N A d : ℝ) (hK : 0 < K) (hN : 0 < N)
    (hQ : Real.logb 2 K = Q)
    (hS : 2 * N / 3 - K ^ 2 = (d + 1) * K + (2 * Q - 4) / 3)
    (hA : A = K ^ 3 + 3 / 2 * d * K ^ 2) :
    let y := Real.sqrt (2 * N / 3)
    let S := 2 * N / 3 - K ^ 2
    let R := N / K ^ 2
    (A - (2 * N / 3 * y - N - y * Real.logb 2 N / 2)) / Real.sqrt N =
      (2 + 3 / 2 * (S / K) - (y - K) ^ 2 * (y / K + 1 / 2) +
        (y - K) * (Q / K) + (y / K) * Real.logb 2 R / 2) / Real.sqrt R := by
  intro y S R
  have hy : y ^ 2 = 2 * N / 3 := Real.sq_sqrt (by positivity)
  have hD : 2 * N / 3 * y = K ^ 3 + 3 / 2 * K * S + (y - K) ^ 2 * (y + K / 2) := by
    unfold S
    linear_combination (3 / 2 * K - y) * hy
  have hL : Real.logb 2 N = 2 * Q + Real.logb 2 R := by
    unfold R
    rw [Real.logb_div hN.ne' (by positivity), Real.logb_pow, hQ]
    push_cast
    ring
  have hE : A - (2 * N / 3 * y - N - y * Real.logb 2 N / 2) =
      2 * K + 3 / 2 * S - (y - K) ^ 2 * (y + K / 2) +
        (y - K) * Q + y * Real.logb 2 R / 2 := by
    rw [hD, hL, hA]
    unfold S
    linear_combination -(3 / 2 * K) * hS
  rw [hE, show Real.sqrt R = Real.sqrt N / K by rw [Real.sqrt_div hN.le, Real.sqrt_sq hK.le]]
  field_simp

/-- Passing from the block displacement S/K to the three quantities in the
normalised identity. Rationalising y − K keeps the nonzero limiting displacement. -/
private theorem displacement_limits (K N : ℕ → ℝ) (u : ℝ)
    (hK : ∀ q, 0 < K q) (hN : ∀ q, 0 < N q) (hTop : Tendsto K atTop atTop)
    (hS : Tendsto (fun q => (2 * N q / 3 - K q ^ 2) / K q) atTop (𝓝 u)) :
    let y := fun q => Real.sqrt (2 * N q / 3)
    Tendsto (fun q => N q / K q ^ 2) atTop (𝓝 (3 / 2)) ∧
    Tendsto (fun q => y q / K q) atTop (𝓝 1) ∧
    Tendsto (fun q => y q - K q) atTop (𝓝 (u / 2)) := by
  intro y
  have hx : Tendsto (fun q => 2 * N q / 3 / K q ^ 2) atTop (𝓝 1) := by
    have h := (hS.div_atTop hTop).const_add 1
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun q => ?_)
    have hk := hK q
    field_simp
    ring
  have ht : Tendsto (fun q => y q / K q) atTop (𝓝 1) := by
    have h := hx.sqrt
    rw [Real.sqrt_one] at h
    refine h.congr' (Eventually.of_forall fun q => ?_)
    have hn := hN q
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (hK q).le]
  refine ⟨?_, ht, ?_⟩
  · have h := hx.const_mul (3 / 2)
    rw [mul_one] at h
    refine h.congr' (Eventually.of_forall fun q => ?_)
    ring
  · have h := hS.div (ht.add_const 1) (by norm_num)
    rw [one_add_one_eq_two] at h
    refine h.congr' (Eventually.of_forall fun q => ?_)
    have hk := hK q
    have hn := hN q
    have hy : 0 < y q := Real.sqrt_pos.2 (by positivity)
    have hy2 : y q ^ 2 = 2 * N q / 3 := Real.sq_sqrt (by positivity)
    dsimp only [Pi.div_apply]
    field_simp
    nlinarith only [hy2]

/-- For d = 0 take the entry index. For d = 1 advance 3k/2 steps.
These give u = 1 and u = 2 in the limit formula, respectively. -/
theorem sample_limit (d : ℕ) (hd : d ≤ 1) :
    Tendsto (fun q => remainder (sampleIndex d q) / Real.sqrt (sampleIndex d q))
      atTop (𝓝 (oscillationLimit (d + 1))) := by
  let K := fun q : ℕ => (2 : ℝ) ^ (q + 1)
  let Q := fun q : ℕ => ((q + 1 : ℕ) : ℝ)
  let N := fun q => (sampleIndex d q : ℝ)
  have hk (q) : 0 < K q := by unfold K; positivity
  have hn (q) : 0 < N q := (sample_data d q hd).1
  have hkTop : Tendsto K atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  have hQ : Tendsto (fun q => Q q / K q) atTop (𝓝 0) := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    simp only [pow_one] at h
    exact h.comp (tendsto_add_atTop_nat 1)
  have hS : Tendsto (fun q => (2 * N q / 3 - K q ^ 2) / K q) atTop (𝓝 (d + 1 : ℝ)) := by
    have h4 : Tendsto (fun q => (4 : ℝ) / K q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hkTop
    have h := (((hQ.const_mul 2).sub h4).div_const 3).const_add (d + 1 : ℝ)
    simp only [mul_zero, sub_zero, zero_div, add_zero] at h
    refine h.congr' (Eventually.of_forall fun q => ?_)
    have hs : 2 * N q / 3 - K q ^ 2 = (d + 1 : ℝ) * K q + (2 * Q q - 4) / 3 :=
      (sample_data d q hd).2.1
    dsimp only
    rw [hs]
    have hpos := hk q
    field_simp
  obtain ⟨hR, ht, hz⟩ := displacement_limits K N (d + 1) hk hn hkTop hS
  have hL : Tendsto (fun q => Real.logb 2 (N q / K q ^ 2)) atTop (𝓝 (Real.logb 2 (3 / 2))) :=
    (Real.continuousAt_logb (by norm_num : (3 : ℝ) / 2 ≠ 0)).tendsto.comp hR
  have hD := (hz.pow 2).mul (ht.add_const (1 / 2))
  have hE := (((hS.const_mul (3 / 2)).const_add 2).sub hD).add (hz.mul hQ)
  have h := (hE.add ((ht.mul hL).div_const 2)).div hR.sqrt (by positivity)
  convert h.congr' (f₂ := fun q => remainder (sampleIndex d q) / Real.sqrt (sampleIndex d q)) ?_ using 1
  · unfold oscillationLimit
    congr 1
    ring
  · refine Eventually.of_forall fun q => ?_
    have hlog : Real.logb 2 (K q) = Q q := by
      unfold K Q
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact (normalized_identity (K q) (Q q) (N q) _ d (hk q) (hn q) hlog
      (sample_data d q hd).2.1 (sample_data d q hd).2.2).symm

/-- The logarithms cancel in the difference of the two limits. -/
theorem oscillation_gap :
    oscillationLimit 2 - oscillationLimit 1 = 3 / (8 * Real.sqrt (3 / 2)) := by
  unfold oscillationLimit
  ring

end GrauRibas
