import GrauRibas.Oscillation

/-!
# A113768: headline results, stated without internal definitions

Every theorem in this file is about an arbitrary sequence `f : ℕ → ℕ` that satisfies the
defining recurrence of OEIS A113768 verbatim, with the real cube root:

  `f 1 = 1` and `f (n + 1) = f n + ⌊(f n)^(1/3)⌋` for `n ≥ 1`.

The value `f 0` is unconstrained. None of the auxiliary definitions of `CubeRoot.lean`
(`a`, `entry`, `offset`, `width`, `Nat.nthRoot`) occurs in these statements, so a reader only
needs the standard notions of floor, real powers, logarithms, limits and little-o.
-/

namespace GrauRibas.Spec

open Filter Topology

/-- Any sequence satisfying the OEIS recurrence agrees with `a` at every positive index. -/
theorem eq_a (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hrec : ∀ n, 1 ≤ n → f (n + 1) = f n + ⌊(f n : ℝ) ^ ((1 : ℝ) / 3)⌋₊)
    {n : ℕ} (hn : 1 ≤ n) : f n = a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [h1, a_one]
    · rw [hrec n hpos, a_succ hpos, ih hpos]

/-- **Grau Ribas's conjecture**: `f n / (2n/3)^{3/2} → 1`. -/
theorem grau_ribas_conjecture (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hrec : ∀ n, 1 ≤ n → f (n + 1) = f n + ⌊(f n : ℝ) ^ ((1 : ℝ) / 3)⌋₊) :
    Tendsto (fun n : ℕ => (f n : ℝ) / ((2 * (n : ℝ) / 3) * Real.sqrt (2 * (n : ℝ) / 3)))
      atTop (𝓝 1) := by
  refine grauRibas_asymptotic.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [eq_a f h1 hrec hn]

/-- **Rate of convergence**: `|f n / (2n/3)^{3/2} - 1| ≤ 1800 / √n` for every `n ≥ 1`. -/
theorem rate (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hrec : ∀ n, 1 ≤ n → f (n + 1) = f n + ⌊(f n : ℝ) ^ ((1 : ℝ) / 3)⌋₊)
    (n : ℕ) (hn : 1 ≤ n) :
    |(f n : ℝ) / ((2 * (n : ℝ) / 3) * Real.sqrt (2 * (n : ℝ) / 3)) - 1|
      ≤ 1800 / Real.sqrt n := by
  rw [eq_a f h1 hrec hn]
  exact ratio_bound hn

/-- **Second-order asymptotics**: for every `n ≥ 1`,
`|f n - ((2n/3)^{3/2} - n - ½ √(2n/3) log₂ n)| ≤ 320 √n`. -/
theorem second_order (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hrec : ∀ n, 1 ≤ n → f (n + 1) = f n + ⌊(f n : ℝ) ^ ((1 : ℝ) / 3)⌋₊)
    (n : ℕ) (hn : 1 ≤ n) :
    |(f n : ℝ) - ((2 * (n : ℝ) / 3) * Real.sqrt (2 * (n : ℝ) / 3) - n
        - Real.sqrt (2 * (n : ℝ) / 3) * Real.logb 2 n / 2)| ≤ 320 * Real.sqrt n := by
  rw [eq_a f h1 hrec hn]
  exact second_order_bound hn

/-- **Oscillation**: the normalised remainder on two explicit, strictly increasing
sequences of indices tends to L(1) and L(2), with a positive gap. -/
theorem oscillation (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hrec : ∀ n, 1 ≤ n → f (n + 1) = f n + ⌊(f n : ℝ) ^ ((1 : ℝ) / 3)⌋₊) :
    let E := fun n : ℕ => (f n : ℝ) - ((2 * (n : ℝ) / 3) * Real.sqrt (2 * (n : ℝ) / 3) - n
      - Real.sqrt (2 * (n : ℝ) / 3) * Real.logb 2 n / 2)
    let i := fun q : ℕ =>
      (3 * (2 ^ (q + 1)) ^ 2 + 3 * 2 ^ (q + 1) + 2 * (q + 1) - 4) / 2
    let j := fun q => i q + 3 * 2 ^ q
    let L := fun u : ℝ =>
      (2 + 3 * u / 2 - 3 * u ^ 2 / 8 + Real.logb 2 (3 / 2) / 2) / Real.sqrt (3 / 2)
    StrictMono i ∧ StrictMono j ∧
    Tendsto (fun q => E (i q) / Real.sqrt (i q)) atTop (𝓝 (L 1)) ∧
    Tendsto (fun q => E (j q) / Real.sqrt (j q)) atTop (𝓝 (L 2)) ∧
    L 2 - L 1 = 3 / (8 * Real.sqrt (3 / 2)) := by
  intro E i j L
  have hi : i = sampleIndex 0 := by
    funext q
    rw [sampleIndex_eq]
    simp [i]
  have hj : j = sampleIndex 1 := by
    funext q
    rw [sampleIndex_eq]
  have hlim (d : ℕ) (hd : d ≤ 1) :
      Tendsto (fun q => E (sampleIndex d q) / Real.sqrt (sampleIndex d q))
        atTop (𝓝 (L (d + 1))) := by
    refine (sample_limit d hd).congr' ?_
    filter_upwards [(sampleIndex_strictMono d).tendsto_atTop.eventually
      (eventually_ge_atTop 1)] with q hq
    unfold E remainder
    rw [eq_a f h1 hrec hq]
  rw [hi, hj]
  refine ⟨sampleIndex_strictMono 0, sampleIndex_strictMono 1, ?_, ?_, oscillation_gap⟩
  · simpa only [Nat.cast_zero, zero_add] using hlim 0 (by decide)
  · simpa only [Nat.cast_one, one_add_one_eq_two] using hlim 1 (by decide)

/-- **Sharpness**: Eₙ/√n has no real limit. In particular, Eₙ is not o(√n). -/
theorem sharpness (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hrec : ∀ n, 1 ≤ n → f (n + 1) = f n + ⌊(f n : ℝ) ^ ((1 : ℝ) / 3)⌋₊) :
    let E := fun n : ℕ => (f n : ℝ) - ((2 * (n : ℝ) / 3) * Real.sqrt (2 * (n : ℝ) / 3) - n
      - Real.sqrt (2 * (n : ℝ) / 3) * Real.logb 2 n / 2)
    (¬ ∃ c : ℝ, Tendsto (fun n => E n / Real.sqrt n) atTop (𝓝 c)) ∧
    ¬ (E =o[atTop] (fun n : ℕ => Real.sqrt n)) := by
  intro E
  have h : ¬ ∃ c : ℝ, Tendsto (fun n => E n / Real.sqrt n) atTop (𝓝 c) := by
    rintro ⟨c, hc⟩
    obtain ⟨hi, hj, h₁, h₂, hgap⟩ := oscillation f h1 hrec
    have e₁ := tendsto_nhds_unique h₁ (hc.comp hi.tendsto_atTop)
    have e₂ := tendsto_nhds_unique h₂ (hc.comp hj.tendsto_atTop)
    rw [e₁, e₂, sub_self] at hgap
    exact (show (0 : ℝ) < 3 / (8 * Real.sqrt (3 / 2)) by positivity).ne hgap
  exact ⟨h, fun ho => h ⟨0, ho.tendsto_div_nhds_zero⟩⟩

/-- **Cubes**: a natural number is a perfect cube and a term `f n` (`n ≥ 1`) iff it is a power
of `8`. -/
theorem cubes (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hrec : ∀ n, 1 ≤ n → f (n + 1) = f n + ⌊(f n : ℝ) ^ ((1 : ℝ) / 3)⌋₊)
    (m : ℕ) :
    ((∃ n : ℕ, 1 ≤ n ∧ f n = m) ∧ (∃ k : ℕ, m = k ^ 3)) ↔ ∃ j : ℕ, m = 8 ^ j := by
  rw [← cubes_are_powers_of_eight m]
  constructor
  · rintro ⟨⟨n, hn, rfl⟩, hk⟩
    exact ⟨⟨n, hn, (eq_a f h1 hrec hn).symm⟩, hk⟩
  · rintro ⟨⟨n, hn, rfl⟩, hk⟩
    exact ⟨⟨n, hn, eq_a f h1 hrec hn⟩, hk⟩

/-- The recurrence has a solution (so the theorems above are not vacuous). -/
theorem exists_solution : ∃ f : ℕ → ℕ, f 1 = 1 ∧
    ∀ n, 1 ≤ n → f (n + 1) = f n + ⌊(f n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ :=
  ⟨a, a_one, fun _ hn => a_succ hn⟩

end GrauRibas.Spec
