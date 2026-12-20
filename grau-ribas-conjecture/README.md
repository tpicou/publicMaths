# The cube-root recurrence OEIS A113768

**Theodore J Picou** · Revised December 19, 2026

[Read the paper](proof.pdf) · [LaTeX source](proof.tex) · [Lean statements](GrauRibas/Spec.lean) · [AnTT verification](antt/)

In 2024, José María Grau Ribas conjectured that the sequence [A113768](https://oeis.org/A113768) satisfies $a_n\sim(2n/3)^{3/2}$. The sequence starts at $1$ and adds the integer cube root of the current term at each step.

$$
a_1=1,\qquad a_{n+1}=a_n+\left\lfloor\sqrt[3]{a_n}\right\rfloor \quad (n\ge1).
$$

The paper proves the conjecture, identifies every perfect cube in the sequence and gives a second-order expansion. Two explicit subsequences show that its error bound has the right order. Lean 4 verifies all four theorems and the exact block formulas. Both kernels of AnTT also checked a translation of the perfect-cube theorem.

## In this folder

| File | What it is |
| --- | --- |
| [proof.pdf](proof.pdf) | The statements, complete proofs and corresponding Lean declarations. |
| [proof.tex](proof.tex) | LaTeX source of the PDF. |
| [GrauRibas/Spec.lean](GrauRibas/Spec.lean) | **The Lean statements to read.** The headline theorems for any sequence satisfying the OEIS recurrence. |
| [GrauRibas/CubeRoot.lean](GrauRibas/CubeRoot.lean) | The recurrence, block formulas and proofs of Theorems 1–3. |
| [GrauRibas/Oscillation.lean](GrauRibas/Oscillation.lean) | The two subsequences, their limits and the exact gap in Theorem 9. |
| [GrauRibas.lean](GrauRibas.lean) | Build entry point and axiom audit. |
| [AnTT replay](antt/) | Translation and separate kernel checks for the perfect-cube theorem (Theorem 2). |
| [lakefile.lean](lakefile.lean), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | Lean project settings, with Lean and mathlib pinned. |

## Results

**Theorem 1. Grau Ribas's conjecture, with a rate.** For every $n\ge1$,

$$
\left|\frac{a_n}{(2n/3)^{3/2}}-1\right|\le\frac{1800}{\sqrt n}.
$$

In particular, the ratio tends to $1$.

**Theorem 2. Cubes.** The perfect cubes among the positive-index terms are exactly $8^j$ for integers $j\ge0$, starting with $1,8,64,512$.

**Theorem 3. Second-order expansion.** For every $n\ge1$,

$$
\left|\,a_n-\left(\left(\frac{2n}{3}\right)^{3/2}-n-\frac12\sqrt{\frac{2n}{3}}\,\log_2 n\right)\right|\le 320\sqrt n .
$$

Both constants come from the Lean proofs.

**Exact structure.** For each $k\ge1$ the terms in $[k^3,(k+1)^3)$ form an arithmetic progression with step $k$. Its first term is $k^3+2^{\lceil\log_2 k\rceil}-k$, at index

$$
N_k=1+\frac{3(k-1)(k+2)}{2}+\lceil\log_2 k\rceil .
$$

**Theorem 9. Oscillation.** Let $E_n$ be the signed expression inside the absolute value in Theorem 3. In blocks with $k=2^{q+1}$, compare the first term with the term $3k/2$ steps later. As $q\to\infty$,

$$
\frac{E_{N_k}}{\sqrt{N_k}}\to F(1),\qquad
\frac{E_{N_k+3k/2}}{\sqrt{N_k+3k/2}}\to F(2),
$$

where

$$
F(u)=\frac{2+3u/2-3u^2/8+\tfrac12\log_2(3/2)}{\sqrt{3/2}}.
$$

The limits are about $2.79036$ and $3.09655$. Their difference is exactly $3/(8\sqrt{3/2})$. Thus $E_n/\sqrt n$ has no limit and the remainder cannot be reduced to $o(\sqrt n)$.

## The idea in brief

The sequence can step over a cube. For example, it goes from $26$ to $28$, skipping $27$. It then adds three at a time until it hits $64$ exactly.

Write $r_k=a_{N_k}-k^3$ for the overshoot. The gap between consecutive cubes is $3k^2+3k+1$. After $3k+3$ steps of size $k$, the sequence is at $(k+1)^3+r_k-1$. If $r_k>0$, the next overshoot is $r_k-1$. If $r_k=0$, one more step is needed and the next overshoot is $k-1$.

Starting from $r_1=0$, each zero at $k$ leads to the next zero at $2k$. This explains both the powers of eight and the extra $\lceil\log_2 k\rceil$ steps in the entry index.

## Lean verification

The headline statements in [Spec.lean](GrauRibas/Spec.lean) are about an **arbitrary** `f : ℕ → ℕ` with `f 1 = 1` and `f (n+1) = f n + ⌊(f n : ℝ) ^ (1/3 : ℝ)⌋₊` for `n ≥ 1`.
The value at index zero is unrestricted. The statements use the real cube root and make no reference to the internal block definitions.

| `GrauRibas.Spec` | Statement |
| --- | --- |
| `grau_ribas_conjecture` | $f(n)/\bigl((2n/3)\sqrt{2n/3}\bigr)\to1$ |
| `rate` | $\lvert f(n)/((2n/3)\sqrt{2n/3})-1\rvert\le1800/\sqrt n$ for $n\ge1$ |
| `second_order` | $\lvert f(n)-((2n/3)\sqrt{2n/3}-n-\tfrac12\sqrt{2n/3}\log_2 n)\rvert\le320\sqrt n$ for $n\ge1$ |
| `oscillation` | Both index sequences in Theorem 9 are strictly increasing. The normalised errors tend to $F(1)$ and $F(2)$ with the stated gap. |
| `sharpness` | $E_n/\sqrt n$ has no real limit and $E_n$ is not $o(\sqrt n)$. |
| `cubes` | $m$ is a cube and some $f(n)$ with $n\ge1$ $\iff$ $m=8^j$ |
| `exists_solution` | Such an $f$ exists, so the statements are not vacuous |

<details>
<summary>Supporting declarations in <code>GrauRibas</code></summary>

| Declaration | Statement |
| --- | --- |
| `a_one`, `a_succ`, `nthRoot_three_eq_floor` | The concrete sequence `a` satisfies the OEIS recurrence. This includes a proof that mathlib's `Nat.nthRoot 3` is the floor of the real cube root, which mathlib documents but does not prove. |
| `entry_value`, `block_value` | The arithmetic progression on each block. |
| `cbrt_on_block`, `previous_lt` | The cube root of $a_n$ is $k$ exactly on $[N_k,N_{k+1})$. |
| `entry_formula` | The closed form of $N_k$. |
| `cubes_are_powers_of_eight` | Theorem 2. |
| `grauRibas_asymptotic`, `ratio_bound`, `second_order_bound` | Theorems 1 and 3. |
| `sampleIndex_eq`, `sampleIndex_strictMono` | Closed formulas and strict monotonicity for the two index sequences. |
| `sample_limit`, `oscillation_gap` | The limit formula and its difference between the two positions in Theorem 9. |

A kernel-checked `decide` also confirms the first 29 terms against the OEIS data.
</details>

### Reproduce

[Elan](https://github.com/leanprover/elan) installs the pinned Lean 4.34.1 automatically.

```sh
git clone https://github.com/tpicou/publicMaths
cd publicMaths/grau-ribas-conjecture
lake exe cache get
lake build
lake env leanchecker --fresh GrauRibas
```

### Lean audit

- Builds with the pinned Lean 4.34.1 and mathlib revision, with no warnings.
- The Lean sources contain no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `opaque`, custom syntax or `set_option`. The default heartbeat limit is kept, and `autoImplicit` is off.
- Every theorem listed in [GrauRibas.lean](GrauRibas.lean) depends only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The 29-term check depends on no axioms.
- `leanchecker --fresh` re-checks the whole development, and every mathlib declaration it uses, in Lean's kernel.
- Numerically, the recurrence reproduces all 10,000 terms of the OEIS b-file. The formulas for $N_k$ and $a_{N_k}$ agree on all 1,412 complete blocks in the first $3\times10^6$ terms.

## AnTT verification

The [AnTT replay](antt/) recompiles the same source with Lean 4.35.0 for the [translator](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/tools/translate). It checks [`GrauRibas.cubes_are_powers_of_eight`](GrauRibas/CubeRoot.lean#L230) for the concrete sequence `a`. The asymptotic results and the general restatement for arbitrary sequences are outside this replay.

Both kernels accepted the [translated proof](antt/CubeRoot.antt#L4577). Each checked 8,820 items. Changing the conclusion to powers of seven while keeping the proof fixed produced the expected type mismatch. The [verification record](antt/receipt.txt) includes the checked type, assumptions and file hashes. The mathematical correspondence of the Lean and AnTT statements remains a human review step.

## History

The sequence was contributed to the OEIS by Jonathan Vos Post (January 19, 2006). The conjecture was added by José María Grau Ribas (February 13, 2024). The [OEIS entry](https://oeis.org/A113768) records both contributions. Priority for the proof is unverified.
