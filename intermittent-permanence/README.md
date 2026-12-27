# Permanence of mass-action systems with intermittent reaction rates

**Theodore J Picou** · December 26, 2026

[Read the paper](proof.pdf) · [Typst source](proof.typ) · [Theorem 1 in Lean](ReadIntermittent.lean) · [Four-species example](replay.lean)

Suppose $A$ converts to $B$ in the morning and $B$ converts back in the afternoon. At every instant one reaction is missing. What keeps either species from disappearing in the long run?

## The result

Fix a finite conservative weakly reversible network, a positive stoichiometric class and a window length $\tau>0$. For each reaction $e$, the nonnegative, locally integrable rate coefficient must satisfy

$$
0 < \eta_e \leq \int_s^{s+\tau} k_e(r)\,dr \leq U_e < \infty
\qquad\text{for every }s\geq 0.
$$

Reactions can switch off independently. Their peaks can be arbitrarily high. The bounds apply to each rate coefficient before multiplication by the reactant concentrations.

**Theorem 1** gives a unique global positive solution from every start in the class. There is a single $\varepsilon>0$ for the class and the window data. For every compact set of starts, one finite time works for all those starts and all admissible schedules. From that time onward every concentration is at least $\varepsilon$.

The proof first controls how much each concentration can vary across a window after a finite delay. Averaging the actual reaction fluxes then yields a mass-action equation with uniformly positive, bounded rates. A change of time removes the instantaneous caps.

## Check the proof

From the repository root, with Git and [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd intermittent-permanence
lake exe cache get
lake build
```

The [toolchain](lean-toolchain) pins Lean 4.34.1 and the [manifest](lake-manifest.json) pins mathlib and its dependencies. The default build imports the 66 modules behind Theorem 1 and checks both manuscript companions. [Maths.lean](Maths.lean) audits every declaration in those imports and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

To replay the declarations through Lean's kernel after building, run this in the same directory. The four module prefixes cover the project, the vendored proofs and both companions. The pinned external dependencies are trusted imports.

```sh
lake env leanchecker -v Maths OAI ReadIntermittent replay
```

On machines with limited memory, set the environment variable `LEAN_NUM_THREADS` to `2` before running the build and replay commands.

To rebuild the manuscript with Typst 0.15 and Libertinus Serif, run `typst compile --root . proof.typ` here.

## From statements to proofs

| Manuscript | Formal entry points in `Maths.Reaction` |
| --- | --- |
| §2, Theorem 1 | [IntermittentIntegrated](Maths/Reaction/IntermittentIntegrated.lean) proves `weaklyReversible_integrated_permanence`. [ReadIntermittent](ReadIntermittent.lean) checks the printed quantifiers with closed windows and supplies the constant schedule $k_e=\eta_e/\tau$. |
| §§3–4, Proposition 2 | [WeaklyReversiblePermanence](Maths/Reaction/WeaklyReversiblePermanence.lean) constructs the common positive-box absorber. [IntermittentAbsorption](Maths/Reaction/IntermittentAbsorption.lean) applies the certificate to an existing trajectory. [Source provenance](NOTICE.md) identifies the upstream affine construction. |
| §5 | [Global existence](Maths/Reaction/IntermittentGlobal.lean), [integrating factor](Maths/Reaction/IntermittentFactor.lean), [loss and production](Maths/Reaction/IntermittentProduction.lean) and [group growth](Maths/Reaction/IntermittentTail.lean) give the estimates. |
| §6, Lemma 3 | [IntermittentComparison](Maths/Reaction/IntermittentComparison.lean) proves the finite induction. [IntermittentPermanence](Maths/Reaction/IntermittentPermanence.lean) assembles `window_comparison` with the sufficient delay $d\tau$. |
| §7, Lemma 4 | [IntermittentAverage](Maths/Reaction/IntermittentAverage.lean) constructs the moving average and effective rates. [IntermittentPermanence](Maths/Reaction/IntermittentPermanence.lean) proves `weaklyReversible_intermittent_permanence` with instantaneous caps. |
| §8 | [Activity primitives](Maths/Reaction/IntermittentPrimitives.lean), [the new clock](Maths/Reaction/IntermittentClock.lean), [transport](Maths/Reaction/IntermittentTransport.lean) and [uniqueness](Maths/Reaction/IntermittentUniqueness.lean) recover the integrated theorem. |
| §9, four-complex cycle | [replay.lean](replay.lean) verifies the return paths, the conservation law, the span of the reaction vectors and the permanence statement on each open simplex. |

The four-species check proves the class is the full open simplex at fixed mass and applies Theorem 1 there. The reverse-order pulse calculation in §9 is a written example. Lean proves the almost-everywhere bounds and equation needed from Lemma 4. Continuity of the effective rates, the counterexamples, the periodic-orbit corollary and the extension to conservative ordinary endotactic networks are written arguments.

## Attribution

The paper describes the use of OpenAI Codex and makes no priority claim. See the [source notice](NOTICE.md) for the OpenAI affine construction, the mathlib contribution and the [vendor manifest](vendor/provenance.json). The vendored OpenAI code retains its [Apache 2.0 license](vendor/LICENSE-OpenAI).
