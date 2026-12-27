# Permanence of mass-action systems with intermittent reaction rates

**Theodore J Picou** · December 26, 2026 · Revised December 27, 2026

[Read the paper](proof.pdf) · [Typst source](proof.typ) · [Theorem 1 in Lean](ReadIntermittent.lean) · [Examples in Lean](replay.lean)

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

The [toolchain](lean-toolchain) pins Lean 4.34.1 and the [manifest](lake-manifest.json) pins mathlib and its dependencies. The default build checks 45 project modules, 35 vendored modules and both manuscript companions, then runs the audit in the root module. [Maths.lean](Maths.lean) audits every declaration in those imports and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

To replay the declarations through Lean's kernel after building, run this in the same directory. The four module prefixes cover the project, the vendored proofs and both companions. The pinned external dependencies are trusted imports.

```sh
lake env leanchecker -v Maths OAI ReadIntermittent replay
```

For a second check that starts with an empty kernel environment and replays the imported declarations too, run

~~~sh
lake env leanchecker --fresh -v Maths
~~~

On machines with limited memory, set the environment variable `LEAN_NUM_THREADS` to `2` before running the build and replay commands.

To rebuild the manuscript with Typst 0.15 and Libertinus Serif, run `typst compile --root . proof.typ` here.

## From statements to proofs

| Manuscript | Formal entry points in `Maths.Reaction` |
| --- | --- |
| §2, Theorem 1 | [IntermittentIntegrated](Maths/Reaction/IntermittentIntegrated.lean) proves `weaklyReversible_integrated_permanence`. [ReadIntermittent](ReadIntermittent.lean) checks the printed quantifiers with closed windows and supplies the constant schedule $k_e=\eta_e/\tau$. |
| §§3–4, Proposition 2 | [WeaklyReversiblePermanence](Maths/Reaction/WeaklyReversiblePermanence.lean) constructs the common positive-box absorber. [IntermittentAbsorption](Maths/Reaction/IntermittentAbsorption.lean) applies the certificate to an existing trajectory. [Source provenance](NOTICE.md) identifies the upstream affine construction. |
| §5 | [Global existence](Maths/Reaction/IntermittentGlobal.lean), [integrating factor](Maths/Reaction/IntermittentFactor.lean), [loss and production](Maths/Reaction/IntermittentProduction.lean) and [group growth](Maths/Reaction/IntermittentTail.lean) give the estimates. |
| §6, Lemma 3 | [IntermittentComparison](Maths/Reaction/IntermittentComparison.lean) proves the finite induction. [IntermittentPermanence](Maths/Reaction/IntermittentPermanence.lean) assembles `window_comparison` with the sufficient delay $d\tau$. |
| §7, Lemma 4 | [IntermittentAverage](Maths/Reaction/IntermittentAverage.lean) proves `window_average_exact` with the exact flux formula, continuous effective rates, pointwise box bounds and the differential equation at every forward time. [IntermittentPermanence](Maths/Reaction/IntermittentPermanence.lean) proves `weaklyReversible_intermittent_permanence` with instantaneous caps. |
| §8 | [Activity primitives](Maths/Reaction/IntermittentPrimitives.lean), [the new clock](Maths/Reaction/IntermittentClock.lean), [transport](Maths/Reaction/IntermittentTransport.lean) and [uniqueness](Maths/Reaction/IntermittentUniqueness.lean) recover the integrated theorem. |
| §9, four-complex cycle | [replay.lean](replay.lean) proves that the positive class is the entire open simplex at fixed mass and applies Theorem 1. With the [reverse pulses](Maths/Reaction/IntermittentPulses.lean), `IntermittentCycle.one_window_fails` gives a positive unit-mass trajectory with $D(2)>R D(1)$ for every proposed $R>0$. |
| §9, Corollary 5 | [IntermittentPeriodic](Maths/Reaction/IntermittentPeriodic.lean) proves `weaklyReversible_periodic_solution` and `endotactic_periodic_solution`. |
| §10, ordinary endotactic networks | [Endotactic](Maths/Reaction/Endotactic.lean) proves the direction criterion from weak reversibility and establishes strict drift. [IntermittentIntegrated](Maths/Reaction/IntermittentIntegrated.lean) proves `endotactic_integrated_permanence`. The [two-arrow example](replay.lean) has no return path and satisfies the broader criterion. |

## Formal verification

Section 10 of the revised paper lists the main Lean declarations. The standalone audit checks 1,426 declarations, including 1,092 theorems. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. All 83 modules passed kernel replay, and a second replay from an empty kernel included the external libraries.

The proof covers the continuity claim in Lemma 4, Corollary 5 and the ordinary endotactic extension. In §4 a single ascending reaction from a lower source dominates the combined downward flux. This gives the strict drift used to construct the positive-box absorber.

For periodic forcing, the coefficients may be periodic almost everywhere. Each reaction must have a positive finite integral over a period $T>0$. The conclusion gives a positive solution with $x(t+T)=x(t)$ at **every** forward time. Uniqueness of the periodic orbit, a least period of $T$ and attraction are outside this conclusion.

The formal proof uses one activity clock for every approximation. In that clock it adds a small positive constant to each rate. [Brouwer's theorem](Maths/Reaction/IntermittentBrouwer.lean) supplies a fixed point for the perturbed return map. Periodicity and the uniform permanence bound keep those fixed points in a common compact subset of the positive class. [Continuous dependence](Maths/Reaction/IntermittentDependence.lean) and [compactness](Maths/Reaction/IntermittentFixedLimit.lean) give a fixed point at zero perturbation. [Uniqueness after a time shift](Maths/Reaction/IntermittentPeriod.lean) gives the full periodic trajectory.

The [switching pair](Maths/Reaction/IntermittentSwitch.lean) in §1 shows how freezing the state misses flux and why a compact positive set can lose forward invariance. The [entry-time example](Maths/Reaction/IntermittentEntry.lean) in §2 rules out a single deadline for the entire open class, even at constant unit rates.

The [short pulses](Maths/Reaction/IntermittentShortPulses.lean) and [square-time pulses](Maths/Reaction/IntermittentSparse.lean) in §9 distinguish sliding activity bounds from infinite active time. The comparison with the cited definition of fairness remains a written argument.

## Attribution

The paper describes the use of OpenAI Codex and makes no priority claim. See the [source notice](NOTICE.md) for the OpenAI affine construction, the mathlib contribution, harfe’s MIT-licensed cubical fixed point proof and the [vendor manifest](vendor/provenance.json). The vendored OpenAI code retains its [Apache 2.0 license](vendor/LICENSE-OpenAI).
