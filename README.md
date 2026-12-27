# publicMaths

A collection of mathematical results, each with a complete written proof and, where possible, a machine-checked verification in [Lean 4](https://lean-lang.org/).

## Projects

| Project | Summary |
| --- | --- |
| [Intermittent permanence](intermittent-permanence) · [Paper](intermittent-permanence/proof.pdf) | Can all species survive when individual reactions repeatedly switch off? For conservative weakly reversible mass-action systems, Theodore J Picou proves a uniform eventual lower bound under two-sided bounds on each reaction's activity in every sliding window. [Lean](intermittent-permanence/ReadIntermittent.lean) checks the theorem, including unbounded rate peaks, global existence and uniqueness. It also checks the extension to ordinary endotactic networks and [periodic solutions](intermittent-permanence/Maths/Reaction/IntermittentPeriodic.lean). |
| [Grau Ribas's conjecture](grau-ribas-conjecture) · [Paper](grau-ribas-conjecture/proof.pdf) | Theodore J Picou proves $a_n\sim(2n/3)^{3/2}$ for [OEIS A113768](https://oeis.org/A113768) with an explicit rate, classifies the perfect cubes as powers of eight and gives a second-order expansion. Two distinct subsequential limits show that the $O(\sqrt n)$ remainder has sharp order. [Lean](grau-ribas-conjecture/GrauRibas/Spec.lean) verifies all four theorems. [AnTT](grau-ribas-conjecture/antt/) also checks the cube theorem. |

## Layout

Each project has its own folder with the following files.

- A `README.md` with the results and instructions for checking them.
- The paper as `proof.pdf` alongside its LaTeX or Typst source.
- For formalised results, a Lean project with pinned versions of Lean and mathlib.

Each project README gives its verification instructions. For example, to check intermittent permanence from the repository root, run

```sh
cd intermittent-permanence
lake exe cache get
lake build
```

## License

[MIT](LICENSE). The intermittent permanence project includes [third-party sources](intermittent-permanence/NOTICE.md) under [Apache 2.0](intermittent-permanence/vendor/LICENSE-OpenAI) and [MIT](intermittent-permanence/Maths/Reaction/IntermittentBrouwer/CubicalPrep.lean).
