# publicMaths

A collection of mathematical results, each with a complete written proof and, where possible, a machine-checked verification in [Lean 4](https://lean-lang.org/).

## Projects

| Project | Summary |
| --- | --- |
| [Grau Ribas's conjecture](grau-ribas-conjecture) · [Paper](grau-ribas-conjecture/proof.pdf) | Theodore J Picou proves $a_n\sim(2n/3)^{3/2}$ for [OEIS A113768](https://oeis.org/A113768) with an explicit rate, classifies the perfect cubes as powers of eight and gives a second-order expansion. Two distinct subsequential limits show that the $O(\sqrt n)$ remainder has sharp order. [Lean](grau-ribas-conjecture/GrauRibas/Spec.lean) verifies all four theorems. [AnTT](grau-ribas-conjecture/antt/) also checks the cube theorem. |

## Layout

Each project has its own folder with the following files.

- A `README.md` with the results and instructions for checking them.
- The paper as `proof.pdf` alongside its LaTeX source.
- For formalised results, a Lean project with pinned versions of Lean and mathlib.

To check a formalised project, follow the instructions in its README. A typical build uses

```sh
cd <project-folder>
lake exe cache get
lake build
```

## License

[MIT](LICENSE)
