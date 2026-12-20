# Checking the perfect cubes in AnTT

The [Lean theorem](../GrauRibas/CubeRoot.lean#L230) describes the sequence with $a_1=1$ and $a_{n+1}=a_n+\lfloor\sqrt[3]{a_n}\rfloor$ for $n\ge 1$. For **every** natural number $m$ it gives

$$
\left((\exists n>0,\ a_n=m)\land(\exists k\in\mathbb N,\ m=k^3)\right)
\quad\Longleftrightarrow\quad
\exists j\in\mathbb N,\ m=8^j.
$$

The positive-index condition excludes the auxiliary value $a_0=0$. The exponent $j=0$ includes the first term, $1$.

[check.sh](check.sh) translates the compiled proof of `GrauRibas.cubes_are_powers_of_eight` and its dependencies. This experiment covers Theorem 2 of the [paper](../proof.pdf) for the concrete sequence `GrauRibas.a`. The asymptotic results and the restatement for arbitrary sequences in `Spec.lean` remain separate Lean results.

## Result

**Both AnTT kernels passed.** The checker retained all 3,527 declarations in 160 translated modules. Each kernel checked 8,820 items including library support. Changing the conclusion to powers of seven produced a type mismatch, as expected.

Read the [recurrence](CubeRoot.antt#L68), the [theorem and final proof](CubeRoot.antt#L4577) or the [kernel statement and verification record](receipt.txt). The generated module imports the translated library, which the replay regenerates. The script compares both the module and the record byte for byte with the published files.

The theorem uses excluded middle (`Prim.Axiom.lem`) and a choice function (`ml.Base.Choice.eps`). AnTT reports that 2,668 of its 5,954 dependencies use native computation. The checker separately verifies the existence of a choice function under excluded middle and choice (`Prim.Axiom.ac`).

## Replay

From `grau-ribas-conjecture/` on a machine running Linux x86-64 containers, run

```sh
docker build -t grau-antt antt
docker run --rm --cpus=6 --memory=7g --memory-swap=7g -v "$PWD:/project:ro" grau-antt
```

These commands use Bash. Docker mounts the project read-only. The build downloads Lean and the run fetches the two repositories, Rust dependencies and cached mathlib imports. The container prints the verdict and removes its temporary files on exit. On Windows, clone the project normally and use Docker Desktop in Linux container mode. AnTT itself needs a Linux checkout because of reserved filenames and line endings.

For a native Linux run, install Lean 4.35.0, Rustup, Python 3.10 or newer, Git and the build tools listed in the [Dockerfile](Dockerfile). Run `bash antt/check.sh`. The script prints the directory containing the regenerated proof tree, the kernel statements and both verdicts. To reuse trusted build dependencies, pass a directory containing the pinned `rattle/` and `mathlib/` checkouts as the first argument. Each run creates a fresh Lean output directory and AnTT cache.

## What gets checked

1. The script checks the SHA-256 of the [original public source](https://github.com/tpicou/publicMaths/blob/451fee555e601db4cd1930011c52075c3d00b862/grau-ribas-conjecture/GrauRibas/CubeRoot.lean) with LF endings. The main project keeps Lean 4.34.1. The exporter needs 4.35.0, so this replay recompiles the same file with [mathlib 4.35.0](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679), replays the module in Lean’s kernel and prints the theorem’s axioms.
2. The [pinned translator](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/tools/translate) exports one named root. The [upstream checker](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/tools/check.py) requires it to survive elaboration, a final check without holes and a replay by both kernels. The script also requires empty lists of translation failures and omitted declarations.
3. [control.py](control.py) makes a separate copy of the generated declarations. It changes only the base $8$ to $7$ in the requested type, leaving the proof untouched. In fact, $7$ itself refutes that version. The test requires AnTT to reject the altered declaration. A crash, timeout or missing dependency fails the test.

AnTT checks the translated proposition. The correspondence between the two type theories still needs human review. The [upstream trust notes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/mathlib/TRUST.md) describe the encoding, native natural-number arithmetic and classical assumptions.
