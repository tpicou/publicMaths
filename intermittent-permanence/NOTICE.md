# Source provenance

The [source manifest](vendor/provenance.json) records 34 mathematical modules from
[OpenAI's mass-action project](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/MassAction).
They supply the affine construction, cut-flux estimates, polyhedral geometry
and small-parameter estimates used for positive rate boxes. These sources
retain the [Apache License 2.0](vendor/LICENSE-OpenAI).

The proof text is unchanged. Modules that imported the full Mathlib library
now use the local [Imports module](vendor/OAI/Analysis/MassAction/Imports.lean),
which contains only import statements. Modules with specific imports keep
them. The manifest records each adaptation, the upstream Git object and
SHA-256 digests for the upstream and distributed sources. The distributed
files use LF line endings.

The measurable-time existence argument in
[MeasurableExistence.lean](Maths/Reaction/MeasurableExistence.lean)
adapts the integral-operator construction of Yury Kudryashov and Winston Yin in
[mathlib's Picard–Lindelöf development](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/ODE/PicardLindelof.lean)
(Apache-2.0). It uses the same complete function space and fixed-point
infrastructure with almost-everywhere bounds and path integrability.
The [Lake manifest](lake-manifest.json) pins all external dependencies.

## Brouwer fixed point theorem

The three files in [IntermittentBrouwer](Maths/Reaction/IntermittentBrouwer)
adapt the cubical Sperner lemma and its application to the unit cube from
[harfe's fixed-point formalization](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c).
Each file identifies the upstream source, carries its MIT license and
copyright notice, and describes the changes for Lean 4.34.1.
The [extension to compact convex sets](Maths/Reaction/IntermittentBrouwer.lean)
uses nearest-point projection and allows sets of lower affine dimension.
