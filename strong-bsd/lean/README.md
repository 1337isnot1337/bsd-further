# Strong BSD in Lean

This Lake project contains the eleven solutions in [OpenAI Math family 387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md) and the modules they import. The project at the repository root still builds weak BSD, family 386. Both projects use module names beginning with `OAI`, so run Lake from this directory.

## Where to start

| Statement | Solution module | Declaration |
| --- | --- | --- |
| Elliptic curves over ℚ, with a minimal equation | `OAI.NumberTheory.EllipticCurve.BSD.MinimalEquation` | `OAI.NumberTheory.EllipticCurve.BSD.strong_bsd` |
| Elliptic curves over ℚ, given finite generation of the rational points | `OAI.NumberTheory.EllipticCurve.BSD.FormalConjectures` | `WeierstrassCurve.Affine.Rat.strongBSD` |
| Abelian varieties over number fields | `OAI.AlgebraicGeometry.AbelianVariety.BirchSwinnertonDyer` | `OAI.AlgebraicGeometry.AbelianVariety.birchSwinnertonDyer` |

The [guide](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/OPENAI-387.md) explains the normalization of the height and the real period. The other eight solutions cover nonvanishing, Artin twists, zeros of elliptic L-functions, conjugate eigenform ranks, Sato–Tate, monodromy, prescribed Tate–Shafarevich groups and the cyclotomic length formula. The [import list](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/lean/OAI.lean) gives their module names.

## Build and check

From a checkout of this repository with Elan installed, build one solution first.

```sh
cd "$(git rev-parse --show-toplevel)/strong-bsd/lean"
lake exe cache get
lake build OAI.NumberTheory.EllipticCurve.BSD.MinimalEquation
```

To build all eleven solutions and check the axioms of their named theorems, stay in the same directory and run

```sh
lake build
lake env lean checks/Proof.lean
```

The check fails if any theorem depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`. The eleven upstream reference statements in `ComparatorChallenges` each contain an intentional `sorry`. The solutions do not import those statements. A separate [Comparator](https://github.com/leanprover/comparator) run compares a statement with its solution. For example, with Comparator and its prerequisites installed, run `lake env comparator ComparatorChallenges/StrongBSD.json`.

## Source

OpenAI supplied the proofs, challenge statements and configurations under the Apache License 2.0. We copied those files, the license and the toolchain pin unchanged from <https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean>.

The local Lake configuration keeps Lean 4.34.1, the nine pinned Mathlib packages and the elaboration options used by these proofs. It omits dependencies of other families. The 18,097 upstream solution modules contain 3,577,472 lines. These counts exclude the local import list, the checks and the reference statements. They do not enter the weak BSD reduction table.

If you use these proofs, cite OpenAI Math family 387 and the exact revision you used. For the work of collecting and checking this subset, credit OpenAI Codex and Cinna Davis and cite <https://github.com/1337isnot1337/bsd-further> and <https://itsdavis.com/>.
