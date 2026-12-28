# Strong BSD in Lean

This Lake project contains the eleven solutions in [OpenAI Math family 387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md) and the modules they import. The project at the repository root still builds weak BSD, family 386. Both projects use module names beginning with `OAI`, so run Lake from this directory.

We compared all 18,121 imported files with the pinned source. The full Lean build and axiom checks are in progress. We have not run an independent Comparator check.

## Where to start

| Statement | Solution module | Declaration |
| --- | --- | --- |
| Elliptic curves over ℚ, starting from any Weierstrass equation | `OAI.NumberTheory.EllipticCurve.BSD.MinimalEquation` | `OAI.NumberTheory.EllipticCurve.BSD.strong_bsd` |
| Elliptic curves over ℚ, given finite generation of the rational points | `OAI.NumberTheory.EllipticCurve.BSD.FormalConjectures` | `WeierstrassCurve.Affine.Rat.strongBSD` |
| Abelian varieties over number fields | `OAI.AlgebraicGeometry.AbelianVariety.BirchSwinnertonDyer` | `OAI.AlgebraicGeometry.AbelianVariety.birchSwinnertonDyer` |

The [formula over ℚ](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/README.md#the-leading-coefficient-formula) gives the conventions for the height and the real period. The first theorem proves finite generation and the existence of a globally minimal equation. The second takes finite generation as a hypothesis.

The other eight results concern nonvanishing for abelian varieties, orders of vanishing of Artin twists, zeros of completed elliptic L-functions over ℚ, ranks of conjugate eigenforms, Sato–Tate for positive-dimensional abelian varieties, independence of connected monodromy groups, prescribed Tate–Shafarevich groups and a cyclotomic length formula. See the [module list](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/lean/OAI.lean) and the [eleven theorem names](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/lean/checks/Proof.lean).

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

The check requires a theorem at each name and rejects any dependency on an axiom outside `propext`, `Classical.choice` and `Quot.sound`. The eleven upstream reference statements in `ComparatorChallenges` each contain an intentional `sorry`. The solutions do not import those statements. A separate [Comparator](https://github.com/leanprover/comparator) run compares a statement with its solution. For example, with Comparator and its prerequisites installed, run `lake env comparator ComparatorChallenges/StrongBSD.json`.

On Linux, a full build can run out of memory mappings even when RAM is available. See [OpenAI’s note on mapped files](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/README.md#technical-note-mmap) if this happens.

## Source

OpenAI supplied the proofs, challenge statements and configurations under the Apache License 2.0. We copied those files, the license and the toolchain pin unchanged from <https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean>.

The local Lake configuration keeps Lean 4.34.1, the nine pinned Mathlib packages and the elaboration options used by these proofs. It omits dependencies of other families. The 18,097 upstream solution modules contain 3,577,472 lines. These counts exclude the local import list, the checks and the reference statements. They do not enter the weak BSD reduction table.

If you use these proofs, cite OpenAI Math family 387 and the exact revision you used. For the work of collecting and checking this subset, credit OpenAI Codex and Cinna Davis and cite <https://github.com/1337isnot1337/bsd-further> and <https://itsdavis.com/>.
