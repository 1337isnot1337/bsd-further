# Strong BSD in Lean

This Lake project contains the eleven solutions in [OpenAI Math family 387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md) and the modules they import. The project at the repository root still builds weak BSD, family 386. Both projects use module names beginning with `OAI`, so run Lake from this directory.

The 18,121 imported files now come from [a2bbc6fd](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean). Six proof files changed. The build, axiom checks and statement comparisons for this revision are pending.

The following results refer to [0364b3e0](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean). We compiled all 18,097 proof modules and the local import list with Lean 4.34.1. The axiom check passed for all eleven theorems. A structural comparison matched each of the eleven theorem statements and the local definitions it uses to the corresponding compiled reference. The [verification notes](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/OPENAI-387.md) describe the checks and their limits.

## Where to start

| Statement | Solution module | Declaration |
| --- | --- | --- |
| Elliptic curves over ℚ, starting from any Weierstrass equation | `OAI.NumberTheory.EllipticCurve.BSD.MinimalEquation` | `OAI.NumberTheory.EllipticCurve.BSD.strong_bsd` |
| Elliptic curves over ℚ, given finite generation of the rational points | `OAI.NumberTheory.EllipticCurve.BSD.FormalConjectures` | `WeierstrassCurve.Affine.Rat.strongBSD` |
| Abelian varieties over number fields | `OAI.AlgebraicGeometry.AbelianVariety.BirchSwinnertonDyer` | `OAI.AlgebraicGeometry.AbelianVariety.birchSwinnertonDyer` |

The [formula over ℚ](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/README.md#the-leading-coefficient-formula) gives the conventions for the height and the real period. The first theorem proves finite generation and the existence of a globally minimal equation. The second takes finite generation as a hypothesis.

The [import list](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/lean/OAI.lean) and [axiom check](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/lean/checks/Proof.lean) give all eleven module and theorem names. The remaining eight statements are listed below.

| Reference statement | Scope |
| --- | --- |
| [AbelianVarietyLFunctionNonvanishing](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/AbelianVarietyLFunctionNonvanishing.lean) | The Hasse–Weil L-function of an abelian variety over a number field has no zeros for Re(s) > 1. |
| [EquivariantBSDRank](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/EquivariantBSDRank.lean) | For an abelian variety A over a number field K, a finite Galois extension F/K and a finite-dimensional complex Artin representation, the order at 1 of the twisted L-function equals the dimension of the space of equivariant maps from the representation to ℂ ⊗ℤ A(F). |
| [EllipticCurveRiemannHypothesis](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/EllipticCurveRiemannHypothesis.lean) | For an elliptic curve over ℚ, every zero of the completed L-function lies on Re(s) = 1. |
| [ConjugateEigenformRanks](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/ConjugateEigenformRanks.lean) | The Galois conjugates of a normalized weight-two cuspidal eigenform have the same analytic rank. |
| [SatoTate](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/SatoTate.lean) | Normalized Frobenius classes of a positive-dimensional abelian variety over a number field satisfy Sato–Tate equidistribution. |
| [MonodromyIndependence](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/MonodromyIndependence.lean) | For compatible weighted semisimple ℓ-adic realizations over a number field, the abelian parts are compatible and the connected monodromy groups are isomorphic. If the first group’s defining representation is irreducible, the groups are conjugate in GLₙ(ℂ). |
| [PrescribedSha](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/PrescribedSha.lean) | Every finite abelian p-group occurs as the full p-primary part of the Tate–Shafarevich group of an abelian variety over ℚ. |
| [KatoMainConjecture](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/KatoMainConjecture.lean) | Every elliptic curve over ℚ admits a global minimal integral model. For every prime p, including 2, the period law determines the zeta classes after inverting p. Every Galois-stable lattice satisfies the containment and length formula at height-one primes away from 2. |

## Build and check

With Elan installed, run this from a Git checkout to fetch the Mathlib cache and test the setup on one small module.

```sh
cd "$(git rev-parse --show-toplevel)/strong-bsd/lean" &&
  lake exe cache get &&
  lake build OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
```

At `0364b3e0`, the first elliptic-curve solution alone reached 15,523 of the 18,097 local proof modules. On Linux, a large build can run out of memory mappings even when RAM is available. See [OpenAI’s note on mapped files](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/README.md#technical-note-mmap).

To build that solution, run

```sh
cd "$(git rev-parse --show-toplevel)/strong-bsd/lean" &&
  lake build OAI.NumberTheory.EllipticCurve.BSD.MinimalEquation
```

To build all eleven solutions and check the axioms of their named theorems, run

```sh
cd "$(git rev-parse --show-toplevel)/strong-bsd/lean" &&
  lake build &&
  lake env lean -DautoImplicit=false checks/Proof.lean
```

Expect one report per theorem. The first of the eleven names is `OAI.NumberTheory.EllipticCurve.BSD.strong_bsd`. A report for `WeierstrassCurve.Affine.Rat.weakBSD` means you ran the root project’s check. The strong BSD check requires a theorem at each name and rejects dependencies on axioms outside `propext`, `Classical.choice` and `Quot.sound`.

## Compare statements separately

The upstream reference statements in `ComparatorChallenges` each contain an intentional `sorry`. The solutions do not import them. The axiom check above does not compare theorem statements.

For an independent comparison, start in a clean environment and follow the [standalone Comparator instructions](https://github.com/leanprover/comparator) for installation and sandboxing before compiling any solution. Use the family 387 project directory and pass the JSON file for the statement you want to compare. For example, the minimal-equation statement uses `ComparatorChallenges/StrongBSD.json`. The [challenge directory](https://github.com/1337isnot1337/bsd-further/tree/main/strong-bsd/lean/ComparatorChallenges) contains the other ten configurations. See [OpenAI’s comparison guide](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/README.md) for a sample invocation.

## Source

OpenAI supplied the proofs, challenge statements and configurations under the Apache License 2.0. We copied those files, the license and the toolchain pin unchanged from <https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean>.

The local Lake configuration keeps Lean 4.34.1, the nine pinned Mathlib packages and the elaboration options used by these proofs. It omits dependencies of other families. The 18,097 upstream solution modules contain 3,577,491 lines. These counts exclude the local import list, the checks and the reference statements. They do not enter the weak BSD reduction table.

If you use these proofs, cite OpenAI Math family 387 and the exact revision you used. For the work of collecting and checking this subset, credit OpenAI Codex and Cinna Davis and cite <https://github.com/1337isnot1337/bsd-further> and <https://itsdavis.com/>.
