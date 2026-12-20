# Weak BSD reduction notes

This project targets `WeierstrassCurve.Affine.Rat.weakBSD`. For every elliptic curve over the rationals the order of vanishing at one must equal the rank of the rational points. The original challenge, theorem name and three permitted axioms are unchanged.

The baseline is the part of OpenAI Math result 386 reachable from the solution at https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/lean

The first local commit contains that source unchanged. The pinned environment uses Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

## Measurements

| Source revision | Modules | Lines | Bytes | Lines removed |
| --- | ---: | ---: | ---: | ---: |
| Upstream subset, 8ba50cc | 14,694 | 2,088,968 | 80,121,115 | 0 |
| Main, ea30cbe | 14,574 | 2,058,399 | 78,859,531 | 30,569 (1.46%) |
| Shared prime densities, 0fc8dbb6 | 14,453 | 2,031,323 | 77,758,490 | 57,645 (2.76%) |
| Shared pricing formula, 5b50e122 | 14,359 | 2,017,245 | 77,203,280 | 71,723 (3.43%) |
| With source notices, d6e72c44 | 14,359 | 2,018,374 | 77,284,568 | 70,594 (3.38%) |

These are cumulative physical source counts, including blank lines and comments. Lake's import parser follows each local module once, starting at the comparator solution. Mathlib, tests, the separate challenge and build tools are excluded. The counts measure source length. They give no estimate of kernel term size or build time.

## Where the savings came from

* The new argument transports the local polynomials and compares multiplicative coefficients on prime powers. It reuses the modular form that supplied the continuation. The older geometric route to the coefficient identity falls outside the import graph.
* The rank argument uses the short-model point bound at the actual order of vanishing. This avoids passing through arbitrary smaller families, independence modulo torsion and several packaged versions of the two bounds. The analytic estimates now use the same modular continuation as the lower argument.
* At the first checkpoint, inlining single-use proof applications in the lower-bound assembly reduced 754 declarations to 252 and 6,523 lines to 1,888. Shared arguments retained names. The 71.1% change applies to this assembly alone.
* The polynomial tactic uses one signed evaluation and direct identities in place of a general quadratic-extension evaluator. At that checkpoint the two central modules went from 764 to 522 lines. Five affected files together lost 243 lines.
* An earlier commit removed 1,368 imports. Each had an earlier retained import providing the same module through public edges with the required visibility.
* The Chebotarev calculation uses the cyclic character estimate from modularity. Enlarging the finite quotient by a cyclotomic coordinate makes the exceptional part of each fiber arbitrarily small. The upper and lower estimates also share the short-interval Rankin bound.
* Two differences of the same integrated prime sum give the triangular weights for the upper bound. A bound on the first difference controls its Laplace transform. The analytic argument now continues the equation L′ = GL for the modular L-function, using the full Euler logarithm, including the bad primes.
* Both rank arguments can use the same existence theorem for arithmetic pricing tables. The upper proof chooses a Euclidean space of the required dimension, then reads the product formula from its table. This removes the second construction.
* The last row includes a one-line modification notice on each of 1,129 changed upstream modules.

## Verification boundary

No end-to-end build of the weak BSD solution or Comparator run has been completed. The unproved declaration in the separate comparator challenge is the original specification. It is never imported by the solution.

The local checks used the pinned Lean compiler directly with cached Mathlib artifacts. Lake resolved the target and sample imports with local package overrides. The clean Lake build commands below describe reproduction, and were not run end to end.

* The endpoint test makes modularity, the arithmetic result and the short-model lower bound explicit hypotheses. The checked proof used the real short-model construction and the actual continuation and prime-power lemmas. Its axiom report listed only propext, Classical.choice and Quot.sound. A separate check unfolded the target into the meromorphic continuation, agreement with the L-series for real part greater than 3/2 and the order equality.
* The assembly comparison expanded the original wrappers and checked expression equality for 252 types and proof bodies using 751 abstract provider signatures. It substitutes the new rational zeta input in the reference and expands the shared table proof. A comparison with real imports remains outstanding.
* At the first checkpoint the 99-module analytic subgraph compiled. The axiom checks on arithmetic_of_window, Radial.rankBound and Radial.ellipticRH returned the same three allowed axioms. These results still require their stated mathematical hypotheses.
* The arithmetic replay checked the 30 modules needed by Lamp, Cusp and Shoal, exercising 183 tactic calls. Six more identities from Endgame, Grotto and Turn passed in isolation. Those three entire modules were outside the replay. The seven sampled arithmetic declarations and six identities reported only propext, Classical.choice and Quot.sound.

* The 137-module dependency graph of logChebot compiled. All six axiom checks in the prime density test passed. The shared Rankin bound passed the two application tests and three axiom checks.
* Lean checked the revised scalar estimate, the triangular window bound and the continuation equation. The shared pricing construction passed a test with abstract board and table data. The concrete construction and its callers still need a replay.

## Reproduction

Run these from the checkout with its pinned toolchain. The first command needs only Lean. The focused checks need Mathlib. The wiring check expects the original OpenAI Lean directory in the environment variable `UPSTREAM_LEAN`.

```sh
lean --run checks/Closure.lean
lake exe cache get
scripts/check-endpoint.sh
lake build OAI.NumberTheory.BSD.RADCOM.ST.ChebotProof
lake env lean checks/Density.lean
lake build OAI.NumberTheory.RankCircuits.LT.Outer.Center OAI.NumberTheory.BSD.RADCOM.ST.Rankin.Atlas
lake env lean checks/Rankin.lean
lake build OAI.NumberTheory.RankCircuits.Analytic.HW
lake env lean checks/RankBound.lean
lake build OAI.NumberTheory.RankCircuits.XL.EC.Lamp OAI.NumberTheory.RankCircuits.XL.EC.Cusp OAI.NumberTheory.RankCircuits.XL.EC.Shoal
lake env lean -DautoImplicit=false checks/Arithmetic.lean
lake env lean -DautoImplicit=false checks/Identities.lean
lake env tools/check_join.sh "$UPSTREAM_LEAN" --wiring
```

The full replay requires the complete graph. The comparator also needs the upstream comparator tools installed.

```sh
lake build OAI.NumberTheory.BSD.WeakBSD
lake env lean checks/Proof.lean
lake env tools/check_join.sh "$UPSTREAM_LEAN"
lake env comparator ComparatorChallenges/BSD.json
```
