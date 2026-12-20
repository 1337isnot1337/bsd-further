# Weak BSD reduction notes

This local experiment targets `WeierstrassCurve.Affine.Rat.weakBSD`. For every elliptic curve over the rationals the order of vanishing at one must equal the rank of the rational points. The original challenge, theorem name and three permitted axioms are unchanged.

The baseline is the part of OpenAI Math result 386 reachable from the solution at https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/lean

The first local commit contains that source unchanged. The pinned environment uses Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

## Measurements

| Source revision | Modules | Lines | Bytes | Lines removed |
| --- | ---: | ---: | ---: | ---: |
| Upstream subset, 8ba50cc | 14,694 | 2,088,968 | 80,121,115 | 0 |
| Main, ea30cbe | 14,574 | 2,058,399 | 78,859,531 | 30,569 (1.46%) |
| Experimental pruning, 0afb0d4 | 14,572 | 2,020,320 | 77,253,271 | 68,648 (3.29%) |

These are cumulative physical source counts, including blank lines and comments. Lake's import parser follows each local module once, starting at the comparator solution. Mathlib, tests, the separate challenge and build tools are excluded. The counts measure source length. They give no estimate of kernel term size or build time.

## Where the savings came from

* The new argument transports the local polynomials and compares multiplicative coefficients on prime powers. It reuses the modular form that supplied the continuation. The older geometric route to the coefficient identity falls outside the import graph.
* The rank argument uses the short-model point bound at the actual order of vanishing. This avoids passing through arbitrary smaller families, independence modulo torsion and several packaged versions of the two bounds. The analytic estimates can use a separate continuation witness for each proposed lower bound on the point rank.
* Inlining single-use proof applications in the lower-bound assembly reduces 754 declarations to 252 and 6,523 lines to 1,888. Shared arguments retain names. The 71.1% change applies to this assembly alone.
* The polynomial tactic uses one signed evaluation and direct identities in place of a general quadratic-extension evaluator. The two central modules went from 764 to 522 lines. Five affected files together lost 243 lines.
* A separate commit removed 1,368 imports. Each had an earlier retained import providing the same module through public edges with the required visibility.

The local branch `experiment/prune-unused` additionally drops 7,227 ordinary untagged lemmas, then bypasses two modules that no longer declare anything. A reverse-import scan checked for uses of each name in the same file or any downstream file, repeating after removals. An independent pass checked declaration boundaries, attributes and metaprogramming risks. Name lookup by generated code can escape this analysis. These edits are provisional until a replay succeeds.

## Verification boundary

No end-to-end build of the weak BSD solution or Comparator run has been completed. The unproved declaration in the separate comparator challenge is the original specification. It is never imported by the solution.

The local checks used the pinned Lean compiler directly with cached Mathlib artifacts. Lake resolved the target and sample imports with local package overrides. The clean Lake build commands below describe reproduction, and were not run end to end.

* The endpoint test makes modularity, the arithmetic result and the short-model lower bound explicit hypotheses. The checked proof used the real short-model construction and the actual continuation and prime-power lemmas. Its axiom report listed only propext, Classical.choice and Quot.sound. A separate check unfolded the target into the meromorphic continuation, agreement with the L-series for real part greater than 3/2 and the order equality.
* The assembly comparison expanded the original wrappers and checked expression equality for 252 types and proof bodies using 751 abstract provider signatures. A real-import comparison remains outstanding.
* The 99-module analytic subgraph compiled. The axiom checks on arithmetic_of_window, Radial.rankBound and Radial.ellipticRH returned the same three allowed axioms. These results still require their stated mathematical hypotheses.
* The arithmetic replay checked the 30 modules needed by Lamp, Cusp and Shoal, exercising 183 tactic calls. Six more identities from Endgame, Grotto and Turn passed in isolation. Those three entire modules were outside the replay. The seven sampled arithmetic declarations and six identities reported only propext, Classical.choice and Quot.sound.

## Reproduction

Run these from the checkout with its pinned toolchain. The first command needs only Lean. The focused checks need Mathlib. The wiring check expects the original OpenAI Lean directory in the environment variable `UPSTREAM_LEAN`.

```sh
lean --run checks/Closure.lean
lake exe cache get
scripts/check-endpoint.sh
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
