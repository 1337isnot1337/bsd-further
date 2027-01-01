# What OpenAI’s strong BSD proof changes here

OpenAI’s [December 25 release](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/history.md#december-25-2026), [merged December 27](https://github.com/openai/math/pull/11), gives the leading coefficient in every rank. Its [eight papers and eleven Lean challenges](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md) include separate results for elliptic curves over ℚ and abelian varieties over number fields. The mathematical discussion and the linked papers and challenges use this release.

The [family 387 Lean project](https://github.com/1337isnot1337/bsd-further/tree/main/strong-bsd/lean) builds separately from weak BSD. The [root verification record](https://github.com/1337isnot1337/bsd-further/blob/main/STATUS.md#verification-boundary) covers weak BSD. The deductions below assume the upstream statements and the stated normalizations.

## What we checked

### Current source

Of the 18,121 files imported in [PR #1196](https://github.com/1337isnot1337/bsd-further/pull/1196), 18,115 already matched OpenAI Math [a2bbc6fd](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean). OpenAI Codex and Cinna Davis copied the six revised proof files from that release in [PR #1802](https://github.com/1337isnot1337/bsd-further/pull/1802). The eleven challenge statements and their configurations are unchanged.

The Lean 4.34.1 build covered all 18,097 proof modules and the aggregate import. The first aggregate import failed while reading a compiled file. The five files for that module matched their recorded hashes. For the aggregate and both theorem checks, we used Lean’s heap reader for server, private and compiler data to stay within the host’s memory mapping limit. All eleven theorems passed the axiom check. The two earlier builds produced byte-identical reference files, so we used one set. All eleven theorem statements and the local definitions they use matched the compiled references. This structural comparison trusts the compiled files and shared libraries. It does not inspect proof bodies or replay proofs in an independent kernel.

The modularity proofs now use local lemmas for preservation of the norm and closedness of wild inertia. In the realization argument, two irreducible definitions keep the real operators and the relations modulo `m` abstract during kernel replay. The proofs use their defining equations when they need the underlying expressions.

### Original verification

For [0364b3e0](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean), we matched the Git blobs and modes of all 18,121 imported files to the upstream source. We compiled all 18,097 proof modules directly with Lean 4.34.1 using the project’s elaboration options. The local aggregate import compiled. Lean confirmed that each of the eleven named results is a theorem. For each theorem it reported exactly the three permitted axioms, `propext`, `Classical.choice` and `Quot.sound`.

We scanned each module’s private Lean data. The 773,095 constant records include generated helpers. We found no new axiom declarations, references to `sorry` or constants marked `unsafe`. All 522 records marked `partial` were generated implementations ending in `._unsafe_rec`. Of these, 411 implement total recursive definitions and 111 implement partial metaprograms.

For each of the eleven targets, we compared its type and the local definitions used in its statement with the compiled reference. All eleven matched. The reference files from two separate builds were byte-for-byte identical. This structural check trusts Lean’s compiled files and the shared libraries. Those checks did not include an independent Comparator comparison or a replay of the complete proofs in a fresh kernel.

## A second route to the rank equality

Write $`a(X)`$ for analytic rank and $`r(X)`$ for Mordell–Weil rank. The key step for this project is [`via_twists_ranks`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Interpolation/Relative.lean#L17-L40). For an elliptic curve $`E`$ over $`ℚ`$, it recovers the rank equality before computing individual leading coefficients.

Choose twists $`T_0,T_1`$ of $`E`$ with analytic ranks zero and one. Nonvanishing gives $`r(T_0)=0`$. Independently of $`E`$, fix the [auxiliary twists](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Star/Coupled.lean#L20-L21) $`F,G`$ of algebraic ranks zero and one used by [`PairLaw.via_ranks`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Interpolation/Pair.lean#L165-L194). Take $`X=E`$ or $`X=T_1`$. Each pair $`(X,T_0)`$ and $`(F,G)`$ consists of geometrically isomorphic curves and contains a rank-zero curve. The [relative comparison](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Interpolation/Pair.lean#L108-L138) applies to

```math
\frac{L(X,s)}{L(T_0,s)}
\left(\frac{L(F,s)}{L(G,s)}\right)^{r(X)}.
```

The algebraic ranks cancel. The comparison gives cancellation of the analytic orders too, so $`a(X)=r(X)(a(G)-a(F))`$. At $`X=T_1`$ the left side is 1. The two factors on the right are integers and the rank is nonnegative, so both factors equal 1. Substitution at $`X=E`$ gives $`a(E)=r(E)`$.

This argument relies on [the comparison](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Interpolation/PairLaw.lean) and on the existence of the twists. The [minimal-equation theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticCurve/BSD/MinimalEquation.lean#L72-L84) proves finite generation of the rational points. Given finite generation, the [Formal Conjectures theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticCurve/BSD/FormalConjectures.lean#L55-L72) supplies the meromorphic continuation and the equality of ranks required by weak BSD.

A possible simplification is to extract just the order identity from `PairLaw`, leaving aside its comparison of absolute leading coefficients. The [proof over ℚ](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticCurve/BSD/MinimalEquation.lean#L113-L117) already relates the internal L-series and rank to the elliptic-curve definitions. We have not isolated the shorter argument or counted its imports.

The [weak challenge](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/BSD.lean) and its [configuration](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/BSD.json) match the [local target](https://github.com/1337isnot1337/bsd-further/blob/main/ComparatorChallenges/BSD.lean) and [configuration](https://github.com/1337isnot1337/bsd-further/blob/main/ComparatorChallenges/BSD.json) byte for byte.

## What fixes the coefficient

For the [conductor-389 example](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/README.md), take $`F_0=E^{(-2)}`$ and $`F_1=E^{(-1)}`$ of ranks zero and one. The orders at 1 cancel as $`2+0-2=0`$, leaving

```math
\lim_{s\to1}\frac{L(E,s)L(F_0,s)}{L(F_1,s)^2}
=\frac{L''(E,1)}{2}\frac{L(F_0,1)}{L'(F_1,1)^2}.
```

Rank equality alone gives no value for this limit. The paper uses exact values at higher integers to compare the quotient with a ratio of arithmetic volumes. Once the two twist coefficients are known, the displayed identity determines $`L''(E,1)/2`$. The general Lean argument [calibrates the twists](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Interpolation/Calibration.lean#L26-L38), [compares the quotient](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Interpolation/Pair.lean#L213-L227) and [recovers the signed coefficient](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Interpolation/Finish.lean#L21-L23).

## Consequences for the calculations

Use the [full real period and height convention](README.md) and a basis modulo torsion. Put $`d=|E(\mathbb Q)_{\rm tors}|`$ and $`c=\prod_p c_p(E)`$. For $`r=r(E)`$, the [minimal-equation theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/StrongBSD.lean#L150-L174) gives

```math
M_E=\frac{L^{(r)}(E,1)d^2}{r!\,\Omega_E\operatorname{Reg}_E\,c}
=\#\mathrm{Ш}(E/\mathbb Q).
```

This supplies both rationality and every valuation in [§5c of the scale calculation](notes/scale-integral.md). It also explains exactly when the interval calculations determine an order. If $`|M_E-m|<1/2`$ for an integer $`m`$, integrality forces $`M_E=m`$. A regulator computed on a sublattice of index $`j`$ is too large by $`j^2`$, so the basis checks matter.

Each row assumes the linked note’s rank, lattice, local factors and error bounds. The last column uses family 387. Each link specifies the model.

| Conductor | Rank | $`d^2/c`$ | Bound on $`\lvert M_E-m\rvert`$ | Implied Sha order $`m`$ |
| --- | ---: | ---: | ---: | ---: |
| [389](notes/descent-radii.md) | 2 | 1 | $`10^{-90}`$ | 1 |
| [1088](notes/real-1088.md) | 2 | 1 | $`10^{-75}`$ | 1 |
| [5077](notes/descent-radii.md) | 3 | 1 | $`10^{-90}`$ | 1 |
| [19040](notes/cassels-full-analytic.md) | 2 | 1 | $`10^{-49}`$ | 1 |
| [767228811](notes/selmer-triangle.md) | 2 | 1 | $`10^{-90}`$ | 4 |
| [39180545681760](notes/cassels-companion-analytic.md) | 2 | $`1/16`$ | $`7.5\cdot10^{-22}`$ | 1 |

For the [three quadratic fields above the curve of conductor 19040](cassels.md), the rational value 1 fixes the common scale. Assuming the proposed ratios and matching the number-field period and regulator, the orders over $`\mathbb Q(\sqrt D)`$ are 16, 256 and 9 for $`D=4822161,86367369,15121`$, respectively. These orders alone do not determine the elementary divisors.

### Limits

The notes use $`\mathcal X`$ for Sha and sometimes write $`B_E`$ or $`\mathcal B_E`$ for $`M_E`$. Under the hypotheses of each calculation, substituting $`M_E/|\mathcal X|=1`$ gives the following values.

| Calculation | Limit |
| --- | --- |
| [Selmer coverings, (2)](notes/incidence-character-diagonal.md) | $`Z_{n!,k(n)}\to\Omega_E`$ |
| [Rational abscissas at 389, (1)](notes/flag-volume.md) | $`N(X)/X^2\to1`$, using the 389 interval above |
| [Two denominators at 19040, (10)](notes/rational-torsor-mean.md) | $`Z_n(w_*)\to\pi^3/(2\sqrt{17})`$ |
| [Congruence classes at 19040, (2)](notes/incidence-character-pencil-modular-transfer.md) | $`V_T(2)/2-V_T(1)\to\pi/(280\sqrt{17})`$ |

An independent proof by counting would have to evaluate the limit without substituting BSD. The [finite checks](checks/README.md) test identities used in the calculations. They cannot establish the limits.

## Lean statements and proofs

The challenge files specify the targets. Each JSON file names the matching proof module and permitted axioms.

| Challenge | Proof | Scope |
| --- | --- | --- |
| [StrongBSD](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/StrongBSD.lean#L153-L174) · [JSON](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/StrongBSD.json) | [`strong_bsd`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticCurve/BSD/MinimalEquation.lean#L72) | Proves finite generation and finiteness of Sha over ℚ. The formula works for every global minimal equation and every basis modulo torsion. |
| [FCStrongBSD](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/FCStrongBSD.lean#L211-L223) · [JSON](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/FCStrongBSD.json) | [`strongBSD`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticCurve/BSD/FormalConjectures.lean#L56) | The Formal Conjectures version assumes finite generation, proves finiteness of Sha and expresses the coefficient using meromorphic continuation. |
| [NumberFieldBSD](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/NumberFieldBSD.lean#L626-L631) · [JSON](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/NumberFieldBSD.json) | [`birchSwinnertonDyer`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianVariety/BirchSwinnertonDyer.lean#L15) | For $`A/K`$ the [denominator](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/NumberFieldBSD.lean#L599-L602) uses the torsion orders of $`A`$ and its dual. The [continuation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/README.md) covers $`\Re s>1`$ and a neighborhood of 1. Global continuation is a separate question. |
| [EquivariantBSDRank](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/EquivariantBSDRank.lean#L180-L189) · [JSON](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/EquivariantBSDRank.json) | [`equivariant_bsd_rank`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/EquivariantBSDRank.lean) | The Lean challenge gives orders of Artin twists. The [paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/README.md) goes further on coefficients. The [internal proof](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/P8/ComparatorArtin.lean#L27-L49) establishes a [phase identity](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/P8/ArtinTwists.lean#L56-L74) that expresses the phase of the leading coefficient as the exponential of −i times the integral of the imaginary part of a logarithmic derivative. |

The [Kato challenge](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/KatoMainConjecture.lean#L757-L774) establishes the existence of a global minimal integral model for every elliptic curve over ℚ. For each such model and every prime p, including 2, the period law determines the zeta classes after inverting p. For every Galois-stable lattice, the theorem gives containment and equality of lengths at height-one primes that do not contain 2. [Identifying Kato’s original classes](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md) uses comparisons outside Lean. The [local odd-prime arguments](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/notes/three-bound.md) retain their own hypotheses.
