# Strong BSD over the rationals

The [Lean theorem](../OAI/NumberTheory/BSD/WeakBSD.lean) concerns the order of vanishing of an elliptic curve’s L-function. The next question is the value of its first nonzero Taylor coefficient. **We have no proof of the general formula in rank two or higher.** These are working notes, with hypotheses and internal checks recorded alongside the arguments.

[Research overview](notes/PROGRESS.md) · [Index by topic](INDEX.md) · [Sources and assumptions](SOURCES.md) · [Reproduce the computations](checks/README.md)

## The missing equality

Let $`E/\mathbb Q`$ have rank $`r`$. Assume the order of vanishing at 1 is $`r`$ and the Tate–Shafarevich group is finite. For the uncompleted Hasse–Weil L-function with all finite factors, the remaining assertion is

```math
\underbrace{\frac{L^{(r)}(E,1)}{r!}}_{C_E}
=
\frac{\Omega_E\,\operatorname{Reg}_E\,\#\mathrm{Ш}(E/\mathbb Q)\,\prod_p c_p(E)}
     {|E(\mathbb Q)_{\mathrm{tors}}|^2}.
```

Here $`\Omega_E`$ integrates the absolute value of a minimal invariant differential over **all** real components. The regulator uses a basis of the full free part and the height $`\lim_{n\to\infty}4^{-n}h_x(2^nP)`$. The $`c_p`$ are the Tamagawa numbers.

Divide $`C_E`$ by the right side with the group order omitted. The resulting positive real number $`M_E`$ must equal that order. [Section 5c of the scale calculation](notes/scale-integral.md) separates the question into rationality of $`M_E`$ and equality of its valuations with those of the group order at every prime. Under the stated inputs, these two assertions together imply the formula by unique factorization. Neither has been established here in general.

## What the computations show

| Calculation | Result | Limit of the result |
| --- | --- | --- |
| [Modular symbols at a prime](notes/finite-tests.md) | All 108 comparisons at conductors 37, 389 and 5077 agree. Of these, 105 have a nonzero class. | A finite set of congruences leaves the real limit undetermined. |
| [Two primes at conductor 389](notes/mixed-tests.md) | All 528 pairs agree. There are 116 nonzero classes, of which 96 distinguish the sign. | The calculation covers the chosen points and primes. |
| [Quadratic characters](notes/shifted-moments.md) | All 1,047 twist tests agreed. Of the 114 tests that used a pairing on a plane, 54 gave a nonzero bit. | The tests use three fixed lists of rational points. The proposed comparison in general uses the rank-zero formula at two. |
| [Three quadratic fields at conductor 19040](cassels.md) | The proposed period argument gives exact ratios of 16, 256 and 9 to the rational leading term. A [three-descent](notes/cassels-three.md) gives two independent classes for the third field. | The normalized rational-field coefficient is within $`10^{-49}`$ of one. Its exact value and the full odd order remain open. |
| [A Selmer bound from one auxiliary prime](notes/prime-selmer.md) | The [table](checks/prime-selmer.csv) has witnesses for all 9,591 odd primes below 100,000 on the rank-two curve of conductor 19040. In [eleven cyclic fields](notes/prime-selmer-exact.md) of degrees 3 to 11, the predicted relative factor is one and the descent argument gives no new Sha. | The integral comparison needs review. The finite range leaves the absolute formula and larger primes open. |
| [Tame characters and a common determinant](notes/tame-bockstein.md) | At conductor 19040 all 9,591 tested primes give scalar two in the chosen normalization. The proposed argument carries that scalar to every allowed character at each tested prime. | This gives a finite congruence. The [unit argument](notes/tame-units.md) explains a limitation of norm comparisons. |
| [Two layers at conductor 19](notes/tame-norm-example.md) | For the twist by 4937 the proposed three-primary groups are pairs of cyclic factors of orders 3, 9 and 27. The normalized leading expression in degree nine is $`153161982^2`$. | The [elementary divisors](notes/tame-norm-bound.md) use the integral Selmer estimate and the rational rank-zero input. The lower bounds at 449 and 6317 also require [a comparison at weight one](notes/tame-hilbert.md). |
| [The cubic field of conductor 19](notes/tame-ramified.md) | For the twist by 793 the proposed order of Sha grows from 4 to 36. A local norm obstruction produces the first new class of order three. | The upper bound and exclusion of other odd parts use the integral character comparison. The rational rank-zero formula is also an input. |
| [The cubic fields at 37 and 157](notes/tame-cubic.md) | The normalized leading coefficient over the degree-nine compositum is 1,296 times the rational one. A second descent gives two factors of order four over one cubic field. | The proposed additional $`(\mathbb Z/3)^4`$ over the compositum and the exclusion of further odd parts use the integral character bound. |
| [Two cyclic extensions together](notes/tame-towers.md) | For the degree-6,561 compositum at 163 and 3079, the calculation gives a three-primary order of $`3^{304}`$ with 160 cyclic factors. | The comparison uses the integral Selmer bound. It concerns the relative valuation at three. |
| [The real cyclotomic tower at three](notes/cassels-cyclotomic-four.md) | Over the real degree-nine field of conductor 27, [the proposed formula](notes/cassels-cyclotomic-odd.md) gives a relative factor of nine and two new independent classes of order three. | The relative formula in the tower with rank six concerns the valuation at three after the first layer. |
| [The rank-two companion at conductor 39180545681760](notes/companion-three.md) | A conductor-27 character sum has valuation four. The proposed integral argument bounds the three-Selmer dimension by two. The [real coefficient](notes/cassels-companion-analytic.md) is within $`7.5\cdot10^{-22}`$ of one. | The Euler-system and period arguments need review. Exact equality and the arithmetic factors at primes at least five remain open. |
| [Two independent points at conductor 1088](notes/real-1088.md) | The normalized real quotient is within $`10^{-75}`$ of one. The [split moment](notes/determinant-example.md) is 4 modulo five. | The finite calculation uses a proposed cohomological argument for the five-primary conclusion. The interval leaves exact equality open. |
| [The field of twelfth roots of unity](notes/incidence-character-twelve.md) | A point and its three conjugates form an integral basis. The four rational twist lattices together have index 16. Their regulators multiply to the full field regulator. | The rank-four leading formula and triviality of Sha use the rational rank-one formula for each twist. |
| [Three fields and two twists](1088.md#three-fields-and-two-twists) | The proposed full formulas give ranks 2, 3 and 4 over fields of degrees 3, 5 and 7. The respective orders of Sha are 1, 4 and 4. | The arguments use split Gross–Zagier, an explicit point lattice and a descent at odd primes. For the original curve the comparisons still contain its rational leading coefficient. |
| [Rational two-torsion at conductor 1088](notes/tor-examples.md) | A [quartic symbol](notes/tor-colors.md) gives a pairing on a family of twists. Its predictions agree with 28 modular-symbol tests. | Under the exact low-corank input a specified family covers seven eighths of its signs. The original rank-two curve is outside the covered set. |
| [Three twists at conductor 767228811](notes/selmer-triangle.md) | The proposed rank-two example has two-primary group $`(\mathbb Z/2)^2`$. The enclosed $`C_E/(\Omega_E\operatorname{Reg}_E)`$ differs from four by less than $`10^{-90}`$. | The direct descent avoids rank-zero leading term inputs. Exact equality and the odd part remain open. |
| [Intervals at conductors 389 and 5077](notes/descent-radii.md) | Both $`C_E/(\Omega_E\operatorname{Reg}_E)`$ and its reciprocal differ from 1 by less than $`10^{-90}`$ in the interval calculation. | The intervals allow a nonzero discrepancy. The odd part of the Tate–Shafarevich group remains undetermined by this argument. |

There is a concrete reason to keep the finite and real comparisons separate. Changing a denominator in [the Fricke calculation](notes/fricke.md) preserves every reduction under consideration while rescaling the real limit. The [symbol review](notes/symbols-audit.md) tracks the dependence on the choice of lift.

## Where to start

* [Three residues of one series](notes/affine-residues.md) express a quotient involving the analytic coefficient and the regulator. The [finite Fourier calculation](notes/adelic-translations-audit.md) identifies an arithmetic normalization. Showing that global continuation gives that normalization is open.
* [Two sums on the cone](notes/circle.md) recover the analytic factor and the regulator in rank two. [Positive square tests](notes/spectrum-square.md) show how the analytic normalization can change while preserving every rational test. For the curve of conductor 389, [a count of rational abscissas](notes/flag-volume.md) has quadratic density $`C_E/(\Omega_E\operatorname{Reg}_E)`$. Computing that density from Sha remains open.
* [The local diagonal expansion](notes/incidence-diagonal.md) gives a positive factor on the real interval. The [complex zero calculation](notes/incidence-boundary.md) gives a natural boundary for the product under that expansion. The factor cancels in the three-residue quotient. [A separate spectral average](notes/incidence-rational-mean.md) recovers a regulator term after an explicit change of weights.
* [Four primes and one generator](notes/incidence-character-quartic.md) give a weighted average of rank-one regulators at conductor 19040 with limit $`\Omega_E/C_E`$, assuming the indicated prime estimate. The two limits must be taken in order. [A second approach](notes/incidence-character-derivative.md) uses low-rank formulas to recover the Taylor series from arithmetic data. Both leave the comparison with the original point lattice open.
* [The twist average](notes/twists.md) expresses the coefficient through auxiliary curves under the stated hypotheses. [The Selmer calculation](notes/truncation.md) explains why a direct match of individual classes loses information. [Growing Kummer levels](notes/kummer-critical.md) introduce an additional term.
* [The quadratic quotient](notes/shifted-moments.md) compares modular symbols with the finite regulator after projecting to signs. See the [denominator bounds](notes/quadratic-denominators.md) and the proposed [recovery of the two-Selmer group and its pairing](notes/selmer-recovery.md) from prime twists. The latter needs an ambient cohomology space and prescribed Frobenius elements.
* [Simultaneous rank-zero twists](notes/tame-triples.md) give families with an exact two-primary comparison over six cyclic fields under the stated low-rank inputs. [A transfer argument](notes/tame-binary.md) isolates a stronger requirement on the character ideals. [A construction with ramified primes](notes/tame-alternating.md) prescribes an alternating pairing using rational points and local duality.
* [The higher pairings](notes/cassels-matrix.md) use a proposed common presentation of the two-primary Selmer groups in a family of quadratic twists. [The field test](notes/cassels-field-test.md) asks for an asymptotic comparison of counts for two fixed curves. The passage from those counts to the predicted limit is open.
* [The integral determinant calculation](notes/leading-unit.md) proposes divisibility tests for Heegner moments. Its last comparison needs additional hypotheses. A prime-by-prime calculation still requires a link to the complex coefficient.
* [The conductor-1088 calculations](1088.md) connect the finite moment to an ordinary tower, to lattice indices and to two reconstructions of the complex analytic coefficient. The field comparisons leave a common factor over the rationals undetermined.
* [The construction over number fields](notes/descent.md) uses rank-zero and rank-one formulas for auxiliary curves to reach prescribed ranks in an extension. Its last section explains the obstruction to descending this argument to an arbitrary rational curve.

## Corrections and scope

The [heights note](notes/heights-lattice.md) corrects a torsion factor and an inequality. The [secant review](notes/secants-audit.md) gives counterexamples to extending a density estimate to shorter radii and to counting only rational tuples. The [local incidence review](notes/incidence-audit.md) covers three sections. It leaves the comparison of global residues open.

The [internal review](notes/LEDGER.md) records an earlier snapshot. Later work and the original exploratory arguments appear separately in the [index](INDEX.md). A proof label in a note refers to the argument under its stated hypotheses. These notes have no Lean verification or external referee report.
