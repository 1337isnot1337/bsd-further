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
| [Intervals at conductors 389 and 5077](notes/descent-radii.md) | Both $`C_E/(\Omega_E\operatorname{Reg}_E)`$ and its reciprocal differ from 1 by less than $`10^{-90}`$ in the interval calculation. | The intervals allow a nonzero discrepancy. The odd part of the Tate–Shafarevich group remains undetermined by this argument. |

There is a concrete reason to keep the finite and real comparisons separate. Changing a denominator in [the Fricke calculation](notes/fricke.md) preserves every reduction under consideration while rescaling the real limit. The [symbol review](notes/symbols-audit.md) tracks the dependence on the choice of lift.

## Where to start

* [Three residues of one series](notes/affine-residues.md) express a quotient involving the analytic coefficient and the regulator. The [finite Fourier calculation](notes/adelic-translations-audit.md) identifies an arithmetic normalization. Showing that global continuation gives that normalization is open.
* [The twist average](notes/twists.md) expresses the coefficient through auxiliary curves under the stated hypotheses. [The Selmer calculation](notes/truncation.md) explains why a direct match of individual classes loses information. [Growing Kummer levels](notes/kummer-critical.md) introduce an additional term.
* [The integral determinant calculation](notes/leading-unit.md) proposes divisibility tests for Heegner moments. Its last comparison needs additional hypotheses. A prime-by-prime calculation still requires a link to the complex coefficient.
* [The construction over number fields](notes/descent.md) uses rank-zero and rank-one formulas for auxiliary curves to reach prescribed ranks in an extension. Its last section explains the obstruction to descending this argument to an arbitrary rational curve.

## Corrections and scope

The [heights note](notes/heights-lattice.md) corrects a torsion factor and an inequality. The [secant review](notes/secants-audit.md) gives counterexamples to extending a density estimate to shorter radii and to counting only rational tuples. The [local incidence review](notes/incidence-audit.md) covers three sections. It leaves the comparison of global residues open.

The [internal review](notes/LEDGER.md) records an earlier snapshot. Later work and the original exploratory arguments appear separately in the [index](INDEX.md). A proof label in a note refers to the argument under its stated hypotheses. These notes have no Lean verification or external referee report.
