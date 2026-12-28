# Strong Birch and Swinnerton-Dyer over the rationals

This overview records the approaches as of December 19, 2026. The [index](../INDEX.md) includes later work. The arguments use the [listed inputs](../SOURCES.md) as hypotheses.

> **December 27 update.** OpenAI’s [family 387](../OPENAI-387.md) gives the equality below in every rank. This snapshot preserves the earlier attempts to derive it independently.

## The precise target

For $`E/\mathbb Q`$ let $`r`$ be its rational rank. Use the uncompleted Hasse–Weil function with all finite factors, the full real period of a minimal differential, and the full free-lattice regulator. Put
```math
C_E=\frac{L^{(r)}(E,1)}{r!},\qquad
 M_E=\frac{ C_E\,|E(\mathbb Q)_{\rm tors}|^2}
 {\Omega_E\,\operatorname{Reg}_E\,\prod_p c_p(E)}.
```
The task is to prove
```math
M_E=\#\mathrm{Ш}(E/\mathbb Q).
```
Rank equality and finiteness give a positive real left side and a finite right side under the December inputs. The October exact formula supplies the equality in ranks zero and one. Under those inputs the missing comparison starts at rank two. Neither rationality of $`M_E`$ in general nor equality to the specified integer is proved here.

## Three coefficients of one series

The calculation in [`affine-residues.md`](affine-residues.md) uses three Laurent coefficients from the same count. Let $`T(u)`$ be the double height residue at $`a=b=1`$, $`R(u)`$ the incidence residue at $`s=2,\ a=b=u/2`$, and $`N(u)`$ the coefficient where three polar planes meet at $`a=u,\ b=s=1`$. With the constants of that note, we obtain
```math
\lim_{u\downarrow0}\frac{\kappa^3\ell_S}{2e^3}
                     \frac{T(u)^2}{N(u)R(u)}
               =\frac{\operatorname{Reg}_E}{|E(\mathbb Q)_{\rm tors}|^2 C_E}.
```
All ordinary zeta factors cancel identically in the quotient. The three coefficients are first calculated where $`\Re u`$ is large and then continued individually. The leading coefficient $`N(u)`$ can be calculated both from the rational directions in the split quadratic fibers and from a reflected sum over points. Both give weight one to a rational double root and weight two to a pair of distinct roots.

**The open step is an independent evaluation of that limit as $`1/(\Omega_E\prod_p c_p(E)\,\#\mathrm{Ш}(E))`$.** The quotient alone gives no count of the nontrivial locally soluble torsors.

## Two pencils on the same curve

Two distinct degree-two line bundles give an embedding in a product of two projective lines. The equation has degree two in each coordinate. We count pairs of directions, including those on the curve. The series has two height parameters $`a,b`$, a divisor parameter $`s`$, and a common invariant $`u=a+b+s-2`$.

1. At good odd primes, [`incidence-recursion.md`](incidence-recursion.md) constructs a formal local series satisfying both Fourier reflections and the divisor reflection. Its two angular averages recover the earlier single-pencil solutions with the same normalization. The weak residue at $`s=0`$ has constant density relative to the local incidence measure. The proof uses a coefficient recursion, duality on sublattices of a quadratic order, and an identity on the two sheets of a quadratic cover.
2. Section 7 of [`incidence-symmetrizer.md`](incidence-symmetrizer.md) bounds the coefficients by a polynomial times an exponential in the smallest of their three indices. The argument includes disks containing double roots. The global sum in [`incidence-tube.md`](incidence-tube.md) continues to $`\Re u>1,\ 1-\Re u<\Re a,\Re b<\Re u`$ after finitely many primes have been set aside. Both Fourier equations hold there. The divisor equation for the part off the curve has extra conditions on the angular tests.
3. On the curve, compositions of reflections translate points. In [`incidence-braid.md`](incidence-braid.md) canonical local heights give the exact shifted Gaussian sum. In [`adelic-translations.md`](adelic-translations.md) a Brauer class supplies the characters of a finite quotient of a Selmer group. Finite Fourier inversion gives the square root of its order as a multiplicity.
4. For fixed first direction the remaining quadratic algebra gives two Hecke functions. The polynomial correction and the sum over quadratic fields are in [`incidence-fibers.md`](incidence-fibers.md). The distinct rational roots require a contour shift in [`incidence-split.md`](incidence-split.md). A rational double root requires additive Poisson summation in [`incidence-double.md`](incidence-double.md). Together they continue the full series across the three-plane intersection when the first height exponent is large.

The comparison still missing is the absolute normalization of the rational point sum against the analytic residue. In particular, the finite Fourier matrix has been constructed separately. There is no proof that continuation of the global series implements that matrix or accounts for all of Sha. The local residue at $`s=0`$, the global incidence pole at $`s=2`$, and a boundary limit as $`u`$ tends to zero are three different operations.

## One series with two functional equations

A degree-two pencil on the curve gives a quadratic order for each reduced fiber. Count all its finite-index ideals and divide the ideal zeta function by the ordinary zeta function. On a totally real fiber the value at zero is zero unless both points are rational. For a rationally split fiber it is minus half the square root of the order discriminant. This turns a special value into a point count.

The following route through the notes gives the latest calculation.

1. The finite Fourier transform of the centered root counts has an exact formula at every good prime power. The local correction that also preserves the individual order equation satisfies an Askey–Wilson difference equation. A convergent series of continuous dual $`q`$-Hahn polynomials solves it.
2. The global calculation in [`global-reflections.md`](global-reflections.md) gives both functional equations on overlapping domains. Taking the residue at $`w=1`$ or specializing at $`s=0`$ gives two functions of $`u=w+s-1`$. They continue separately to $`\Re u>0`$.
3. The exact local ratio has two derivations, by changing the orthogonality measure and by comparing Laurent coefficients. In [`half-step.md`](half-step.md) the global ratio factors into alternating products of ordinary zeta functions and elliptic $`L`$-functions. Its poles at $`u=1/(4j)`$ accumulate at zero. Removing the oscillation and the exceptional factors gives a leading term proportional to $`u^{-r/2}/\sqrt{C_E}`$.
4. The point count has the same power of $`u`$. Their quotient gives the real limit in (10) of the half-step note. The remaining assertion is an independent evaluation of that limit using the **full** order of Sha. Indexing the locally soluble quadratic pencils uses only the classes killed by two.

An earlier Fourier correction gives a different series. Its larger convergence domain and the recovery of the dual height spectrum from oscillatory limits are in [`pencil-continuation.md`](pencil-continuation.md). Those estimates cannot automatically be applied to the modified series. For both families a direct meromorphic continuation through the common endpoint would encounter singularities.

## Further checks and reductions

* For the curves of conductors 389 and 5077, explicit descent and height bounds give the full point bases and trivial 2-primary Sha. The interval calculation bounds both $`|\Omega_E R_E/C_E-1|`$ and its reciprocal discrepancy by $`10^{-90}`$. An error interval around one cannot establish exact equality or rule out odd Sha.
* Under the additional Dirichlet and Dedekind zero hypotheses specified in [`prime-mean.md`](prime-mean.md), a derivative average can be restricted to primes with a prescribed Frobenius class. In the even-rank construction this retains a chosen nonzero 2-Selmer class. Multiquadratic extensions in [`double-theta.md`](double-theta.md) allow selected classes in Sha to become trivial and control the full free lattice. The original leading coefficient remains in the trivial constituent.
* There is a fixed tensor of rational functions representing the regulator. The transfer argument for such tensors in [`reciprocity.md`](reciprocity.md) does not yet apply to the modular-symbol expressions, which vary with the modulus.

## Comparisons using rational numbers

The most direct comparison here uses an ordinary logarithm on positive rational numbers on both sides. At every sufficiently large prime $`q`$ one can also reduce those same numbers modulo $`q`$.

* **Analytic calculation.** Set $`m=\lfloor q/\sqrt N\rfloor`$ and $`d=r-1`$. The sum
```math
\sum_{\substack{m<n\le m+q^2\\q\nmid n}}
           \frac{2S(n/q)}{d!\,n}\log^d\left(\frac{n\sqrt N}{q}\right)
```
tends to $`C_E/\Omega_E`$ with error $`O_{E,\epsilon}(q^{-1/4+\epsilon})`$. Here $`S`$ is the real modular symbol divided by the full real period. Fricke symmetry supplies the factor two. Two rational linear fractional functions in the boundary calculation give the same limit, with each slot reducing to $`n`$ modulo $`q`$.
* **Arithmetic calculation.** Take integer combinations of a basis of rational points whose reductions sum to the origin at $`q`$. A basis for these relations gives a determinant of ratios of ordinary point denominators. The corrected determinant of their real logarithms recovers the regulator, and reducing the ratios gives the finite Poincaré regulator with its index factor. These statements have separate proofs in the rational lift note.

The missing equality is the vanishing of the limit in equation (5) of [`fricke.md`](fricke.md). Matching reductions alone cannot establish it. Replacing $`2q^3`$ in the denominator of $`U(n)`$ in equation (4) there by $`tq^3`$ keeps every reduction and multiplies the analytic limit by $`t/2`$.

**Finite evidence.** With a factor of two clearing the symbol denominators, all 108 integral group-ring comparisons on the chosen point lists at conductors 37, 389 and 5077 passed. Of these, 105 gave nonzero classes. The calculation used rigorous interval enclosures to recover 5,500 modular-symbol entries and exact rational arithmetic for the points. At conductor 389 any one integer multiplier fitting all 43 tests must be congruent to 1 modulo $`832745376047944005847200`$. This is a congruence on a hypothetical multiplier, with no conclusion that the real ratio is an integer. The exact records are in [`finite-tests.tsv`](../checks/finite-tests.tsv). The separate large-prime quadratures use floating point.

**Uniqueness at increasing primes.** For any positive rank the orders of the arithmetic tensors tend to infinity in density by a calculation on the residual 1-motive. Under the additional Dedekind ERH input, even after omitting a proportion tending to zero of the primes in $`(X,2X]`$, the logarithm of the least common multiple of the remaining orders is at least $`X^\beta`$ for every fixed $`0<\beta<1/(2r+4)`$ and all sufficiently large $`X`$. This constrains the size of any ambiguity in a common rational coefficient. The argument in [`order.md`](order.md) does not assume a comparison with modular symbols.

There is also a result for a prescribed divisor. Given a fixed positive integer $`n`$, a positive lower density of primes have regulator order divisible by $`n`$, unconditionally. Under Dedekind ERH, for every fixed $`\delta>0`$ and sufficiently large $`X`$, each positive integer $`n\le X^{1/(2r+4)-\delta}`$ divides the order at some prime in $`(X,2X]`$. The prime can depend on $`n`$. See [`order-uniform.md`](order-uniform.md) for the stronger range and counts.

## Integral comparisons at products of primes

For even analytic rank at least two, the real modular-symbol element with the denominator $`2c_\phi`$ lies in the square of the integral augmentation ideal at every modulus prime to the conductor. Here $`c_\phi`$ is the integral differential multiplier of a rational modular parametrization. The proof in [`augmentation.md`](augmentation.md) uses the vanishing of that parametrization at every noncuspidal Fricke fixed point, obtained from two explicit complex multiplication representatives. It gives a rational lift with exact Fricke symmetry and no extra factor of two.

For the squarefree comparison defined by (1) and (5) in [`mixed-tests.md`](mixed-tests.md), the degree-$`r`$ identity follows from those on all divisors with at most $`r`$ prime factors. This includes the mixed term when $`r=2`$. At conductor 389, all 33 single primes from 7 through 151 and all 528 pairs passed for the specified point list and multiplier one. There were 116 nonzero mixed terms. Thus the comparison holds on every nonempty squarefree product of these primes. The products supply no additional independent data. The records are in [`mixed-tests.tsv`](../checks/mixed-tests.tsv).

In rank two, equations (8)–(11) of the same note match the finite and real normalizations as the number of primes grows. The unproved assertion is that the real limit in (11) vanishes. Changing the width of a real difference preserves even the entire family of finite comparisons and changes that limit.

## A restriction on a possible proof

There is one setting where finite comparisons force real equality. Take a homogeneous polynomial in the individual entries of the symmetric height matrix and logarithms of independent positive rationals. At finite primes replace the entries by the normalized Poincaré evaluations and the logarithms by residue exponents. If the same polynomial matches the arithmetic determinant on a positive proportion of primes in the sense of (4) of [`transfer.md`](transfer.md), it must be that determinant as a polynomial. With fixed inputs this uses ordinary Chebotarev. Under Dedekind ERH the argument also allows the inputs to vary from interval to interval within the size bounds there.

In particular a fixed polynomial in rational residues alone cannot do this. The analytic constructions above use new arguments at each prime. Neither the real limit nor the finite checks supply the common polynomial required by the theorem. The prescribed multiplier is also required in the finite tests.

## A comparison in terms of periods

Two calculations isolate the problem of rationality.

* **Analytic side.** For positive rank we construct holomorphic differentials on explicit cyclic covers of modular curves. Their integrals over closed rational cycles converge to $`C_E`$. For a multiple $`k`$ of the conductor, the error is asymptotic to
```math
\frac{16\pi}{(r-1)!}\sqrt{\frac{\sqrt{k/N}}{2}}
        (\log\sqrt k)^{r-1} e^{-4\pi\sqrt{k/N}}.
```
A separate construction uses one auxiliary prime per logarithm. Its products satisfy an exact averaging law, and the integrals along one path converge to $`C_E`$. The limiting values on other paths prove that no continuous density on the profinite coset space can give all these limits.
* **Arithmetic side.** A matrix of relative integrals and finite logarithms has determinant $`(\Omega_E/c_\infty)\operatorname{Reg}_E`$. Here $`c_\infty`$ counts real components. Under a separate period-orbit hypothesis, every polynomial in these entries that is linear in the first row, homogeneous of degree $`r`$ in the remaining rows together, and invariant under changing the third-kind differentials and adding the real period to the paths, gives a multiple of that determinant. With rational coefficients the multiplier is the value of the polynomial at the identity matrix. There is also a version with universal invariance and no period hypothesis.

The unresolved task is to obtain such a regular polynomial formula for the analytic limit, or another arithmetic evaluation of it. The determinant criterion alone does not give the polynomial or its value at the identity. Under the same period hypothesis, if strong BSD is true the answer is transcendental over the field of all the individual holomorphic periods used in the limit. Substitution of any finite number of those periods by algebraic operations would therefore fail.

The two-variable Eisenstein integral gives another precise target. In rank two with a negative auxiliary twist of rank zero, its normalized mixed pairing must equal $`2c_\infty B(E)B(E^D)`$, where $`B(A)=\operatorname{Reg}_A\#\mathrm{Ш}(A)\prod_p c_p(A)/|A(\mathbb Q)_{\rm tors}|^2`$. For a split auxiliary twist of rank one there is a different pairing available for every conductor.

## A common tensor for modular symbols and heights

Two different kinds of evaluation can be made on an explicit sum of tensors of cyclotomic units. Set $`e_a=(1-\zeta_q^a)/(1-\zeta_q)`$ and $`S(x)=\operatorname{Re}(2\pi i\int_{i\infty}^x f(z)\,dz)/\Omega_E`$, where $`f`$ is the normalized newform of $`E`$. Use a common denominator $`D`$ for these real modular symbols. Then
```math
\mathcal T_q=\sum_{1\le a<q}D S(a/q)e_a^{\otimes r}.
```
Reduction at the prime above $`q`$ gives the degree-$`r`$ multiplicative moment of the symbols exactly. A specific average of logarithms of conjugates divided by $`qD`$ recovers $`C_E/\Omega_E`$ with error $`O_{E,\epsilon}(q^{-1/4+\epsilon})`$. For the same logarithmic average a determinant of units constructed from denominators of rational multiples of a basis tends to $`\operatorname{Reg}_E`$. The desired real comparison is equation (7) of the cyclotomic note.

Section 6 explains why the reductions of this particular height approximation cannot supply the comparison uniformly. At a common prime with one fixed residue character and one fixed Frobenius test, the normalized finite height matrices can attain every symmetric matrix modulo $`j!`$, for arbitrarily large $`j`$. This holds while the real regulators agree in the limit. It makes a difference whether one uses these denominator reductions or the Poincaré extension itself.

The modular symbols in this construction also occur as coefficients of one fixed rational motivic class. The symbol-regulator and Sharifi notes give a proposed proof using Siegel units, elliptic pushforward and the Hecke comparison of Sharifi and Venkatesh. The ordinary real regulator of the class is $`L(E,2)\Omega_E/\pi`$ in the indicated normalization. The raw tower has first trace multiplier $`\#E(\mathbb F_\ell)`$. Specializing that tower after the inverse Tate twist changes the parity. The calculations at two and three in the modular-symbol note use additional determinant and residual assumptions. Their fixed-precision congruences do not evaluate the leading cofactor in characteristic zero.

## An arithmetic limit

For an even-rank curve, take rank-zero twists by positive squarefree integers $`n`$ which are 1 modulo a growing product of small primes. Weight each by
```math
\frac{\#\mathrm{Ш}(E^{(n)})}{\sqrt n\,|E^{(n)}(\mathbb Q)_{\rm tors}|^2}
 \prod_{p\mid n}\#E(\mathbb F_p)[2].
```
Use a normalized sum of these weights together with the square of a weighted point count on the original curve. The exponential of the smoothed logarithmic average in equation (1) of the twist note tends to $`M_E`$. The logarithmic error decreases faster than any fixed inverse power of the smoothing parameter under the stated inputs. For odd rank one can also use only rank-zero twists in the varying averages, with one fixed rank-one calibration. This construction uses low-rank BSD. The argument still needs an independent arithmetic evaluation of the limit.

The truncation calculation shows why directly matching Selmer classes is problematic. In the positive even-rank family, almost all the weight lies on twists whose 2-Selmer groups meet the original 2-Selmer group only in zero. Even retaining the part of each Sha killed by $`2^k`$ with $`k`$ up to a specified multiple of $`\log X/\log\log X`$ loses asymptotically all the weight. Here $`X`$ measures the twist parameter. This conclusion concerns the stated weighted family and truncation. It gives no upper bound on the full 2-primary part.

## A finite count and an exact rank-two check

The finite-duality note replaces the unknown order of Sha in a proposed limit by the size of a relaxed group of torsors and the image of rational points under simultaneous reduction. It gives a finite identity by Poitou–Tate duality. The asymptotic estimate in equation (2) of that note is the unproved assertion over the rationals.

For $`q=p^2`$, $`p\ge5`$ prime, the curve
```math
y^2=x^3+t(x^2-1)\quad\text{over }\mathbb F_q(t)
```
gives a direct test in rank two. A character sum gives $`L(s)=(1-q^{1-s})^2`$. The rational elliptic surface gives regulator $`(\log q)^2/4`$, trivial Sha and torsion, and component product four. The arithmetic volume equals the leading coefficient $`(\log q)^2`$. The second moment recovers the $`\sqrt 2`$ correction in the finite-product limit. The example uses standard elliptic-surface results independently of the general function-field BSD formula. It says nothing by itself about the missing estimate over the rationals.

## A result over number fields

Fix $`B:y^2=x^3+1`$. For each $`m\ge1`$, choose one field $`K`$ of degree $`3^m`$ as in the prescribed-ranks note. Under the October density and exact-formula results, **every rank from 0 to $`3^m`$** occurs with positive density and full BSD for the rational quadratic twists of $`B`$ over $`K`$. For $`K=\mathbb Q(\sqrt[3]{431})`$ the law among signed squarefree parameters ordered by absolute value is

| Rank over $`K`$ | Density with full BSD |
|---:|---:|
| 0 | 1/864 |
| 1 | 431/864 |
| 2 | 431/864 |
| 3 | 1/864 |

The field extension splits the problem into rational factors of ranks zero and one. A rational elliptic curve of rank at least two cannot be recovered as a missing factor by these product and isogeny identities alone. The last section gives a proof using the multiplicity of that curve in a product.

## What was checked

The [source list](../SOURCES.md) identifies the preprints used in the calculations. The single-prime and paired tests use interval enclosures for the modular symbols. The separate closed-period and large-prime examples use floating point. The notes have had internal checks only. The repository’s Lean theorem concerns the rank equality.

## Where each attempt stopped

| Approach | Result and remaining issue |
|---|---|
| Two quadratic pencils | The three local reflection equations have a common solution at good odd primes. The global continuation and the separately continued residues leave the small-$`u`$ normalization open. |
| Low-rank twists | An arithmetic expression for $`M_E`$. The identity of this average with the full Sha order needs a separate proof. |
| Selmer truncation | The weighted family usually loses the original classes. A comparison would have to control aggregate orders or other data. |
| Local volumes | Finite duality gives an exact identity. The rank-two function-field test works because the surface intersection lattice and Brauer group can be computed separately. |
| Smoothed prime powers | Explicit bounds for $`C_E`$ and a finite-sum criterion. The required arithmetic inequalities are still unproved. |
| Restriction of scalars | Exact formulas in prescribed ranks over number fields. The target rational curve's multiplicity prevents a formal descent. |
| Determinants | [The odd-prime argument](odd-prime.md) proposes a parity repair to the unit step under extra hypotheses. The general comparison with the complex leading term remains open. |
| Rational motivic class | The projected symbols are multiples of one class. Its noncritical regulator and its first trace do not determine the higher derivative at the central point. |
| Cyclotomic units | Both real terms admit one fixed prescription for averaging logarithms. The finite comparisons leave the real equality open. |
| Character counts | In rank two a secondary term and a second count using exact denominators have the predicted constants separately. Controlling contributions from proper divisors in the comparison remains necessary. |

The remaining targets include equation (4) of the Eisenstein comparison, equation (6) of the polynomial rigidity note together with its polynomial hypothesis, §4 of the twist note and §2 of the finite-duality note. A proof must derive one of them from arithmetic information independently of the desired equality. Substitution of the leading coefficient or an assumed determinant identity would be circular.
