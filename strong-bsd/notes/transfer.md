# Testing a polynomial in heights and rational logarithms

> [Check of the symbol identities](symbols-audit.md). An integral congruence does not control the real logarithm of a lift. The transfer result requires a fixed polynomial as the prime varies.

The finite determinant tests can distinguish more than a rational multiplier. Here the variables are the **individual** entries of a symmetric height matrix and any small list of rational logarithms. A polynomial chosen before the test prime may change with the scale. We give a criterion under which the finite tests determine the entire polynomial, with no conjecture about algebraic independence of real heights. This also rules out a family of comparisons that use rational numbers alone.

## 1. Statement

Use the Poincaré lifts $`W_{ij}`$ of [`rational.md`](rational.md) attached to a free basis $`P_i`$ of an elliptic curve over $`\mathbb Q`$ of rank $`r\ge1`$, with fixed common multiplier $`b>0`$. Write $`h_q=\#E(\mathbb F_q)`$. At each sufficiently large prime $`q`$, and for each odd prime $`\ell\mid q-1,\ \ell\nmid h_q`$, let $`\lambda:\mathbb F_q^\times\to\mathbb F_\ell`$ be a surjective additive exponent. Use
```math
H_{ij}(q,\ell)=h_q^{-1}\lambda(\operatorname{red}_q([h_q]W_{ij})),\qquad
  z_a(q,\ell)=\lambda(\operatorname{red}_q a).
```
Here $`a`$ is a positive rational $`q`$-unit. The point in the first reduction lands in the torus since its base point vanishes. Use only $`i\le j`$ as independent coordinates.

**Theorem.** Assume ERH for Dedekind zeta functions. Fix $`0<c<1/2,\ A\ge1`$ and a degree $`m\ge1`$. At each $`X`$ take multiplicatively independent positive rationals $`a_1,\ldots,a_s`$ with
```math
s=o(\log X/\log\log X),\qquad \log\operatorname{ht}(a_i)\le X^c
```
where the height is the maximum of numerator and denominator. Take a nonzero homogeneous polynomial $`F_X`$ of degree $`m`$ with integer coefficients in the $`r(r+1)/2+s`$ variables, each coefficient of absolute value at most $`\exp((\log X)^A)`$. The list and polynomial may depend on $`X`$, and must be common to the test primes at that scale.

Then only $`o(X/\log X)`$ primes $`X<q\le2X`$ pass the simultaneous tests
```math
F_X\big(H(q,\ell),z_{a_1}(q,\ell),\ldots,z_{a_s}(q,\ell)\big)=0
       \quad\text{for every odd }\ell\mid q-1,\ \ell\nmid h_q.        \tag{1}
```
Discard primes where any input is undefined. They already number $`o(X/\log X)`$. Changing $`\lambda`$ scales the value by a nonzero scalar, so the tests are unambiguous. In particular, two polynomial expressions in this range agreeing for all the tests at a fixed positive proportion of the primes must be identical for all sufficiently large such scales.

For a **fixed** finite list and polynomial, the density-zero conclusion is unconditional.

## 2. The random coordinates in a finite Galois group

Fix a large $`\ell`$, initially with no $`X`$ involved. Use the residual representation of the 1-motive of [`order-uniform.md`](order-uniform.md), with blocks
```math
\begin{pmatrix}\chi I_r&L&K\\0&T&U\\0&0&I_r\end{pmatrix},
                \qquad \chi=\det T.
```
Adjoin $`\ell`$-th roots of the rationals and work in the joint image. On the subgroup $`\chi=1`$ the rational Kummer coordinates are homomorphisms to $`\mathbb F_\ell(1)`$, and the toric matrix on the open condition $`\det(T-I)\ne0`$ is
```math
H=K-L(T-I)^{-1}U.                         \tag{2}
```
Indeed at a Frobenius element this is toric elimination of the elliptic rows in the finite Kummer presentation (9) of [`symbols.md`](symbols.md). Equivalently, adjust a vector of prescribed last coordinates so that the elliptic part of its difference under $`g-I`$ vanishes. The remaining toric difference is (2). Multiplying the lift by $`h_q`$ gives the torus point in §1, and one divides by $`h_q`$ in $`\mathbb F_\ell`$. The torus Kummer map is $`x\mapsto x^{(q-1)/\ell}`$, giving a common exponent convention for both kinds of coordinates.

Under conjugation all these coordinates scale by the same cyclotomic scalar. When $`g`$ is replaced by another generator $`g^u`$ of its cyclic subgroup, the condition on $`T-I`$ is unchanged, and all the coordinates scale by $`u`$ modulo $`\ell`$. For (2), the adjusted vector has toric difference fixed by $`g`$, so telescoping proves this rule. If $`\ell\mid u`$ with $`u`$ coprime to the order of $`g`$, the toric differences and rational coordinates were all zero already. Hence the tests and their defining conditions are invariant under conjugation and replacement by a generator of the cyclic subgroup.

Give the finite group uniform measure and condition on $`\chi=1`$. The following estimates are uniform in the list.

1. The probability of a singular $`T-I`$ is $`O_E(1/\ell)`$ by the trace-two count in $`\mathrm{SL}_2`$ or the Cartan calculation in §3 of [`order-uniform.md`](order-uniform.md). There is no conditioning here on the rational Kummer coordinates.
2. If the $`a_i`$ are independent modulo $`\ell`$-th powers in $`\mathbb Q^\times`$, their Kummer coordinates are jointly uniform. Independence persists over $`\mathbb Q(\mu_\ell)`$ by taking norms, since $`\ell-1`$ is prime to $`\ell`$. Apply ordinary Kummer theory there.
3. With $`T,U,L`$ and the rational coordinates fixed compatibly, $`K`$ admits all symmetric shifts, with uniform measure along each orbit. Indeed the elements realizing the commutators of §2 of [`order.md`](order.md) lie over the kernel on $`E[\ell]`$, thus in $`\chi=1`$. All rational Kummer coordinates vanish on those commutators. Their central toric shifts generate the whole symmetric space for sufficiently large $`\ell`$, also in the CM case. In particular the upper triangle of (2) is uniform when defined.

If $`F_X\bmod\ell\ne0`$, choose a nonzero coefficient when viewing it as a polynomial in the upper triangle with coefficients in the rational variables. By the polynomial zero bound over a finite field, that coefficient vanishes with probability at most $`m/\ell`$ in (2) of the list above. On the complement with $`T-I`$ invertible use (3) of the list to bound the probability of a zero by a further $`m/\ell`$. This proves
```math
\Pr\{\det(T-I)=0\text{ or }F_X=0\mid\chi=1\}\ll_{E,m}1/\ell .       \tag{3}
```
It requires no independence between the elliptic action and the rational coordinates.

## 3. Uniformity and the choice of primes

Write $`L_X=\log X,\ A_0=A+3`$ and take any fixed $`B>A_0`$. Use the primes
```math
L_X^{A_0}<\ell\le L_X^B .
```
Exclude divisors of one nonzero coefficient and of one nonzero $`s`$-rowed minor of the prime exponent matrix of the $`a_i`$, taking the empty minor to be 1. The latter exists by multiplicative independence. Its log absolute value is $`O(s(\log X+\log(2s+2)))`$ by the height bound and Hadamard's inequality. Thus the excluded primes have total reciprocal mass $`o(1)`$, and the retained set $`\mathcal L`$ satisfies both independence conditions in (3).

For each retained $`\ell`$ the group size is at most $`\ell^{O_r(1)+s}=X^{o(1)}`$. The joint extension is unramified off the fixed support, $`\ell`$, and the primes of the $`a_i`$. The logarithm of the product of these primes is at most $`X^{c+o(1)}`$, since the prime support of each numerator and denominator has log product at most $`X^c`$. For every intermediate field of degree $`n`$, the local different bound $`e-1+e v_p(e)`$ at ramification index $`e`$ gives $`\log|\Delta|\le n X^{c+o(1)}`$, allowing also the factor $`1+\log n`$.

The smooth prime-ideal estimate and permutation expansion of §5 of [`order-uniform.md`](order-uniform.md) therefore give an error $`O(X^{1/2+c+o(1)})`$ for the log-weighted sum of any conjugacy and cyclic-generator invariant indicator in this group. Indeed the expansion has cost at most a fixed power of the group size, and removing all ramified primes costs at most $`X^{c+o(1)}`$ after this expansion. This error remains $`o(X)`$ after summing over $`\mathcal L`$ since $`B`$ is fixed.

Use a nonnegative smooth majorant of the interval supported in $`(1/2,3)`$. With the condition $`\chi=1`$ imposed, (3) bounds each main term by $`O(X/\ell^2)`$ since $`\Pr(\chi=1)=1/(\ell-1)`$. Hence the primes in the interval at which any retained $`\ell\mid q-1`$ is singular or yields a zero in (1) have total log weight $`o(X)`$.

It remains to count primes for which no retained $`\ell`$ divides $`q-1`$. In the probability measure on primes proportional to $`(\log q)w(q/X)`$ for the same smooth majorant $`w`$, count such divisors by $`Z`$. Applying the same prime-ideal estimate to primitive roots of unity of order $`\ell`$ and $`\ell\ell'`$, as in §4 of [`order.md`](order.md), gives
```math
\mathbb E Z=\sum_{\ell\in\mathcal L}\frac1{\ell-1}+o(1)
       =\log(B/A_0)+o(1),\qquad
   \operatorname{Var} Z\le\log(B/A_0)+o(1).
```
The off-diagonal main terms factor, and there are at most $`L_X^{2B}`$ errors. By Chebyshev the upper limiting proportion of primes passing (1) is $`O(1/\log(B/A_0))`$, with implied constant independent of $`B`$ after taking the limit at fixed $`B`$. Letting $`B\to\infty`$ proves the theorem.

For fixed inputs and polynomial, take an arbitrary finite block of sufficiently large primes $`\ell`$. Ordinary Chebotarev and (3) bound the upper density of singularities and zeros in the block by $`O(\sum\ell^{-2})`$. The density missing the whole block is $`\prod(1-1/(\ell-1))`$ by Dirichlet's theorem. Increase the upper endpoint and then the lower endpoint. This proves the unconditional assertion.

## 4. Consequence for comparison with the real height

For the normalized Poincaré lifts the full $`H(q,\ell)`$ is symmetric. Indeed regard $`W_{ij}`$ over $`(P_i,bP_j)`$ as an element of the $`b`$-th power of the Poincaré fiber over $`(P_i,P_j)`$. Under the symmetric rigidified transposition of the biextension it agrees with the swapped normalized lift up to a rational unit at all finite places, hence up to sign. The local norms respect the two partial group laws and the transposition. On reduction, multiplying by $`h_q`$ in the first or second variable gives two torus elements whose $`h_q`$-th powers agree by multiplication in both variables, up to the same harmless sign ambiguity. Since $`\ell`$ is odd and $`\ell\nmid h_q`$, their exponents agree. Thus the upper triangle suffices.

The projection of $`\mathcal R_q^\circ`$ at this exponent is exactly $`h_q\det H(q,\ell)`$ by the Schur complement in (3) of the rational lift note. Let $`F_X`$ have degree $`r`$ and the bounds in §1. If $`d`$ is any fixed nonzero integer, then
```math
h_q F_X(H,z)=d\,\lambda^{\otimes r}\mathcal R_q^\circ     \tag{4}
```
for all the tests at a positive proportion of primes forces $`F_X=d\det H`$ as polynomials for all sufficiently large such scales. Indeed apply the theorem to their difference, increasing $`A`$ if necessary. As a result the **same** polynomial at the real arguments has the exact value
```math
F_X\big((-b B(P_i,P_j))_{i\le j},(\log a_j)_j\big)
                         =d(-b)^r\operatorname{Reg}_E .               \tag{5}
```
Here $`B`$ denotes the height matrix with the convention of the rational lift note. No transcendence assumption was made. A formula depending only on the rational variables cannot pass (4) on such a set. The same obstruction applies to a comparison without the factor $`h_q`$ on the left when the left side uses only rational variables. In that case, condition on $`T,U,L`$ and the rational coordinates, and vary the symmetric shifts in (2). The right side has a nonzero term of degree $`r`$ in the shifts since $`h_q\equiv\det(T-I)\ne0`$, so (3) still applies.

## 5. Accounting for the point-count factor

In the last variant the point count modulo $`\ell`$ is conjugacy invariant but can change on replacing a group element by another generator of its cyclic subgroup. Here are the details allowing that variant. More generally one may try predicting $`\lambda^{\otimes r}\mathcal R_q^\circ`$ by any function of the rational coordinates and the blocks $`\chi,T,U,L`$ whose success event is conjugacy invariant, with no dependence on $`K`$. This includes the rational-only polynomial without the prefactor $`h_q`$. Everything in the proof except the permutation expansion works unchanged, since the prediction is constant along the symmetric shifts. For fixed data the ordinary Chebotarev argument already applies to conjugacy-invariant events.

For the growing case let $`F/\mathbb Q`$ be the joint Galois extension for one $`\ell`$, with group $`G`$. For an element $`g`$, write $`C=\langle g\rangle,\ K_0=F^C`$. Induction of the indicator of $`g`$ on $`C`$ to $`G`$ gives the indicator of its conjugacy class times $`|Z_G(g)|/|C|`$, by counting conjugators. Expand this indicator on $`C`$ in its linear characters by finite Fourier inversion. The sum of absolute coefficients is 1 before induction, and the factor $`|C|/|Z_G(g)|`$ is at most 1.

The characters of $`C`$ are finite-order Hecke characters of $`K_0`$ by abelian class field theory. Their nontrivial zeros obey ERH by the factorization of $`\zeta_F`$ into these functions and holomorphy of the nontrivial factors. Each finite conductor norm times $`|\Delta_{K_0}|`$ is bounded by $`|\Delta_F|`$ by the conductor-discriminant formula. Thus the same smooth explicit formula as for the trivial character has error
```math
O_w\big(\sqrt X(\log(2|\Delta_F|)+[F:\mathbb Q]\log(2X))\big).
```
Indeed the unit-interval zero count comes from the usual completed Hecke function, or by bounding its zero count by that of $`\zeta_F`$ in the critical strip. The trivial character supplies the pole. Higher prime powers and residue degrees and omitted support are handled as in §3. Over an unramified rational prime the degree-one prime ideals of $`K_0`$ correspond to fixed cosets, and their character sum is exactly the induced character at rational Frobenius. Only the trivial character contributes to the main term, with class weight $`1/|Z_G(g)|`$ after the two normalizations. Summing over at most $`|G|=X^{o(1)}`$ classes gives the same $`O(X^{1/2+c+o(1)})`$ error as before. This proves the variant with the claimed hypotheses. In general that value can change under generator replacement, so a separate counting argument is required for the variant.

This leaves a specific distinction in the comparison problem. The separate rational lifts of the modular symbols use different arguments for each $`q`$. They do not supply a common polynomial satisfying (4) whose evaluation on real arguments converges to the appropriately scaled analytic leading coefficient. For that reason (5) does not establish the BSD formula.
