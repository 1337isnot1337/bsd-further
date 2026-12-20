# How much of the even-sign twist sum survives finite descent?

Research note. This is a deduction from the first-moment argument and arithmetic inputs in [`twists.md`](twists.md), together with the standard quadratic large sieve and Chebotarev theorem. It does not use the strong BSD formula for the original high-rank curve. The estimates and the extension of the source moment are self-checked, without external review.

## Result

Keep the notation of that note. In particular $`E/\mathbb Q`$ has positive even rank, $`T\le t\le2T`$, $`X=\exp(\exp(3T))`$, and $`H=24N\prod_{p\le e^t,\ p\nmid6N}p`$. Put $`A_n=E^{(n)}`$ and $`h_n=|\mathrm{Ш}(A_n)|`$. Use the probability measure
```math
\mu(n)\ \propto\ \Phi(n/X)U_0(n)
```
on squarefree $`n\equiv1\pmod H`$. It is supported on rank-zero twists. Write
```math
G=\operatorname{Gal}(\mathbb Q(E[2])/\mathbb Q),\quad
 m_E=|G|^{-1}\sum_{g\in G}\dim_{\mathbb F_2} E[2]^g,
 \qquad s=\dim_{\mathbb F_2}\operatorname{Sel}_2(E).
```
For $`G=1,C_2,C_3,S_3`$, respectively, $`m_E=2,3/2,2/3,5/6`$. Let $`0<\epsilon<1`$ be fixed and take any integer
```math
0\le k\le (1-\epsilon)\frac{\log X}{2(\log 2)m_E(3T-t)}. \tag{1}
```
The following assertions hold uniformly in the indicated range of $`t`$.

1. For every fixed $`B>0`$, outside a set of $`\mu`$-measure $`O_B(T^{-B})`$, the two global 2-Selmer subgroups have **zero intersection** under the canonical identification $`A_n[2]=E[2]`$. Moreover
```math
\dim_{\mathbb F_2}\operatorname{Sel}_2(A_n)
 \le \sum_{p\mid n}\dim_{\mathbb F_2} E(\mathbb F_p)[2]-s
 = m_E(3T-t)-s+o(T).
```
2. Replacing $`h_n`$ by $`|\mathrm{Ш}(A_n)[2^k]|`$ in the defining sum for $`U_X(t)`$ gives at most $`O_{B,\epsilon}(T^{-B})`$ times the original sum, for every fixed $`B>0`$.
3. For each such progression there are $`X^{1-o(1)}`$ squarefree $`n`$ in the support with the first assertion and simultaneously
```math
h_n=X^{1/2+o(1)},\qquad
 \frac{h_n}{|\mathrm{Ш}(A_n)[2^k]|}\ \ge\ X^{\epsilon/2-o(1)}.
```
One can take the same set for all $`k`$ in (1), carrying $`1-o(1)`$ of the mass. Neither the claimed threshold (1) nor the error terms are asserted to be optimal.

## A divisibility estimate for the weighted progression

Use $`L_n=L(A_n,1)=bU_0(n)`$, as proved in §1 of the twist note by low-rank BSD and vanishing. In particular $`L_n\ge0`$. Write $`W(q)`$ for $`\sum_{q\mid n}\Phi(n/X)L_n`$ in our squarefree progression. For some fixed $`\delta,\eta>0`$, all squarefree $`q\le X^\delta`$ prime to $`H`$ satisfy
```math
W(1)=X^{1+o(1)},\qquad
 \frac{W(q)}{W(1)}=\prod_{p\mid q}\theta_p+O(X^{-\eta}),\qquad
 \theta_p=\frac{p^{-1}-p^{-2}}{D_p(0)}=p^{-1}+O(p^{-2}). \tag{2}
```
Here $`D_p`$ is as in the twist note. In particular $`0<\theta_p<1`$ for all primes under consideration once $`T`$ is large.

To verify (2), in the first-moment proof replace the divisibility parameter $`J=d^2`$ by $`J=\operatorname{lcm}(q,d^2)`$ in the term of the squarefree sieve indexed by $`d`$. The underlying source is lines 146–428 of
[Goldfelds / build/sections/01-nonvanishing.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/01-nonvanishing.tex)
at commit `da599f2cecbc41da346df8a6f7af76ef37f27771`, with the even kernel and polynomial uniformity from the twist note.

The discarded large-square tail keeps its absolute bound by dropping the additional divisibility constraint. The Chinese remainder calculation in lines 177–207 needs only $`(J,H)=1`$. At zero frequency the Jacobi denominator is square, so $`J`$ excludes the primes dividing it and does nothing else there apart from the prefactor $`1/J`$. For $`p\mid q`$, the alternatives $`p\nmid d`$ and $`p\mid d`$ therefore give $`1/p`$ and $`-1/p^2`$ in the summed residue. For other good primes outside $`H`$ the old factor $`D_p(0)`$ remains. Extending that residue to all $`d`$ costs $`O((Hq)^C X^{1+\rho}/Y)`$ for a cutoff $`Y`$, since $`J\ge d^2`$ and the removed inverse local factors are bounded by $`O_\rho((qd)^\rho)`$ after shrinking $`\rho`$. At nonzero frequency, $`J`$ still enters the conductor bound through $`4HJ|\nu|`$, and $`J\le qd^2`$. No squareness of $`J`$ is needed for the twisted cusp form bound. Thus with a fixed sufficiently large $`C`$ the two errors together are bounded by
```math
O\!\left((Hq)^C\left(Y^{2C+1}X^{1-1/16}+X^{1+\rho}/Y\right)\right).
```
Choose $`Y=X^a`$ with $`(2C+1)a<1/32`$, then $`\rho<a/4`$, and finally $`\delta`$ sufficiently small. Since $`H=X^{o(1)}`$ and $`M_H(0)^{\pm1}=X^{o(1)}`$, the stated absolute error in probability follows. The main term for $`W(1)`$ is $`2XM_H(0)/H`$.

## Which primes divide a typical twist?

For any bounded real weights $`f(p)`$ and each fixed positive integer $`j`$,
```math
\mathbb E_{\mu}\left|\sum_{p\mid n} f(p)
   -\sum_{e^t<p\le2X} f(p)\theta_p\right|^{2j}
 \ll_{j,\|f\|_\infty,E,\Phi} T^j. \tag{3}
```
For large $`T`$ the entire fixed support is below $`e^t`$. Truncate the sums at $`X^\alpha`$ with $`0<2j\alpha<\min(\eta,\delta)`$. This loses a bounded quantity, since there are at most $`2/\alpha`$ larger prime divisors of $`n`$, and the omitted reciprocal prime sum is bounded. Expand the truncated moment. Equation (2) replaces the divisibility indicators by independent Bernoulli variables of parameters $`\theta_p`$ at a total error $`O_j(X^{2j\alpha-\eta})`$, with repeated indices counted once in each joint probability. In the independent centered expansion every surviving index occurs at least twice, so at most $`j`$ distinct indices remain, each costing $`O_j(\theta_p)`$. The sum of parameters is $`O(T)`$, proving (3).

Let $`f(p)=\dim E(\mathbb F_p)[2]`$. Chebotarev for the fixed 2-division field and partial summation give the centering sum in (3) as $`m_E(3T-t)+o(T)`$. More generally, for the indicator of a fixed union of conjugacy classes in any fixed finite Galois extension the corresponding coefficient is its density. Only the asymptotic density is needed, since $`3T-t\ge T`$. Taking deviations $`T^{3/4}`$ in (3) and $`j`$ arbitrarily large gives an exceptional mass $`O_B(T^{-B})`$.

## Loss of the original Selmer classes

Every nonzero class $`x\in\operatorname{Sel}_2(E)`$ is detected at positive-density many good primes split in the 2-division field. Indeed $`H^1(G,E[2])=0`$. For $`C_2`$ this follows from the nonidentity unipotent action, whose norm kernel is the image of $`g-1`$. For $`C_3`$ use odd order, and for $`S_3`$ first take the normal $`C_3`$ with zero invariants. The trivial case is immediate. Consequently the cocycle of $`x`$ is nonzero on the kernel of the 2-division action. It factors together with that action through a finite group of affine transformations. The conjugacy class of a nonzero translation there gives the required split Frobenius primes by Chebotarev. At each such prime the local class is unramified with nonzero Frobenius value and hence nonzero. By (3) almost every weighted $`n`$, with exceptional measure $`O_B(T^{-B})`$, contains at least one detecting prime for each of the finitely many nonzero $`x`$.

The canonical Galois-module identification of 2-torsion identifies the local Kummer conditions away from primes dividing $`n`$. At bad primes, at 2 and at infinity this follows by local squareness. At other good odd primes the conditions are unramified. At $`p\mid n`$ the conditions are transverse. To see this put $`F=\mathbb Q_p`$, $`L=F(\sqrt n)`$, with character $`\chi`$. If a common local class is represented by $`P\in E(F)`$ and a twisted point represented by $`Q\in E(L)`$, choose halves $`R,S`$ with
```math
gR-R=\chi(g)gS-S
```
for every $`g\in G_F`$, adjusting a half by 2-torsion to match cocycles. Then $`R-S\in E(L)`$, with nontrivial conjugate $`R+S`$. Its norm is $`P`$. Because $`L/F`$ is totally ramified, reduction of $`P`$ is a double in $`E(\mathbb F_p)`$. The formal subgroup is uniquely 2-divisible, so $`P\in2E(F)`$ and the common class is zero. Thus none of the nonzero fixed Selmer classes survive on a typical twist.

At each $`p\mid n`$ the two local Kummer spaces are complementary maximal isotropic spaces under local Tate duality. Each has dimension $`f(p)`$ by the common 2-torsion and odd residue characteristic. The two global groups inject into their respective sums of local spaces whenever the common subgroup is zero, since either localization kernel lies in both global groups. Their images are orthogonal by global reciprocity, all other local contributions vanishing on the shared Kummer spaces. This proves the dimension bound in assertion 1.

## Size and concentration of the missing mass

For fixed $`\xi>0`$ the quadratic large sieve gives
```math
\sum_{n\ \mathrm{in\ the\ progression},\ X<n<2X}|L_n|^2
 \ll_{E,\xi} X^{1+\xi},
```
where squarefreeness is understood. For clarity, lines 105–144 of the same source give the argument off center. At the center use the even approximate functional equation, truncate at $`U=X^{1+\xi/4}`$ with rapidly decreasing tail, and write the Dirichlet index as $`u v^2`$ with $`u`$ squarefree. Mellin separation of the kernel on a fixed sufficiently small positive vertical line costs $`X^{\xi/16}`$ in the square root of the moment, with integrable vertical decay. Minkowski and the source's square-index estimate give the remaining bound $`(XU)^{o(1)}(\sqrt X+\sqrt U)`$ there. In particular the square-divisor weights $`1/v`$ cost only logarithms. The progression may be dropped in the large-sieve estimate after taking absolute squares.

It follows from (2) that for every fixed $`\nu>0`$,
```math
\mu(L_n<X^{-\nu})\ll X^{-\nu+o(1)},\qquad
 \mu(L_n>X^\nu)\ll X^{-\nu/2+o(1)}.
```
Use the number of terms for the first bound and the second moment with $`\xi=\nu/2`$ for the other. A diagonal choice of $`\nu\to0`$ sufficiently slowly lets both exceptional masses be smaller than any fixed power of $`1/T`$, uniformly in $`t`$.

On the remaining typical set,
```math
h_n=\frac{d_{A_n}^2\sqrt n\,L_n}
             {b\,2^{\sum_{p\mid n}f(p)}}=X^{1/2+o(1)}.
```
The torsion orders are bounded, for example by reduction at two fixed good primes where the twists are locally trivial for large $`T`$. By Kummer exactness and the filtration by powers of 2,
```math
|\mathrm{Ш}(A_n)[2^k]|\le |\mathrm{Ш}(A_n)[2]|^k
 \le 2^{k\dim\operatorname{Sel}_2(A_n)}
 \le X^{(1-\epsilon)/2+o(1)}.
```
This proves the asserted lower bound for the ratio. Each term on this set has mass at most $`X^{-1+o(1)}`$ by (2) and boundedness of $`\Phi`$, giving the count in assertion 3. Finally the relative size of the truncated sum is exactly the expectation of $`|\mathrm{Ш}(A_n)[2^k]|/h_n`$ under $`\mu`$. The exceptional contribution is bounded by its probability. The rest is $`\le X^{-\epsilon/2+o(1)}`$, proving assertion 2.

The comparison rules out one approximation strategy. Even after every fixed finite set of local conditions agrees with the original curve, the canonical 2-Selmer intersection vanishes on almost all of this weighted family. A common dyadic truncation as large as (1) still misses asymptotically all the mass. These results do not locate the missing mass in any particular odd-primary group, preclude larger dyadic exponents, or preclude collective identities for the full orders.

## Odd-primary classes under the quadratic identification

For an odd prime $`\ell`$, an exponent $`a\ge1`$ and $`n>1`$ in this family, restrict both $`\ell^a`$-Selmer groups to $`K=\mathbb Q(\sqrt n)`$ and identify the two curves over $`K`$ by the twisting isomorphism. The restriction maps are injective, since corestriction after restriction is multiplication by two. They respect the local Kummer conditions. The image coming from $`E`$ has conjugation sign $`+1`$, and that from $`A_n`$ has sign $`-1`$ because the twisting isomorphism changes sign. Their intersection is therefore killed by two and must be zero. The same argument in the cohomology of the curves applies to odd-primary Sha. This does not forbid identities between the orders of the two groups.

## Negative discriminants for an odd-rank base

The same obstruction applies to the rank-zero family in §5 of the twist note. Use $`D=-n`$ with $`n\equiv-1\bmod H`$, $`A_n=E^{(-n)}`$, and replace $`s`$ in the upper bound by the dimension of
```math
S_{\rm str}=\ker\!\left(\operatorname{Sel}_2(E)\to H^1(\mathbb R,E[2])\right).
```
The moment proof uses $`\sigma=a=-1`$ and the same zero frequency. The constant period multiplier cancels in the probability measure. The good ramified primes dividing $`n`$ have the same transversality argument. At infinity the two conditions can differ. To account for this, detect every nonzero class of the group $`S_{\rm rel}`$ cut out by the original Kummer conditions at all finite places with no condition at infinity. It is finite because its quotient by $`S_{\rm str}`$ injects into the finite real cohomology group. Every nonzero class of $`S_{\rm rel}`$ is detected by the same split-prime argument.

Outside the resulting exceptional set, localization at $`p\mid n`$ is injective on $`S_{\rm rel}`$. It is injective on $`\operatorname{Sel}_2(A_n)`$ as well, since any element of the latter kernel belongs to $`S_{\rm rel}`$. The intersection with the original Selmer group vanishes by local transversality. The images of $`S_{\rm str}`$ and $`\operatorname{Sel}_2(A_n)`$ at $`p\mid n`$ are orthogonal by reciprocity because the first group is zero at infinity. This gives the stated dimension bound. Assertions 2 and 3 follow unchanged, with $`h_n=|\mathrm{Ш}(A_n)|`$ and with $`b\rho_E`$ in the formula for $`h_n`$. This handles the two negative-discriminant averages separately and supplies no identity between their total masses.
