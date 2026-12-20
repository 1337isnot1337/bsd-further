# A finite duality identity and a rank-two test

Claude Fable 5.2 suggested the relaxed torsor group below, a divisibility constraint on the twist weights, and a test over a function field. This note supplies the finite-level proof, adjusts the smoothing to the hypotheses used here, and works out a concrete test using an elliptic surface. The estimate over the rationals in §2 remains unproved.

## 1. A finite identity

Let $`S`$ consist of finitely many primes of good reduction of $`E/\mathbb Q`$. Write
```math
B_S=\prod_{p\in S}E(\mathbb F_p),\qquad
 \Lambda_S=\ker\bigl(E(\mathbb Q)\to B_S\bigr).
```
Let $`J_S\subset H^1(\mathbb Q,E)`$ consist of the torsor classes locally zero outside $`S`$, including at the real place, whose localization at each $`p\in S`$ annihilates the kernel of reduction under local Tate duality. These local conditions give the character group $`B_S^\vee`$, taking characters in $`\mathbb Q/\mathbb Z`$. Assume finite Sha of order $`h`$. Then
```math
\boxed{\ [E(\mathbb Q):\Lambda_S]\,\# J_S=h\,\# B_S.\ }\tag{1}
```
Indeed localization on $`J_S`$ has kernel Sha and image the annihilator of the rational point image. Necessity is reciprocity. To see sufficiency at finite level, let $`m`$ annihilate $`B_S`$ and let $`d`$ annihilate Sha. For a tuple of the indicated local characters, use the exact segment of Poitou–Tate duality with Kummer conditions at level $`md`$
```math
H^1(\mathbb Q,E[md])\longrightarrow
 \bigoplus_v H^1(\mathbb Q_v,E)[md]\longrightarrow
 \operatorname{Sel}_{md}(E)^\vee.
```
Use the principal polarization and the usual modified cohomology at the real place. The local pairing with a Selmer class depends only on its local Kummer representative modulo $`m`$, since the tuple is killed by $`m`$. Multiplication by $`d`$ on coefficients maps that class to $`\operatorname{Sel}_m(E)`$, with these same representatives reduced modulo $`m`$. Its image in Sha is zero since $`d`$ kills Sha. It therefore comes from a rational point modulo $`m`$, on which the tuple vanishes. Exactness gives a lift whose image in $`H^1(\mathbb Q,E)`$ belongs to $`J_S`$, as required. This proves (1). Over global function fields the same proof uses the flat-cohomology version of the duality sequence, including at the characteristic.

There is also an elementary restriction on each positive twist in the preceding notes. Let $`n\equiv1\bmod 24N`$ be squarefree, $`A=E^{(n)}`$, and $`s=\dim_{\mathbb F_2}\mathrm{Ш}(E)[2]`$. The kernel of localization of $`\operatorname{Sel}_2(E)`$ at all primes dividing $`n`$ maps into $`\operatorname{Sel}_2(A)`$, since the remaining local conditions coincide. Its codimension is at most $`\sum_{p\mid n}\dim E(\mathbb F_p)[2]`$. Subtracting the common rational 2-torsion dimension in the two Kummer sequences gives
```math
\operatorname{rank} A+\dim\mathrm{Ш}(A)[2]
   +\sum_{p\mid n}\dim E(\mathbb F_p)[2]\ \ge\ r+s.
```
For every rank-zero twist the integer $`h_A\prod_{p\mid n}\#E(\mathbb F_p)[2]`$ is thus divisible by $`2^{r+s}`$. This individual constraint is compatible with the vanishing of the typical Selmer intersection proved in the truncation note.

## 2. The precise missing estimate over the rationals

Let $`S(t)=\{p\le e^t:p\nmid N\}`$, $`P(t)=\prod_{p\in S(t)}p`$, and
```math
b_0=\Omega_E\prod_{p\mid N}c_p(E)L_p(E,1)^{-1},
 \qquad V(t)= b_0\#B_{S(t)}/P(t).
```
This is the product of the real and finite local volumes up to the cutoff once it passes the bad primes. At a good prime the factor is $`\#E(\mathbb F_p)/p`$, and at a bad prime the smooth identity component has $`p-a_p`$ residue points. Use $`Z,\phi`$ of the twist note. Then strong BSD over the rationals is equivalent to
```math
\boxed{\displaystyle\lim_{T\to\infty}
 \int_1^2\phi(v)\log
 \left(\frac{b_0[E(\mathbb Q):\Lambda_{S(t)}]\,\# J_{S(t)}}
 {\sqrt{2}\,P(t)\, Z(t)^2}\right)dv=0,\quad t=Tv.}\tag{2}
```
By (1) the numerator divided by $`P(t)`$ is $`h V(t)`$. The twist calculation gives $`\int\phi(v)\log(U_X(Tv)V(Tv))\,dv=O_A(T^{-A})`$ for every fixed $`A>0`$. This is a smoothed estimate. No pointwise assertion about the Euler tail is needed. The limit in (2) therefore exists and equals $`-\log\delta_E`$ in the notation of the twist calculation. This gives the equivalence. Equation (1) alone does not estimate $`\# J_S`$ independently of $`h`$.

For large $`t`$, the small points contributing to $`Z(t)`$ have distinct reductions in $`B_{S(t)}`$. Indeed a nonzero point in $`\Lambda_{S(t)}`$ has $`x`$-coordinate denominator divisible by $`P(t)^2`$ in a global minimal model, by the local parameter at the origin. Its height in our convention is at least $`2\log P(t)-O_E(1)`$, by bounded difference from the logarithmic $`x`$-height. The difference of two points of height at most $`t^2`$ has height at most $`4t^2`$ by the parallelogram law. Since $`\log P(t)\sim e^t`$, this proves injectivity. It does not give the required asymptotic count of torsors.

## 3. An independent arithmetic check in rank two

Let $`q=p^2`$ with prime $`p\ge5`$. Work over $`K=\mathbb F_q(t)`$ with
```math
E:\quad y^2=x^3+t(x^2-1).
```
We check the arithmetic volume and analytic coefficient separately. We use the classical Kodaira fiber classification, the Shioda–Tate formula, the intersection pairing for elliptic surfaces and the Brauer group description of Sha for a fibration with a section. The general strong BSD theorem over function fields is not used for this example.

**Surface and lattice.** The discriminant is $`16t^2(4t^2-27)`$. The fiber at zero is type II and the two simple roots of $`4t^2-27`$ give type $`I_1`$. At infinity put $`u=1/t,\ X=u^2x,\ Y=u^3y`$. Then $`Y^2=X^3+uX^2-u^5`$, with minimal discriminant valuation 8 and $`c_4`$ valuation 2, giving type $`I_2^*`$. The component root lattice is $`D_6`$. Its diagram fixing the identity component has automorphisms of order at most two, so passing from the prime field to $`\mathbb F_{p^2}`$ splits the components. Thus the product of Tamagawa numbers is four. The minimal discriminant has degree twelve, so the line of invariant differentials has degree one on $`\mathbb P^1`$, and the Lie bundle has Euler characteristic zero.

The surface is rational over the ground field, since $`t=(y^2-x^3)/(x^2-1)`$ on a dense open. The Brauer group of its smooth projective model vanishes by birational invariance and the vanishing of the Brauer group of a finite field. The fibration has the zero section, hence the Artin–Grothendieck comparison gives $`h=1`$.

The geometric Néron–Severi lattice of a rational elliptic surface with section has rank ten and is unimodular. Shioda–Tate gives $`10-2-6=2`$ for the geometric point rank. A section other than zero has height at least $`2-3/2=1/2`$, because its intersection with the zero section is nonnegative and the largest correction on a multiplicity-one component of $`I_2^*`$ is $`6/4`$. Indeed the three relevant inverse Cartan diagonal entries for $`D_6`$ are $`1,6/4,6/4`$. Hence there is no torsion.

Choose $`i\in\mathbb F_q`$ with $`i^2=-1`$. The section $`(1,1)`$ and its image $`(-1,i)`$ under $`P(t)\mapsto(-x_P(-t),i y_P(-t))`$ are independent. The action squares to negation, so dependence would give a rational eigenvalue with square $`-1`$. Frobenius therefore fixes the entire rational vector space of sections. Since there is no torsion it fixes the entire lattice, irrespective of the index of these two sections. The section and fiber span a unimodular plane, and $`D_6`$ has determinant four. The Shioda determinant formula gives regulator $`1/4`$ in degree units. The Poincaré pairing in logarithmic units multiplies that pairing by $`\log q`$. Thus
```math
R=(\log q)^2/4,\qquad
 \frac{h R}{d_E^2} q^{\chi(\operatorname{Lie}\mathcal E)}\prod_v c_v=(\log q)^2.
```

**Analytic coefficient.** For $`Q=q^m`$, denote by $`\chi`$ the quadratic character of $`\mathbb F_Q`$, extended by zero. For finite parameters $`a`$ set $`a_E(a)=-\sum_x\chi(x^3+a(x^2-1))`$. This includes the smooth-locus Frobenius traces at singular fibers, since the nodal cubic contributes $`+1`$ or $`-1`$ and the cusp contributes zero. The additive fiber at infinity contributes zero. Summing first in $`a`$ kills every $`x`$ except $`1,-1`$, which each contribute $`-Q`$ because $`-1`$ is a square. Hence
```math
\log L(E/K,s)=-2\sum_{m\ge1}\frac{q^{m(1-s)}}m,\qquad
 L(E/K,s)=(1-q^{1-s})^2 .
```
Here the Euler-product logarithm is first expanded in its domain of absolute convergence and then continued. The leading coefficient is $`(\log q)^2`$, agreeing with the lattice calculation.

## 4. Checking the correction for whole local factors

There is a separate test here because the product cut off by place degree differs from the product cut off by prime-power degree. Write
```math
U_Q=\sum_{z\in\mathbb F_Q}\chi(z(z^2+z+1)).
```
The exact affine second moment is
```math
\sum_{a\in\mathbb F_Q}a_E(a)^2=Q^2-4Q+Q U_Q-1.\tag{3}
```
To prove this, write $`g(x)=x^2-1`$ and $`f(x)=x^3/g(x)`$ off $`x=\pm1`$. The two constant summands give $`4Q`$ and their cross term with the rest vanishes. Summation in $`a`$ of $`\chi((a+f(x))(a+f(y)))`$ gives $`-1+Q\mathbf 1_{f(x)=f(y)}`$. Thus the remaining terms give $`-(\sum_x\chi(g(x)))^2=-1`$, plus $`Q`$ times the weighted count of equal fibers. The diagonal count is $`Q-2`$. Off the diagonal one has $`x^2y^2=x^2+xy+y^2`$. Both coordinates are nonzero, and $`z=y/x`$ gives
```math
x^2=(1+z+z^2)/z^2,\qquad g(x)g(y)=1+xy=(1+z)^2/z .
```
The off-diagonal count is therefore the sum of $`\chi(z)(1+\chi(1+z+z^2))`$, omitting $`0,1,-1`$ and the two primitive cube roots of unity. The omitted contributions are respectively $`0,2,2,1,1`$ since $`Q`$ is a square. This gives $`U_Q-6`$ and proves (3). The Hasse bound on the smooth cubic $`w^2=z(z^2+z+1)`$ gives $`|U_Q|\le2\sqrt Q`$.

At a good place $`v`$ let $`A(v,k)`$ be the trace of the $`k`$th power of local Frobenius. Removing the three finite singular fibers and subtracting $`2Q`$ per good parameter yields a good-fiber square-trace sum $`-Q^2+2Q+QU_Q-3`$. Parameters of proper subdegree number $`O_q(\sqrt Q)`$, each contributing $`O(Q)`$. Each remaining place of degree $`m`$ occurs $`m`$ times. Thus
```math
\sum_{\deg v=m,\ v\ {\rm good}}\frac{A(v,2)}{2q_v^2}
 =-\frac1{2m}+O_q(q^{-m/2}/m).
```
The logarithmic expansion truncated at $`k\deg v\le n`$ is exactly $`-2H_n`$, where $`H_n=\sum_{i=1}^n1/i`$. For whole local factors up to degree $`n`$ the extra squares contribute $`-(H_n-H_{\lfloor n/2\rfloor})/2+o(1)`$. The extra terms of exponent at least three are $`o(1)`$ by absolute summability, using the Hasse bound and $`O(q^m/m)`$ places of degree $`m`$. The bad factors have absolutely convergent local tails. Hence
```math
\prod_{\deg v\le n}L_v(E,1)\sim\frac{e^{-2\gamma}}{\sqrt2\,n^2}.
```
Using $`t=n\log q`$, the logarithmic point lattice gives $`Z(t)^2\sim 4 e^{2\gamma}n^2`$. The function-field analogue of $`V(t)`$ is $`4\prod_{\deg v\le n}L_v(E,1)^{-1}`$ because the Lie factor is one. Thus $`hV(t)/(\sqrt2\,Z(t)^2)\to1`$, even without smoothing. Equation (1) gives the equivalent relaxed-torsor count with $`P(t)=\prod_{v\in S(t)}q_v`$. This checks the normalization by a direct calculation.

**Numerical check.** Direct enumeration of the character sums over $`\mathbb F_{p^2}`$ for every prime from 5 to 43 inclusive reproduced both the first moment $`-2p^2`$ and (3). For example $`p=5`$ gave $`-50,674,U_{25}=6`$, and $`p=7`$ gave $`-98,2890,U_{49}=14`$. These are checks of the character sums only.

**Limit of the example.** The rational surface makes two independent calculations possible. Its intersection lattice computes the regulator and its Brauer group determines Sha. The finite-field parameter sum computes the entire $`L`$-polynomial. We have no counterpart of this pair of calculations for a general rational elliptic curve. Inferring the limit over $`\mathbb Q`$ from this example would be unjustified.

For conventions see the function-field BSD statement at lines 237–282, the Brauer comparison at lines 5122–5140 and the logarithmic height convention near lines 5367–5382 of [tate-div / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex).
