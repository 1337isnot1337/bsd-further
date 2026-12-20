# Recovering the higher-rank leading term from low-rank twists

Research note. This is a reduction of strong BSD, conditional on specified results in the supplied papers. It does not prove the resulting arithmetic identity. No priority claim is made.

## A finite arithmetic statistic

Fix an elliptic curve $`E/\mathbb Q`$ of conductor $`N`$. Use the full real period, minimal differential and height $`H_E`$ of the October 7 exact-formula paper. For a curve $`A`$ write $`R_A`$ for its regulator, $`d_A`$ for its rational torsion order, and $`h_A`$ for the order of its Tate–Shafarevich group. Set $`R_A=1`$ in rank zero. Let $`j=0`$ for root number $`+1`$ of $`E`$ and $`j=1`$ for root number $`-1`$. We use the rank equality, finiteness, low-rank formula and elliptic RH inputs listed below. Write
```math
r=\operatorname{rank} E(\mathbb Q),\quad
 b=\Omega_E\prod_p c_p(E),\qquad
 C=L^{(r)}(E,1)/r!,\qquad
 \delta_E=\frac{C d_E^2}{b R_E h_E}.
```
For a positive squarefree $`n\equiv1\bmod 24N`$, define a purely arithmetic weight using $`A=E^{(n)}`$
```math
U_j(n)=\mathbf{1}_{\operatorname{rank} A(\mathbb Q)=j}
 \frac{R_A h_A}{d_A^2\sqrt n}
 \prod_{p\mid n}\# E(\mathbb F_p)[2].
```
Only rank zero or one contributes, even when the original rank is large. Fix smooth nonnegative functions $`\Phi,\phi`$ of integral one, compactly supported in $`(1,2)`$. Put
```math
H(t)=24N\prod_{\substack{p\le e^t\\p\nmid 6N}}p,\qquad X=X_T=\exp(\exp(3T)),\qquad
 U_X(t)=\frac{H(t)}{2X(\log X)^j}
 \sum_{\substack{n>0\ {\rm squarefree}\\n\equiv1\bmod H(t)}}\Phi(n/X)U_j(n).
```
Let $`\gamma`$ denote Euler's constant and use a truncated Gaussian sum
```math
Z(t)=\sum_{\substack{P\in E(\mathbb Q)\\H_E(P)\le t^2}}
 \exp\!\left(-\frac{\pi H_E(P)}{e^\gamma t}\right).
```

**Claim under the stated inputs.** For every fixed $`A_0>0`$, as $`T\to\infty`$,
```math
\boxed{\displaystyle
 \int_1^2 \phi(v)\log\!\left(\sqrt{2}\,Z(Tv)^2\,U_{X_T}(Tv)\right)dv
 =\log\!\left(\frac{C d_E^2}{b R_E}\right)+O_{E,\Phi,\phi,A_0}(T^{-A_0}).}\tag{1}
```
The argument inside the logarithm is positive for all sufficiently large $`T`$, uniformly on the range of integration. In particular **strong BSD is equivalent to the exponential of the integral tending to $`h_E`$**. The definition on the left involves no derivative, period, regulator of $`E`$, or order of $`\mathrm{Ш}(E)`$ once $`T`$ is large enough to exclude $`n=1`$. It is far too large for a practical computation. For even rank the only other curves contributing are rank-zero twists. For odd rank their analogues have rank one.

## 1. Local comparison and the two moments

Our discriminants $`n`$ are positive, fundamental and coprime to $`6N`$. Their characters are trivial at $`2,3`$ and the bad primes, so the root number stays $`(-1)^j`$. At a prime dividing $`n`$ the twist has type $`I_0^*`$. In a short integral good model $`y^2=x^3+ax+b'`$ the cubic in the component test of Tate's algorithm is the reduction of $`x^3+u^2ax+u^3 b'`$ with $`u=n/p`$, up to unit scaling. Its roots are $`u`$ times the roots of the original cubic. The component number is one plus the number of roots, hence $`\#E(\mathbb F_p)[2]`$. The twisted minimal differential corresponds over the reals to $`1/\sqrt n`$ times the original differential up to sign. Indeed the standard twist model is minimal at $`p\mid n`$ by discriminant valuation six, and at other odd primes unit twisting preserves minimality. At 2 the local square root is a unit and the differential from the isomorphic minimal model has no extra factor. Equivalently these local facts applied to the pullback ratio show the residual rational scalar is a unit at every prime. The bad component numbers are unchanged. As the rank has the parity $`j`$, the low-rank formula and vanishing in larger rank give
```math
L^{(j)}(E^{(n)},1)=b\,U_j(n).
```
Here the superscript on $`L`$ means complex differentiation and $`j!=1`$.

Use the odd first-moment calculation in the October 7 Goldfeld paper, in the class $`a=1`$, sign $`\sigma=1`$, modulus $`H=H(t)`$. For even sign use the same calculation with kernel $`e^{z^2}\Gamma(1+z)/z`$ in place of $`e^{z^2}\Gamma(1+z)/z^2`$. The completed functional equation makes the integral twice the positive-side integral in both cases. For the simple pole the residue is the central value and the logarithmic loss at zero in the kernel estimate disappears. The other estimates use the kernel on lines away from zero. Put $`Q=\sqrt N/(2\pi)`$, $`\lambda(p)=a_p/\sqrt p`$ at good primes with the usual Hecke extension, and
```math
D_p(z)=1+(1-p^{-1})\sum_{k\ge1}\lambda(p^{2k})p^{-k(1+2z)}-p^{-2},
\quad
 M_H(z)=e^{z^2}\Gamma(1+z)Q^z
 \left(\int\Phi(x)x^z\,dx\right)
 \prod_{p\mid H}L_p(E,1+z)\prod_{p\nmid H}D_p(z).
```
The last product is interpreted by symmetric-square factorization. At $`z=0`$ all the local factors are positive. The zero frequency after squarefree sieving is $`2X/H`$ times the residue of $`X^zM_H(z)/z^{1+j}`$. In particular
```math
b U_X(t)=M_H(0)+j\,\frac{M'_H(0)}{\log X}+O(H^B X^{-\eta}).\tag{2}
```
Here $`B<\infty,\eta>0`$ are fixed, with dependence on $`E,\Phi`$ allowed.

**Uniformity check.** The source states its lemma for a fixed progression. The polynomial dependence in (2) needs a further check. We give it here, retaining the source notation for $`J=d^2`$, the square-divisor variable.

* In the large-square tail the progression is discarded after taking absolute values. The quadratic large sieve bound and the missing Euler factors there are independent of $`H`$. This gives $`O(X^{1+\rho}/Y)`$ before normalizing.
* In the zero frequency the finite product on $`H`$ is bounded on $`\Re z\ge-1/16`$ by $`\prod_{p\mid H}(1-p^{-7/16})^{-2}\ll H^B`$. The inverse symmetric-square Euler polynomials for $`p\mid HJ`$ cost at most a constant per prime. The remaining corrections converge absolutely and uniformly there. Derivatives at zero have polynomial cost by the same bounds on a circle near zero. The extension of the residue sum over $`d>Y`$ costs $`O(H^B X^{1+\rho}/Y)`$, since $`1+(1-p^{-1})\sum_{k\ge1}\lambda(p^{2k})p^{-k}=1+O(1/p)>p^{-1}`$ and the differentiated omitted factors cost at most a power of $`\log(2d)`$.
* For nonzero frequency $`\nu`$, expansion of the phase uses at most $`H`$ characters of coefficients bounded by one. The exceptional local factors and the primitive conductor bound $`4HJ|\nu|`$ give a bound $`(HJ|\nu|(1+|s|))^{O(1)}`$ on the line $`\Re s=3/4`$ in the source's Gauss series. This uses the ordinary polynomial conductor bound for a twisted fixed cusp form, obtained by its functional equation and interpolation between absolute-convergence lines. The kernel estimates are independent of $`H`$. The bound for the tail in the sum over frequencies uses $`1+HJq/X`$ in place of $`1+Jq/X`$. Thus discarding the kernel tails costs at worst an extra power of $`H`$. The retained ranges are $`0<|\nu|\ll HJ X^{2\rho}`$, $`q\gg X^{1-\rho}/(HJ)`$. On a dyadic $`q`$-segment of size $`V`$, Mellin inversion still saves $`V^{-1/4}`$, since the derivatives in both scaled arguments have uniform bounds. Summing this over segments costs at most $`O((HJ)^{1/4} X^{-1/4+\rho/4})`$. The $`\nu`$-sum costs a fixed power of $`HJ`$ times $`X^{O(\rho)}`$. The $`H`$-supported indices cost at most $`\prod_{p\mid H}(1-p^{-1/2})^{-2}\ll H^B`$.
* Consequently the error before normalization is bounded by a fixed power of $`H`$ times $`Y^{2B'+1} X^{1-1/16}+X^{1+\rho}/Y`$ for a fixed $`B'`$, taking the frequency cutoff exponent sufficiently small first. Choosing $`Y=X^\epsilon`$ with $`(2B'+1)\epsilon<1/32`$ and the tail exponent $`\rho<\epsilon/2`$ proves (2), increasing $`B`$ to absorb the normalization.

For $`t\in[T,2T]`$, $`\log H=O_E(e^{2T})`$. At zero, $`M_H(0)^{\pm1}\ll_E H^B`$ by factoring off the fixed symmetric-square value and bounding the finite local factors and their inverses. Also $`M_H'(0)/M_H(0)=O_{E,\Phi}(1+\log H)`$ by factoring off the fixed product outside $`6N`$ and summing the individual logarithmic derivatives $`O(\log p)`$. Thus division in (2) is legitimate for large $`T`$ and
```math
\log(bU_X(t))=\sum_{p\le e^t}\log L_p(E,1)+
 \log\prod_{p>e^t}D_p(0)+O_{E,\Phi}(e^{-T}).\tag{3}
```

## 2. A smooth mean over the splitting threshold

Only the nonzero value at 1 of the normalized symmetric-square function and analyticity nearby are needed for this part. Both are used in the October first-moment proof. No symmetric-square RH or pointwise convergence of the Euler product on its boundary is required.

Write $`\beta_p=a_p^2/p-1`$ for good primes and $`g(s)=\sum_{p\nmid N}\beta_p/p^{1+s}`$ for $`\Re s>0`$. The logarithm of the symmetric-square function at $`1+s`$, with the finitely many bad factors removed, differs from $`g(s)`$ by a sum analytic for $`\Re s>-1/2`$, from the higher prime powers. Thus $`g`$ continues to a disk about zero. Let $`h(y)=\int_y^\infty \phi(v)\,dv`$ and $`K(z)=\int \phi(v)e^{zv}dv`$. By Laplace inversion,
```math
\sum_{p\nmid N}\frac{\beta_p}{p} h(\log p/T)
 =\frac{1}{2\pi i}\int_{(1/T)}g(s)K(Ts)\frac{ds}{s}
 =g(0)+O_{A_0}(T^{-A_0}).\tag{3a}
```
Indeed on this line $`g(s)=O(\log T)`$ by absolute convergence and comparison with $`\log\zeta(1+1/T)`$. Choose $`\epsilon>0`$ so that the rectangle $`|\Re s|,|\Im s|\le2\epsilon`$ lies in the disk. On $`|\Im s|\ge\epsilon`$ the rapid decay of $`K(Ts)`$ gives the asserted saving. Move just the central segment to $`\Re s=-\epsilon`$, crossing the pole at zero. The horizontal pieces satisfy the same saving by repeated integration by parts in $`v`$, and the new vertical segment is exponentially small.

Since $`\log D_p(0)=\beta_p/p+O(p^{-2})`$, averaging the tail logarithm of (3) against $`\phi(v)`$ at $`t=Tv`$ gives $`O_{A_0}(T^{-A_0})`$. Indeed the factored logarithm over good primes has the value $`g(0)+\sum_{p\nmid N}(\log D_p(0)-\beta_p/p)`$, obtained by the limit from $`z>0`$ in $`D_p(z)`$ with $`s=2z`$. The finite prefix removes (3a) and all but an exponentially small tail of the absolutely convergent correction.

We will also use $`B(T)=\sum_p h(\log p/T)/p`$. Differentiation and bilateral Laplace inversion give
```math
TB'(T)=\frac{1}{T}\sum_p\frac{\log p}{p}\phi(\log p/T)
 =\frac{1}{2\pi i}\int_{(1/T)} K(Ts)\sum_p\frac{\log p}{p^{1+s}}\,ds
 =1+O_{A_0}(T^{-A_0}).
```
The prime series is $`-\zeta'/\zeta(1+s)`$ minus higher powers, with residue 1 and bound $`O(T)`$ on this line. Use the same local contour shift. Thus $`B(T)-B(T/2)=\log 2+O_{A_0}(T^{-A_0})`$.

Let $`P(t)=\sum_{p^k\le e^t} A(p^k)/(k p^k)`$, with traces as in the accompanying prime-sum note. Put $`W(t)=\sum_{p,k} A(p^k)(1-k\log p/t)_+^2/(k p^k)`$. Twice differentiating $`t^2W(t)/2`$ gives $`P(t)`$ in distributions. The signed explicit formula in §1 of the prime-sum note gives
```math
W(t)=\log C-r(\log t+\gamma-3/2)+2a/t
       +2\int_t^\infty(G(u)-D(u))\,du/u^3,
```
where $`a`$ is fixed, $`G(u)=2\sum_{\lambda>0}(1-\cos(\lambda u))/\lambda^2`$ over noncentral zero pairs and $`D(u)=\sum_{m\ge1}(1-e^{-mu})/m^2`$. Thus
```math
\int_1^2\phi(v)P(Tv)\,dv
 =\int_1^2\phi(v)\{\log C-r(\log(Tv)+\gamma)\}\,dv+O_{A_0}(T^{-A_0}).\tag{4}
```
To see the error to all orders, pair $`v^2W(Tv)/2`$ with $`\phi''(v)`$. The linear and constant polynomials from $`2a/t`$ and the constant part of $`G-D`$ drop out. The exponential terms are negligible. Each cosine contributes an integral against the smooth kernel
```math
k(x)=x^{-3}\int_0^x v^2\phi''(v)\,dv,
```
times $`-2/(T^2\lambda^2)`$, by putting $`u=Tx`$ and reversing the integrations. This kernel vanishes for $`x\le1`$ and equals $`2x^{-3}`$ for $`x\ge2`$. Every derivative is integrable. Repeated integration by parts at frequency $`T\lambda`$ and $`\sum_{\lambda>0}\lambda^{-2}<\infty`$ prove (4). The first noncentral ordinate is bounded away from zero for fixed $`E`$.

When $`P(Tv)`$ is replaced by $`\sum_{p\le e^{Tv}}\log L_p(E,1)`$, the terms of exponent at least three differ by $`O(e^{-T/6})`$ up to a polynomial in $`T`$. Indeed, for $`p>e^{T/3}`$ sum $`O(p^{-3/2})`$, and for smaller primes bound the geometric tails by $`O(e^{-T/2})`$ per prime. After averaging, the extra prime squares give
```math
\frac12\sum_{p\nmid N}\frac{\beta_p-1}{p}
 \bigl(h(\log p/T)-h(2\log p/T)\bigr)
 =-\tfrac12\log 2+O_{E,A_0}(T^{-A_0}).
```
Here use (3a) twice and the difference formula for $`B`$. The bad primes are below the interval for large $`T`$. This proves the $`\sqrt 2`$ correction in (1).

## 3. Removing the rank and regulator from the statistic

Poisson summation on the free point lattice of covolume $`\sqrt{R_E}`$ gives
```math
Z(t)=\frac{d_E(e^\gamma t)^{r/2}}{\sqrt{R_E}}\bigl(1+O_E(e^{-c_0t})\bigr)
```
for some $`c_0>0`$. The truncation error is bounded by $`e^{-\pi t/(2e^\gamma)}`$ times the untruncated Gaussian sum with twice the scale. In rank zero the formula is exact. Substituting this and (3) into (4) proves (1).

## 4. What still has to be shown

Let $`I_T`$ be the integral in (1). An equivalent comparison involving finite Selmer groups and the statistic is
```math
\left|\ I_T-\log\max_{1\le m\le T}
 \frac{\#\operatorname{Sel}_m(E/\mathbb Q)}{m^r\#E(\mathbb Q)[m]}\ \right|<1/T
 \quad\text{along an unbounded sequence of }T.
```
The maximum stabilizes at $`h_E`$ by Kummer exactness and finite Sha. Conversely the asserted comparison follows from strong BSD and (1). This identifies the missing arithmetic estimate. The moment calculation supplies no such bound. Mere local agreement of the twists with $`E`$ up to a growing threshold does not identify their global Selmer groups.

## 5. A version using rank-zero averages even for odd rank

For odd rank one can remove the family of rank-one regulators in (1) at the cost of one fixed rank-one calibration. Set
```math
\Omega_E^-=\int_{\{P\in E(\mathbb C):\overline P=-P\}}|\omega_E|,
 \qquad \rho_E=\Omega_E^-/\Omega_E.
```
Take positive squarefree $`n\equiv-1\bmod H(t)`$ and the negative discriminant $`D=-n`$, so $`D\equiv1\bmod H(t)`$. The sign of $`E^{(D)}`$ is positive, since the character on $`-N`$ is negative. At all finite places the calculation of §1 is unchanged. Over the complex numbers the twist isomorphism carries the real locus onto the indicated anti-invariant subgroup and scales the absolute differential by $`1/\sqrt n`$ in the period formula. Thus
```math
L(E^{(-n)},1)
 = b\,\rho_E\,\mathbf 1_{\operatorname{rank} E^{(-n)}(\mathbb Q)=0}
 \frac{h_{E^{(-n)}}}{d_{E^{(-n)}}^2\sqrt n}
 \prod_{p\mid n}\# E(\mathbb F_p)[2].
```
Define $`U^-_{E,X}(t)`$ by summing the right-hand weight after removing $`b\rho_E`$, with the same $`\Phi(n/X)`$ and prefactor $`H(t)/(2X)`$. In the source's first moment use $`\sigma=-1`$, $`a=-1`$, so $`\sigma a=1`$. The finite local factors in $`M_H`$ are unchanged and the kernel has a simple pole. Hence with $`I^-_E(T)`$ obtained by substituting $`U^-_{E,X}`$ in (1),
```math
I^-_E(T)=\log\left(\delta_E h_E/\rho_E\right)+O_{A_0}(T^{-A_0}).
```

Choose one fixed positive squarefree $`d\equiv1\bmod24N`$ for which $`E'=E^{(d)}`$ has rank one. Such a $`d`$ exists by the positive leading coefficient in the fixed-progression odd moment and the rank equality. Infinitely many are available, so the choice can avoid $`d=1`$. Since the isomorphism is defined over the reals, it commutes with complex conjugation and scales both periods by the same absolute constant. Hence $`\rho_{E'}=\rho_E`$. Apply the negative-discriminant construction to $`E'`$ using its own conductor and height. Low-rank BSD gives $`\delta_{E'}=1`$. We obtain
```math
\boxed{I^-_E(T)-I^-_{E'}(T)+\log h_{E'}
       =\log(\delta_E h_E)+O_{A_0}(T^{-A_0}).}
```
Thus even for odd rank the varying Sha weights need come only from rank-zero curves. The unknown compatibility of this mass with the original curve's Sha remains.

## Source trail

Commit `da599f2cecbc41da346df8a6f7af76ef37f27771` of OpenAI's math collection. The main analytical inputs are as follows.

* The odd first-moment lemma, residue and Poisson estimates in lines 51–431 of [Goldfelds / build/sections/01-nonvanishing.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/01-nonvanishing.tex). The paper makes no uniformity claim. The even kernel and polynomial-dependence argument above are additional deductions.
* Theorem 1.1 of [exact-low / exact-bsd-low-selmer-corank.pdf](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf). Finite Sha makes the required Selmer corank equal to the point rank.
* Theorem 1.1 of [rh-sym / paper.pdf](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf).
* The signed explicit formula and the rank and finiteness inputs are detailed in [`asymptotic.md`](asymptotic.md). The normalizations of $`a,G,D`$ there are used throughout.
