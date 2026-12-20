# A sieve for twists of 2-Selmer dimension at most two

Working note. I use the even-rank setup and the conditional inputs of [`rough.md`](rough.md), §§1–3, including the summed progression estimate (7) of [`progression-average.md`](progression-average.md). In particular the weights are nonnegative, and the support consists of rank-zero twists. Assume the image on $`E[2]`$ is $`S_3`$.

## 1. Statement and prime conditions

Write $`s=\dim_{\mathbb F_2}\operatorname{Sel}_2(E)`$. Use the same prime products $`D\in\mathcal D`$, probability measure on $`n`$, cutoff $`X=\exp(\exp(3T))`$, modulus $`H=H(t)`$ for $`T\le t\le2T`$, and local probabilities $`\theta_p,\Theta(D)`$ as in §§1–3 of the rough twists note. Put $`f(p)=\dim_{\mathbb F_2}E(\mathbb F_p)[2]`$. At good odd primes the Frobenius types of identity, transposition and 3-cycle have respectively $`f=2,1,0`$ and densities $`1/6,1/2,1/3`$. Thus the primes with $`f>0`$ have density $`\kappa=2/3`$. Call the primes with $`f=2`$ split.

Take a sufficiently small **fixed** $`\xi>0`$. Put
```math
a=1/4+\xi,\qquad z=X^a,\qquad b=1/2-\xi,\qquad
   \alpha=1/2-\xi/2,\qquad S=\alpha/a .
```
The letter $`b`$ here denotes a sieve exponent. For $`D\in\mathcal D`$ set
```math
\mathcal Q_D=\{p:p\nmid HD,\ f(p)>0\},\qquad
 V_D(y)=\prod_{\substack{p<y\\p\in\mathcal Q_D}}(1-\theta_p),\qquad
 B=\sum_{D\in\mathcal D}\Theta(D)V_D(z).
```
Take $`n=Dm`$ satisfying the following conditions.

1. No prime with $`f>0`$ below $`z`$ divides $`m`$.
2. No split prime in $`[z,X^b]`$ divides $`m`$.
3. At most one prime above $`X^b`$ divides $`m`$.

The resulting set $`\mathcal A`$ satisfies, uniformly in $`t`$,
```math
\boxed{\displaystyle
       \Pr(\mathcal A)\asymp_E B\asymp_E(t/\log X)^{2/3},\qquad
       \dim_{\mathbb F_2}\operatorname{Sel}_2(E^{(n)})\le2
          \ \text{on its positive-weight support}.}                \tag{1}
```
The two 2-Selmer groups have zero intersection there. The comparison constants can depend on the fixed test function and on the chosen $`\xi`$.

Indeed $`D`$ is unique because it consists entirely of split primes below $`z`$ and $`n`$ is squarefree. The detection and reciprocity argument of §2 of the rough twists note uses no condition on $`m`$ beyond the good ramification and progressions there. Since $`D`$ has $`s/2`$ prime factors, its estimate (1) gives the upper bound $`\sum_{p\mid m}f(p)`$. Without a split prime in $`m`$ there are at most three transpositions since $`z^4>2X`$. With a split prime there is only one, and there is at most one transposition because $`X^b z^2=X^{1+\xi}>2X`$. The transposition count is even. Indeed the sign character of $`S_3`$ cuts out the quadratic subfield of the 2-division field. Its conductor divides $`H`$ for large $`T`$ since this conductor divides eight times a fixed odd squarefree integer. The character is trivial on both $`n\equiv1\bmod H`$ and $`D`$, so also on $`m`$. Thus $`\sum_{p\mid m}f(p)\le2`$ even before restricting to positive weight. The intersection assertion follows from detection. No fixed bound on the number of 3-cycle prime factors is imposed here.

Chebotarev and partial summation in the fixed division field give $`V_D(z)\asymp_E(t/\log X)^\kappa`$, uniformly in $`D`$. This uses $`\theta_p=1/p+O_E(p^{-2})`$, the exclusion of all primes through $`e^t`$, and the bounded number of prime factors of $`D`$, each tending to infinity. For clarity the fixed-field Chebotarev prime number theorem with its classical error gives the reciprocal prime sum up to $`y`$ as the density times $`\log\log y`$ plus a constant and $`o(1)`$. The sum of $`\Theta(D)`$ is bounded above and below by positive constants by §2 of the rough twists note.

## 2. Selberg's upper bound in probability notation

At a squarefree base modulus $`Q`$ equal to $`D`$ or $`Dp`$, take a finite sieving set $`\mathcal P`$ of primes outside $`HQ`$. Let $`R\ge1`$ be the square root of the available level. Use independent Bernoulli variables $`B_q`$ of means $`\theta_q`$, $`q\in\mathcal P`$, and put
```math
Z_{\mathcal P}=\sum_{q\in\mathcal P}B_q\log q,\qquad
 V_{\mathcal P}=\prod_{q\in\mathcal P}(1-\theta_q).
```
The mass of $`n`$ divisible by $`Q`$ with all primes in $`\mathcal P`$ absent is at most
```math
\Theta(Q)\frac{V_{\mathcal P}}{\Pr(Z_{\mathcal P}\le\log R)}
    +O\!\left(\sum_{\substack{d,e\le R\\ d,e\mid\prod_{q\in\mathcal P}q}}
                        |r(Q[d,e])|\right),                       \tag{2}
```
where $`[d,e]`$ is the least common multiple and $`r`$ is the remainder in §3 of the rough twists note.

Here is a direct derivation. Put $`g(q)=\theta_q/(1-\theta_q)`$ and extend multiplicatively to squarefree integers. In this paragraph all divisors are supported on $`\mathcal P`$. Use the square $`(\sum_{d\mid n,\ d\le R}\lambda_d)^2`$ with $`\lambda_1=1`$. The main quadratic form after removing $`\Theta(Q)`$ is
```math
\sum_{d,e\le R}\lambda_d\lambda_e\Theta([d,e])
  =\sum_{h\le R}\frac1{g(h)}
        \left(\sum_{\substack{d\le R\\h\mid d}}\lambda_d\Theta(d)\right)^2.
```
Set each inner sum equal to $`\mu(h)g(h)/G_R`$ with $`G_R=\sum_{h\le R}g(h)`$. Inversion gives
```math
\lambda_d=\frac{\mu(d)}{G_R}\prod_{q\mid d}(1-\theta_q)^{-1}
        \sum_{\substack{v\le R/d\\ \gcd(v,d)=1}}g(v).
```
In particular $`\lambda_1=1`$, and $`|\lambda_d|\le1`$ by including the products of each such $`v`$ with all divisors of $`d`$ in $`G_R`$. The main form is $`1/G_R`$ and $`\Pr(Z_{\mathcal P}\le\log R)=V_{\mathcal P}G_R`$, proving (2).

For $`Q=D`$ use $`R^2=X^\alpha`$, and for $`Q=Dp`$ use $`R^2=X^\alpha/p`$. The summed errors from all uses of (2), including the sums over $`p`$ and $`D`$, save a power of $`X`$. Indeed $`Q[d,e]\le D X^\alpha=X^{\alpha+o(1)}`$ and every modulus occurs at most a fixed power of its divisor count times a fixed constant. Apply §3 of the rough twists note with any slightly larger fixed exponent below $`1/2`$. In particular these errors are $`o(B)`$.

## 3. The limiting upper function

For $`\mathcal P=\{q<y:q\in\mathcal Q_D\}`$ with $`X^\rho\le y\le X`$ and any fixed $`\rho>0`$, the random variable $`Z_{\mathcal P}/\log y`$ converges in law to $`Y_\kappa`$ with Laplace transform
```math
\mathbb E e^{-uY_\kappa}
      =\exp\!\left(\kappa\int_0^1\frac{e^{-uv}-1}{v}\,dv\right).
```
This is the generalized Dickman distribution. To verify convergence, take logs of the product for the Bernoulli variables. The error in linearizing is $`O_u(\sum_{q>e^t}q^{-2})=o(1)`$. On $`\eta\le\log q/\log y\le1`$ use the same Chebotarev estimate as in §1. Below $`\eta`$ the absolute contribution is $`O_u(\eta)`$ by $`\sum_{q\le w}(\log q)/q\ll\log w`$. All estimates are uniform in $`D,t,y`$. The same argument for all eligible primes, irrespective of $`f`$, gives the parameter 1 in place of $`\kappa`$.

Let $`\mu_\kappa`$ denote the law of $`Y_\kappa`$. Differentiating the Laplace transform gives
```math
x\,d\mu_\kappa(x)=
       (\mu_\kappa*{\bf1}_{[0,1]}dx)(x)\,\kappa
```
as a measure identity, with the right side denoting convolution with Lebesgue measure restricted to the unit interval. Thus the mean is $`\kappa`$, and the law is absolutely continuous away from zero. The transform tends to zero as $`u\to\infty`$, ruling out an atom at zero. For $`0<x\le1`$ the distribution function solves $`xP'(x)=\kappa P(x)`$ almost everywhere. Comparison of its transform at infinity with $`\exp(-\kappa\gamma)u^{-\kappa}`$ gives
```math
\Pr(Y_\kappa\le x)=c x^\kappa,\qquad
           c=e^{-\kappa\gamma}/\Gamma(1+\kappa).
```
Indeed $`\int_0^u (1-e^{-v})\,dv/v=\log u+\gamma+o(1)`$ by integration by parts and $`\Gamma'(1)=-\gamma`$.

Consequently if $`R=y^{s_0/2}`$, the reciprocal probability in (2) tends uniformly on any compact positive parameter interval to
```math
F_\kappa(s_0)=\frac1{\Pr(Y_\kappa\le s_0/2)},\qquad
   F_\kappa(s_0)=\frac{2^\kappa}{c s_0^\kappa}\quad(0<s_0\le2).
```
Uniformity follows by continuity of the limit distribution and the uniform transform convergence, or by applying weak convergence to every sequence of the admissible parameters.

## 4. A lower bound and its two losses

Let $`\mathcal A_1`$ denote condition 1 alone in §1, still requiring $`D\mid n`$, with the union over $`D`$. For a fixed $`D`$ the Buchstab identity subtracts from the mass of multiples of $`D`$ the sum, over $`p<z`$ in $`\mathcal Q_D`$, of the masses of multiples of $`Dp`$ avoiding $`\mathcal Q_D`$ below $`p`$. This is exact by classifying excluded integers by the least offending prime. The analogous model identity is
```math
1-\sum_{\substack{p<z\\p\in\mathcal Q_D}}\theta_p V_D(p)=V_D(z).
```
Apply (2) to the terms being subtracted, with $`Q=Dp`$, $`y=p`$, $`R^2=X^\alpha/p`$. The excess over the model is controlled by the reciprocal probability minus one. Writing $`v=\log p/\log z`$, the upper parameter is $`S/v-1`$. On any interval bounded away from $`v=0`$ we have $`V_D(p)/V_D(z)=v^{-\kappa}(1+o(1))`$ and the sum weighted by $`\theta_p`$ tends to integration against $`\kappa\,dv/v`$. Consequently
```math
\frac{\Pr(\mathcal A_1)}{B}\ge1-L(S)-o(1),\qquad
 L(S)=\kappa S^{-\kappa}\int_S^\infty
              u^{\kappa-1}(F_\kappa(u-1)-1)\,du .                \tag{3}
```
Here $`u=S/v`$.

For the discarded region $`v\downarrow0`$, uniformly for $`y\ge2`$ and any subset $`\mathcal P`$ of the eligible primes below $`y`$,
```math
\log\mathbb E\exp(Z_{\mathcal P}/\log y)
 \le \sum_{q\in\mathcal P}\theta_q(q^{1/\log y}-1)
 \ll \sum_{q<y}\frac{\log q}{q\log y}\ll1 .
```
Thus for $`s_0`$ large the reciprocal probability at parameter $`s_0`$ minus one is $`O(e^{-s_0/2})`$. Also $`V_D(p)/V_D(z)\ll1/v`$ by Mertens for all primes, and the $`\theta_p`$-mass of each range $`w<v\le2w`$ is bounded. Summing these estimates over dyadic intervals proves that the omitted range contributes $`o(1)`$ as its upper endpoint tends to zero. This also proves continuity at $`S=2`$ in (3).

To impose condition 2, subtract at most the sum over split primes $`z\le p\le X^b`$ of the mass of multiples of $`Dp`$ in the first sieve. Apply (2) with $`y=z`$, $`R^2=X^\alpha/p`$. The parameter $`S-v`$ is bounded below by $`(\alpha-b)/a>0`$ at fixed $`\xi`$. Chebotarev bounds the further loss after division by $`B`$ by
```math
J(S,b/a)+o(1),\qquad J(S,b/a)=\tfrac16\int_1^{b/a}
                                     F_\kappa(S-v)\,\frac{dv}{v}.       \tag{4}
```
As $`\xi\downarrow0`$ this tends to $`J(2,2)`$, since $`F_\kappa(w)\ll w^{-2/3}`$ near zero, an integrable singularity. This step takes the large-$`X`$ limit at fixed $`\xi`$ first.

To impose condition 3, if $`m`$ has two primes above $`X^b`$, the remaining factor is below $`2X^{2\xi}`$. In particular $`m`$ has no prime with $`f=0`$ in $`[X^{3\xi},z)`$ for large $`X`$. In (2) with $`Q=D`$ enlarge the first sieving set by this interval of 3-cycle primes. The product divided by $`V_D(z)`$ is $`(3\xi/a)^{1/3}+o(1)`$ by Chebotarev. The reciprocal probability is at most $`F_1(S)+o(1)`$ since adding all other eligible primes only increases $`Z_{\mathcal P}`$ in the natural coupling. Thus this last loss divided by $`B`$ is bounded by
```math
F_1(S)(3\xi/a)^{1/3}+o(1).                 \tag{5}
```
It tends to zero in the iterated limit. The distinction between one and two very large primes here is important. A single large split prime may remain, and then $`X^b z^2>2X`$ excludes two transpositions, as required in §1.

## 5. Checking the positive margin

We give explicit bounds at $`S=2`$, with $`\kappa=2/3`$ throughout. First $`c>0.73`$, since log convexity gives
```math
c^{-1}\le e^{2\gamma/3}\Gamma(3/2)^{2/3}\Gamma(2)^{1/3}
          = e^{2\gamma/3}(\pi/4)^{1/3}<1/0.73.
```
For example $`\gamma<0.58`$ follows from the 200th harmonic sum minus $`\log 200`$, and $`\pi<22/7`$ suffices.

For $`2\le u\le3`$, substitute $`w=u-1`$ and bound
```math
\int_1^2 (w+1)^{-1/3}w^{-2/3}\,dw
      \le(2/3)^{1/3}\log 2.
```
Thus this part of $`L(2)`$ is at most $`1-(3/2)^\kappa+\kappa (2/3)^{1/3}(\log 2)/c`$. For $`u\ge3`$ use
```math
F_\kappa(u-1)-1\le c^{-1}\Pr(Y_\kappa>(u-1)/2),\qquad
 \mathbb E(Y_\kappa-1)_+=\kappa-1+\frac c{1+\kappa}.
```
The latter identity follows by integrating the distribution on $`[0,1]`$. Bounding $`u^{\kappa-1}`$ by $`3^{\kappa-1}`$ and integrating the tail gives the further loss at most
```math
2\kappa\,2^{-\kappa}3^{\kappa-1}
           \left(\frac1{1+\kappa}+\frac{\kappa-1}c\right).
```
Combining the terms before inserting the lower bound for $`c`$ gives
```math
L(2)\le 1-(3/2)^\kappa+\kappa (2/3)^{1/3}
                  \left(\frac35+\frac{\log 2-1/3}{c}\right)<0.328 .
```
For the other term,
```math
J(2,2)=\frac{2^\kappa}{6c}
             \int_0^1\frac{w^{-\kappa}}{2-w}\,dw
        =\frac{2^\kappa}{6c}
             \sum_{j\ge0}\frac{2^{-j-1}}{j+1/3}<0.643.
```
The series is below $`1.773`$ by summing $`j=0,\ldots,7`$ and bounding the rest by $`2^{-8}/(8+1/3)`$. The displayed estimates use only $`\log 2<0.694,\ (3/2)^{2/3}>1.31,\ (2/3)^{1/3}<0.874,\ 2^{2/3}<1.588`$ and the lower bound for $`c`$.

It follows that for all sufficiently small fixed $`\xi>0`$, the sum of the three limiting losses in (3)–(5) is below $`0.98`$. This gives $`\Pr(\mathcal A)/B\ge0.02-o(1)`$. The upper bound follows immediately from (2) at $`Q=D`$, $`y=z`$ with all eligible primes used for the reciprocal probability, giving $`\Pr(\mathcal A)/B\le F_1(S)+o(1)`$. This proves (1).

## 6. A fixed bound on the number of prime factors

Fix $`\xi`$ as in §5 and then a sufficiently small constant $`0<\nu<3\xi`$. Add to condition 1 the requirement that no prime with $`f=0`$ below $`X^\nu`$ divide $`m`$. Call the resulting set $`\mathcal A_\nu`$. Now
```math
\boxed{\displaystyle
   \Pr(\mathcal A_\nu)\asymp_{E,\xi,\nu} \frac{t}{\log X},\qquad
   \omega(n)\le s/2+\lfloor1/\nu\rfloor,\qquad
   \dim\operatorname{Sel}_2(E^{(n)})\le2
          \ \text{on the positive-weight support}.}               \tag{6}
```
The count of distinct prime factors follows since every remaining prime of $`m`$ is at least $`X^\nu`$, $`m\le2X`$, and $`\nu`$ is fixed.

Here is the uniformity needed for the extra sieve. Replace $`\mathcal Q_D`$ by its union with the primes $`q\nmid HD,\ f(q)=0,\ q<X^\nu`$, and denote the resulting products and normalizer by $`V_D^\nu(y)`$ and $`B^\nu`$. Thus
```math
B^\nu\sim B\,(t/(\nu\log X))^{1/3}.
```
Write $`\tau=\nu/a`$. At $`y=z^v`$ with $`v>0`$ in a compact interval through $`v=1`$, the limiting variable for the reciprocal probability is
```math
Y_\kappa+\min(1,\tau/v)\,Y_{1/3}
```
with independent summands. Indeed the extra primes are disjoint from the others, and their contribution in the transform in §3 stops at $`\min(1,\tau/v)`$. Uniformity on compact positive intervals follows by the same transform estimate, also along sequences $`v\to\tau`$. Denote the reciprocal of the probability of this variable lying at most $`u/2`$ by $`F_{\tau,v}(u)`$. It is at most $`F_1(u)`$ by coupling since $`Y_\kappa+Y_{1/3}`$ has law $`Y_1`$. For fixed positive $`v,u`$, it tends to $`F_\kappa(u)`$ as $`\nu\downarrow0`$.

For $`0<v\le1`$ bounded away from zero we have
```math
\frac{V_D^\nu(z^v)}{V_D^\nu(z)}
      \longrightarrow v^{-\kappa}\max(1,\tau/v)^{1/3}.
```
In (3), before the change of variable, the new loss is therefore
```math
\int_0^1
    \left(\kappa+\tfrac13{\bf1}_{v<\tau}\right)
    v^{-\kappa}\max(1,\tau/v)^{1/3}
       \big(F_{\tau,v}(S/v-1)-1\big)\,\frac{dv}{v}.
```
The same exponential moment estimate as in §4 bounds the tail at zero uniformly in $`\nu`$, since the product ratio is at most $`O(1/v)`$. Away from zero the bound $`F_1(S/v-1)`$ suffices. Dominated convergence shows that this loss tends to $`L(S)`$ as $`\nu\downarrow0`$. In (4) replace $`F_\kappa(S-v)`$ by $`F_{\tau,1}(S-v)`$, which converges under the integral since $`S-b/a>0`$ is now fixed. In (5) the additional interval starts above $`X^\nu`$. Its product ratio is unchanged, and the all-prime upper bound on the reciprocal probability still applies.

This proves a positive lower bound for $`\Pr(\mathcal A_\nu)/B^\nu`$ by choosing $`\nu`$ sufficiently small after $`\xi`$. The upper bound follows as in §5. The normalizer $`B^\nu`$ itself is a finite product and sum of local factors. The normalized probability therefore stays between fixed positive constants, proving (6).

## 7. Consequences for the arithmetic sum

For either set above, use its normalizer $`B`$ or $`B^\nu`$ in place of $`B_H(z)`$ in §3 of [`rough.md`](rough.md). The restricted statistic is bounded above and below by fixed positive multiples of the unrestricted one. In particular its smoothed logarithm after the same height factor differs from $`\log(C_Ed_E^2/(\Omega_E R_E\prod_p c_p(E)))`$ by $`O(1)`$. These are two-sided bounds. The sieve does not give an error tending to zero for these fixed prime restrictions.

Both sets have probability $`X^{-o(1)}`$. By the second-moment argument in §5 of the rough twists note, each contains $`X^{1-o(1)}`$ distinct parameters with
```math
|\mathrm{Ш}(E^{(n)})|=X^{1/2+o(1)}.
```
For the first set, even without a fixed bound on the number of 3-cycle prime factors, the local power of two in the formula there is bounded by $`2^{s+2}`$ because these extra primes contribute zero to $`f`$. On the positive-weight support one has
```math
|\mathrm{Ш}(E^{(n)})[2^k]|\le 2^{2k}.
```
Thus, for every fixed $`0<\epsilon<1`$, simultaneously for
```math
k\le (1-\epsilon)\frac{\log X}{4\log 2},
```
the ratio of the full order to this truncated order is at least $`X^{\epsilon/2-o(1)}`$ on a subset of relative mass $`1-o(1)`$ in each restriction. Replacing the order by the truncated order in either restricted sum loses all but an $`o(1)`$ fraction of its mass. No conclusion follows here on the entire 2-primary part for twists with nonzero 2-Selmer space or on the full order of the original Sha.

**Checks.** I checked the finite quadratic form in §2 by exact rational expansion in 62 examples, using the initial segments of $`5,7,11,13,17`$, every squarefree divisor of their product as $`R`$, and model probabilities $`(p-1)/p^2`$. I checked the last rational bounds in §5 by exact arithmetic as well. These checks concern the formulas and the numerical margin, leaving the analytic estimates conditional on the stated inputs. There is no independent review or formal verification here.

## 8. Dimension zero with a weaker bound for the mass

In this section only, assume in addition the extended Riemann hypothesis for Dedekind zeta functions as stated in the theorem labeled `r:main` at [The / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex). Use classical effective Chebotarev under this hypothesis.

Require $`m=p`$ to be a single 3-cycle prime in the progression $`p\equiv D^{-1}\bmod H`$. Take a fixed interval $`[u_1,u_2]\subset(1,2)`$ on which $`\Phi`$ is bounded below by a positive constant. For the 2-division field $`K`$ one has
```math
K\cap\mathbb Q(\zeta_H)=K^{A_3}
```
for large $`T`$. Indeed this quadratic subfield is contained in the cyclotomic field by the conductor condition in §1, and it is the maximal abelian subextension of $`K`$. The progression is compatible on that intersection because all prime factors of $`D`$ split in $`K`$. Thus in $`L=K\mathbb Q(\zeta_H)`$ the desired Frobenius elements form a conjugacy class of size two in a group of order $`3\varphi(H)`$. Both 3-cycles occur since the restriction to $`\operatorname{Gal}(K/\mathbb Q)`$ is onto.

The effective Chebotarev error in counting these primes up to $`x\asymp X/D`$ is $`X^{1/2+o(1)}`$, uniformly here. Indeed $`[L:\mathbb Q]\ll H`$ and $`\log|\Delta_L|\ll_E H\log(2H)`$, the latter for example by the discriminant bound for a compositum and the cyclotomic discriminant formula. These quantities and $`D`$ are $`X^{o(1)}`$, so even a bound of the form $`O([L:\mathbb Q]\sqrt x(\log|\Delta_L|+[L:\mathbb Q]\log x)\log x)`$ suffices. The finitely many ramified primes at each level all lie below the intervals being counted. The prime count in each interval $`[u_1 X/D,u_2 X/D]`$ is therefore asymptotic to $`2(u_2-u_1)X/(3\varphi(H)D\log X)`$ uniformly in $`D,t`$.

The representations $`n=Dp`$ are unique, and $`\sum_{D\in\mathcal D}1/D\asymp_E1`$ by the same fixed-field prime sums as in §2 of the rough twists note. We obtain
```math
\#\{n=Dp:\ u_1 X\le n\le u_2 X,\ p\ \text{as above}\}
  \sim \frac{2(u_2-u_1)X}{3\varphi(H)\log X}
          \sum_{D\in\mathcal D}\frac1D
  =X^{1-o(1)}.
```
All these twists have exactly $`s/2+1`$ prime factors in the parameter, trivial 2-Selmer group by (1) of the rough twists note since $`f(p)=0`$, and consequently rank zero and odd Sha order under finiteness. The low-rank formula of [`twists.md`](twists.md), §1, gives
```math
L(E^{(n)},1)=
 \frac{\Omega_E\prod_v c_v(E)\,2^s\,|\mathrm{Ш}(E^{(n)})|}
      {\sqrt n\,|E^{(n)}(\mathbb Q)_{\rm tors}|^2}
          \gg_E X^{-1/2},
```
where the product is over finite primes and torsion is uniformly bounded. The original total weight is $`X^{1+o(1)}`$ by the progression estimate. Thus the count gives a probability lower bound $`X^{-1/2-o(1)}`$. A lower bound $`X^{-o(1)}`$ for this probability remains unproved. In particular the size and concentration assertion of §7 does not follow for this dimension-zero set.
