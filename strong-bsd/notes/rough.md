# Recovering the leading term on twists with few prime divisors

This note uses the inputs and conventions of
[`twists.md`](twists.md) and [`truncation.md`](truncation.md).
The analytic estimate is (7) of [`progression-average.md`](progression-average.md).
The other sieve inputs below are the classical dimension-one linear sieve and its fundamental lemma. I use Chebotarev in fixed extensions only. The conclusions are conditional on these inputs. I do not have the comparison with the full Sha of the original curve.

## 1. Three conclusions

Fix $`E/\mathbb Q`$ and write $`s=\dim_{\mathbb F_2}\operatorname{Sel}_2(E)`$. Start with even rank. As in the twists note, take $`T\le t\le2T`$, $`X=\exp(\exp(3T))`$, $`H=H(t)`$. Use the probability measure on positive squarefree $`n\equiv1\bmod H`$ with weights
```math
\Phi(n/X)L(E^{(n)},1)=b\Phi(n/X)U_0(n).
```
Write $`A_n=E^{(n)}`$. These weights are supported on rank-zero twists under the stated low-rank and vanishing inputs. The following statements hold uniformly in $`t`$.

* One may recover the logarithm of $`C_E d_E^2/(b R_E)`$ from the same smoothed statistic after restricting to a prescribed set of twists with at most $`s+u(T)`$ prime factors. Here $`u(T)\to\infty`$ can grow arbitrarily slowly. A local normalization of the restricted sum is required. In this set the two 2-Selmer groups have zero intersection. The dimension of the twisted one is at most $`s+2u(T)`$.
* A more restrictive set with at most $`s+3`$ prime factors still has probability $`\gg_E t/\log X`$. There are $`X^{1-o(1)}`$ distinct parameters in it with $`\#\mathrm{Ш}(A_n)=X^{1/2+o(1)}`$, trivial 2-Selmer intersection and twisted 2-Selmer dimension at most $`s+6`$. For this set I get two-sided bounds on the leading-term statistic, with a fixed loss.
* When the image on $`E[2]`$ is $`S_3`$, replace $`s`$ in the prime counts by $`s/2`$, the first dimension bound by $`2u(T)`$, and the second by **four**, independently of the rank or the size of $`\mathrm{Ш}(E)[2]`$. In particular for $`0<\epsilon<1`$, all
```math
k\le (1-\epsilon)\frac{\log X}{8\log 2}
```
simultaneously give $`\#\mathrm{Ш}(A_n)/\#\mathrm{Ш}(A_n)[2^k]\ge X^{\epsilon/2-o(1)}`$ on the indicated $`X^{1-o(1)}`$ parameters. This is a bound on truncation by exponent, with no upper bound on the entire 2-primary part.

## 2. Choosing the primes that detect the original classes

Let $`V=E[2]`$, $`K=\mathbb Q(V)`$. Choose a list of Frobenius conjugacy classes of length $`l\le s`$ in a fixed finite Galois extension, all split in $`K`$, such that localization on $`\operatorname{Sel}_2(E)`$ at any tuple of primes in those classes is injective. To see this, take a basis of cocycles, cut out the finite extension given by the cocycles and the action on $`V`$, and use $`H^1(\operatorname{Gal}(K/\mathbb Q),V)=0`$ as in the truncation note. A nonzero element of the remaining kernel has nonzero value on some element over $`K`$. Adding the corresponding conjugacy class cuts the kernel dimension by at least one. Conjugation acts on every value in a column by the same invertible linear map, preserving this kernel.

For image $`S_3`$, the joint map over $`K`$ has image all of $`V^s`$. Its image is a submodule. The module $`V`$ is simple and its equivariant endomorphisms are the scalars $`\mathbb F_2`$. A proper submodule of the semisimple module $`V^s`$ would be killed by some nonzero equivariant linear combination to $`V`$, contradicting independence after restriction. Thus the columns can be chosen to detect two basis elements at a time, mapping them to a basis of $`V`$ and mapping all other elements of the chosen basis to zero. Also $`s`$ is even, by Kummer exactness, even rank, no rational 2-torsion and the perfect alternating pairing on finite Sha. We obtain $`l=s/2`$.

For $`1\le i\le l`$ choose the $`i`$-th prime $`p_i`$ with the prescribed Frobenius in
```math
e^{(2i+1)T}<p_i\le e^{(2i+2)T}.
```
Use all such choices and write $`\mathcal D`$ for the set of products $`D=\prod_i p_i`$, including the single empty product when $`l=0`$. Thus $`D=X^{o(1)}`$ uniformly and $`(D,H)=1`$. Put
```math
\theta_p=\frac{p^{-1}-p^{-2}}{D_p(0)},\quad
   \Theta(D)=\prod_{p\mid D}\theta_p,\qquad
   V_H(z)=\prod_{p<z,\ p\nmid H}(1-\theta_p).
```
Since $`\theta_p=1/p+O_E(1/p^2)`$, Chebotarev and partial summation give
```math
\sum_{D\in\mathcal D}\Theta(D)\asymp_E 1 .
```
For each class of density $`c_i>0`$, its individual sum tends to $`c_i\log((2i+2)/(2i+1))`$. The intervals are disjoint.

Restrict to $`n=Dm`$, $`D\in\mathcal D`$, all prime factors of $`m`$ at least $`z`$, with $`z`$ above all the displayed intervals. The decomposition is unique. At each prime dividing $`n`$ the original and twisted Kummer conditions are transverse. The localization of the original Selmer space is injective by construction. Localization of the twisted space at the primes of $`n`$ is injective too, since an element of the kernel belongs to the original space. Reciprocity gives orthogonality of the two images under the perfect pairing between the complementary local spaces. In particular, writing $`f(p)=\dim_{\mathbb F_2}E(\mathbb F_p)[2]`$, we get
```math
\operatorname{Sel}_2(E)\cap\operatorname{Sel}_2(A_n)=0,\qquad
 \dim\operatorname{Sel}_2(A_n)\le 2l-s+\sum_{p\mid m}f(p).          \tag{1}
```
All identifications refer to the canonical identification of the 2-torsion modules. For the local proof see the section on loss of Selmer classes in the truncation note.

## 3. The normalized mass

Define the explicit factor
```math
B_H(z)=V_H(z)\sum_{D\in\mathcal D}
                       \prod_{p\mid D}\frac{\theta_p}{1-\theta_p}
                   \asymp_E \frac{t}{\log z}.                    \tag{2}
```
The estimate follows from Mertens' product formula because all the omitted small primes up to $`e^t`$ divide $`H`$. Write $`P(z)`$ for the probability of the restriction in §2. For each fixed $`D`$ the sieve is applied to multiples of $`D`$ with sieving primes $`p\nmid HD`$. For squarefree $`a`$ supported on those primes the mass of multiples of $`Da`$ is
```math
\Theta(D)\Theta(a)+r(Da).
```
For any fixed $`\alpha<1/2`$, the total of $`|r(Da)|`$ for $`D\in\mathcal D,\ a\le X^\alpha`$ saves a fixed power of $`X`$ by the summed estimate. Multiplicities and any fixed power of a divisor function cost only $`X^{o(1)}`$. The same observation allows a further prime $`p`$ in the modulus when $`ap\le X^\alpha`$. Thus all sieve remainders below are negligible even relative to (2). The dimension-one upper product condition follows uniformly from
```math
\prod_{\substack{w\le p<y\\p\nmid HD}}(1-\theta_p)^{-1}
      \le \frac{\log y}{\log w}(1+O_E(1/\log w))\qquad(2\le w<y),
```
by Mertens and the summable corrections, enlarging the constant for small $`w`$. One can omit the initial primes up to $`e^t`$ from the sieving set in every application.

Take $`z=X^{1/u(T)}`$ with $`u(T)\to\infty`$, $`u(T)\le T`$. By the fundamental lemma at level $`X^\alpha`$, say $`\alpha=1/5`$,
```math
P(z)=B_H(z)(1+o(1)).                   \tag{3}
```
Indeed the sieve parameter $`\alpha u(T)`$ tends to infinity, and the product at fixed $`D`$ is $`V_H(z)/\prod_{p\mid D}(1-\theta_p)`$. The smaller level from §6 of [`progression.md`](progression.md) already suffices here. Take $`u`$ integer. Since $`z^{u+1}>2X`$, at most $`u`$ primes divide $`m`$. For a faster growing requested bound one may use its minimum with $`\lfloor T\rfloor`$.

Let $`U_X^{\rm res}(t)`$ be the sum $`U_X(t)`$ of the twists note restricted by §2, divided by $`B_H(z)`$. This uses only local factors, the prescribed prime sets and low-rank arithmetic. By (3), $`U_X^{\rm res}(t)/U_X(t)=1+o(1)`$ uniformly. Hence
```math
\int_1^2\phi(v)\log\!\left(\sqrt2\,Z(Tv)^2 U_X^{\rm res}(Tv)\right)dv
           = \log\!\left(\frac{C_Ed_E^2}{bR_E}\right)+o(1).       \tag{4}
```
This step only requires relative convergence. No claim about the original superpolynomial rate for arbitrary $`u`$ is needed.

## 4. At most three more prime factors

We now keep the number of factors bounded. Take the rational constants
```math
\alpha=0.495,\quad S=3.9,\quad v=S/\alpha,\quad
        z=X^{1/v},\qquad u_*=2.1 .
```
For image $`S_3`$ set $`w(p)=1`$ when $`p`$ splits completely in $`K`$, and $`w(p)=3/4`$ otherwise. For all other images take $`w(p)=3/4`$ everywhere. Let $`\mathcal A`$ be the subset of §2 at this $`z`$ satisfying
```math
\sum_{p\mid m} w(p)<3.
```
It has $`\omega(m)\le3`$, and in the $`S_3`$ case $`\sum_{p\mid m} f(p)\le5`$, since three split primes cannot occur. By (1) and the even dimension of $`\mathrm{Ш}(A_n)[2]`$ on the rank-zero support for this image, the latter bound gives $`\dim\operatorname{Sel}_2(A_n)\le4`$.

Here is the dimension-one linear sieve input in the normalization used below. For nonnegative weights with multiplicative local densities satisfying the upper product condition in §3, the mass left by sieving primes $`<z`$ at level $`D_0`$, divided by the initial model mass times the sieve product, lies between $`f_1(b_0)-o(1)`$ and $`F_1(b_0)+o(1)`$, apart from the summed remainders, where $`b_0=\log D_0/\log z`$. We use the classical Rosser–Iwaniec functions
```math
f_1(b_0)=\frac{2e^\gamma}{b_0}\log(b_0-1)\quad(2\le b_0\le4),
       \qquad F_1(b_0)=\frac{2e^\gamma}{b_0}\quad(0<b_0\le3).
```
For upper bounds below parameter 1 the same expression follows directly from the upper bound at 1 by sieving only up to $`D_0`$ and applying the upper product condition to the remaining interval. The errors are uniform on the compact parameter intervals used here. We also use $`F_1(S)<\infty`$.

The indicator of $`\mathcal A`$ on the sifted set has the lower bound
```math
\frac{3-u_*-o(1)-
              \sum_{p\mid m}(w(p)-u_*\log p/\log X)_+}{3-u_*}.
                                                                    \tag{5}
```
Take the $`o(1)`$ in the numerator to be $`u_*\log 2/\log X`$. This holds because $`\log m\le\log(2X)`$. The subtracted terms involve $`z\le p<X^{1/u_*}`$, with $`1/u_*<\alpha`$.

Apply the lower sieve at level $`X^\alpha`$ to the constant term. For a subtracted term with $`\beta=\log p/\log X`$, apply the upper sieve to the multiples of $`Dp`$ at level $`X^\alpha/p`$. The sieving primes are unchanged and the model acquires the factor $`\theta_p`$. The upper parameter is $`v(\alpha-\beta)\in[v(\alpha-1/u_*),S-1]\subset(0,3)`$. The summed errors are allowed by §3, including multiplicities. Chebotarev and partial summation for primes with each weight then give
```math
\frac{\Pr(\mathcal A)}{B_H(z)}
  \ \ge\
 \frac{2e^\gamma}{S(3-u_*)}
       \left((3-u_*)\log(S-1)-\sum_w \delta_w I(w)\right)-o(1),      \tag{6}
```
where $`\delta_w`$ denotes the proportion of primes with that weight, and
```math
\begin{split}
 I(w)&=\int_{1/v}^{w/u_*}\frac{w-u_*\beta}{\beta(1-\beta/\alpha)}\,d\beta\\
     &=w\log(wv/u_*)+(u_*\alpha-w)
             \log\!\left(\frac{1-w/(u_*\alpha)}{1-1/S}\right).
 \end{split}
```
In particular $`I(3/4)<0.492,\ I(1)<1.205,\ (3-u_*)\log(S-1)>0.958`$. These inequalities can be checked by writing each logarithm as $`2\sum_{j\ge0}y^{2j+1}/(2j+1)`$, $`y=(x-1)/(x+1)`$ for argument $`x`$, with the tail after $`j=199`$ bounded by $`2|y|^{401}/(401(1-y^2))`$. As $`\delta_1\le1/6`$, the right side in (6) is bounded away from zero. The upper sieve at parameter $`S`$ gives the opposite bound $`\Pr(\mathcal A)/B_H(z)\le F_1(S)+o(1)`$. This proves the asserted order of mass. Dividing the restricted arithmetic sum by (2) now gives corresponding fixed lower and upper factors in the exponential of (4). There is no assertion of an asymptotic at fixed $`S`$.

## 5. Size of Sha and the remaining mass

The probability of $`L(E^{(n)},1)`$ outside $`[X^{-\eta},X^\eta]`$, for fixed $`\eta>0`$, is $`O_\eta(X^{-\eta/2+o(1)})`$ by the count and second moment in the truncation note. Both (3) and (6) retain probability $`X^{-o(1)}`$. A diagonal choice $`\eta\to0`$ gives $`L(E^{(n)},1)=X^{o(1)}`$ on a set of relative probability $`1-o(1)`$ in each restriction. Individual masses there are at most $`X^{-1+o(1)}`$. Hence there are $`X^{1-o(1)}`$ distinct $`n`$ in each case. By the local comparison of the twists note,
```math
\#\mathrm{Ш}(A_n)=\frac{d_{A_n}^2\sqrt n\,L(E^{(n)},1)}
                                {b\,2^{\sum_{p\mid n}f(p)}}
                     =X^{1/2+o(1)}
```
there, since torsion is bounded and the number of primes is $`O_E(1+T)`$. For a dimension bound $`B`$ from (1),
```math
\#\mathrm{Ш}(A_n)[2^k]\le 2^{kB}.
```
This proves the stated exponent range. More generally $`kB\log2\le(1-\epsilon)\log X/2`$ loses all but $`o(1)`$ of the corresponding restricted mass, by bounding the exceptional fraction trivially by one and the rest by $`X^{-\epsilon/2+o(1)}`$.

In (4) one may choose $`u(T)\to\infty`$ so slowly that $`k(T)(s+2u(T))=o(\log X)`$ for any prescribed $`k(T)=o(\log X)`$. Thus an exact limiting statistic can be chosen to lose asymptotically all its mass at any such truncation. This is a statement about these selected statistics. It does not give a bound for the whole 2-primary part or for every way of averaging.
