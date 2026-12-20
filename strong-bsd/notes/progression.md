# A simultaneous estimate for progressions and squarefree divisibility

This addresses the uniformity needed in §1 of [`twists.md`](twists.md) and (2) of [`truncation.md`](truncation.md). The estimate below uses the source's fixed-form quadratic large sieve consequence, its Poisson identity and the classical symmetric-square input. The new calculation at nonzero frequency uses one additive Fourier bound for a periodic multiplier, keeping the entire progression phase inside that multiplier. It does not use a first moment uniform in the progression as an input.

Source for the stated inputs at commit da599f2cecbc41da346df8a6f7af76ef37f27771

[Goldfelds / build/sections/01-nonvanishing.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/01-nonvanishing.tex)

## 1. Statement

Fix $`E/\mathbb Q`$ of conductor $`N`$, its normalized weight-two form $`f`$, coefficients $`\lambda(m)=a_m/\sqrt m`$ in unitary normalization, $`Q=\sqrt N/(2\pi)`$, and $`\Phi\in C_c^\infty((1,2))`$. Take $`H`$ divisible by $`8`$ and $`N`$, $`(a,H)=1`$, $`\sigma=\pm1`$, $`\sigma a\equiv1\bmod4`$. Take $`j=0`$ or $`1`$ so that all the twists considered have root number $`(-1)^j`$. Let $`q`$ be squarefree, positive and prime to $`H`$. Put
```math
S(q)=\sum_{\substack{n\equiv a\bmod H\\q\mid n}}\mu^2(n)\Phi(n/X)
                           L^{(j)}(E^{(\sigma n)},1).
```
Terms with $`\mu^2(n)=0`$ are omitted. Define
```math
\begin{split}
 H_p(z)&=1+(1-1/p)\sum_{l\ge1}\lambda(p^{2l})p^{-l(1+2z)},\qquad
 D_p(z)=H_p(z)-p^{-2},\\
 L_H(z)&=\prod_{p\mid H}\sum_{l\ge0}
              \lambda(p^l)\chi_{\sigma a}(p^l)p^{-l(1/2+z)},\\
 M_q(z)&=e^{z^2}\Gamma(1+z) Q^z \left(\int\Phi(t)t^z\,dt\right)
       L_H(z)\prod_{p\nmid Hq}D_p(z)
                 \prod_{p\mid q}(p^{-1}-p^{-2}).
 \end{split}
```
Here the character on primes of $`H`$ is evaluated by the prescribed local class, including modulo 8. As usual the infinite product is continued by symmetric-square factorization. For $`X\ge2`$, $`Hq\le X^{1/2}`$, and any fixed $`\epsilon>0`$,
```math
\boxed{\displaystyle
 S(q)=\frac{2X}{H}\operatorname*{Res}_{z=0}
                 \frac{X^z M_q(z)}{z^{1+j}}
       +O_{E,\Phi,\epsilon}\big(X^{5/6+\epsilon}(Hq)^{1/3}\big).
 }                                                                \tag{1}
```
The error is smaller than $`X/(Hq)`$ by a fixed power throughout $`Hq\le X^{1/8-\delta}`$, on choosing $`\epsilon`$ sufficiently small for fixed $`\delta>0`$. The implied constants are independent of $`a,H,q`$.

## 2. Sieve and main term

Use the source's approximate functional equation with
```math
V(y)=\frac1{2\pi i}\int_{(2)}
            e^{z^2}\Gamma(1+z)y^{-z}\frac{dz}{z^{1+j}} .
```
At $`j=0`$ use the even functional equation with a simple pole, and at $`j=1`$ use the odd functional equation and the central zero. In both cases use the expression
```math
2\sum_{m\ge1}
             \lambda(m)\chi_{\sigma n}(m)m^{-1/2} V(m/(Qn))
```
also to extend the summand to nonsquarefree $`n`$.

Expand $`\mu^2`$ and retain $`d\le Y`$, $`1\le Y\le\sqrt X`$. The omitted part costs $`O_\epsilon(X^{1+\epsilon}/Y)`$, by the square-tail argument of source lines 103–175. Specifically write $`n=t v^2`$ with $`t`$ squarefree. For omitted terms $`v>Y`$ and there are at most $`d(v)`$ square-divisor choices, where $`d(v)`$ now denotes the divisor function. After taking absolute values discard the progression and the $`q`$-condition, retaining fundamental $`\sigma t`$ and coprimality to $`2N`$. On a fixed sufficiently small positive Mellin line the omitted Euler polynomials cost $`O_\epsilon(v^\epsilon)`$. Cauchy–Schwarz and the second moment in lines 103–144 give the stated bound after decreasing the small exponents, since $`\sum_{v>Y} v^{-2}\ll1/Y`$. Neither kernel has a pole on that positive line.

For a retained $`d`$ one has $`(d,H)=1`$, and requires divisibility by $`J=[q,d^2]`$. Thus $`(J,H)=1`$, $`d^2\le J\le q d^2`$, and the squarefree part $`J_0`$ in $`J=J_0 w^2`$ divides $`q`$. Write $`m=m_1 l`$ where $`m_1\mid H^\infty`$, $`(l,H)=1`$. The source's Poisson identity, lines 177–207, applies with this $`J`$, since the progression in $`n/J`$ is $`c_J=aJ^{-1}\bmod H`$. At frequency zero $`l`$ must be square, and the character with numerator $`\sigma JH`$ restricts to $`(l,J)=1`$. Before the common $`2X/H`$ the factor for this $`d`$ is
```math
\frac{\mu(d)}{J}\prod_{p\nmid HJ}H_p(z).
```
The common kernel factors and $`L_H`$ are as in §1. Sum the residues over all $`d`$. A prime outside $`Hq`$ gives $`H_p-p^{-2}`$. A prime of $`q`$ gives $`p^{-1}-p^{-2}`$ since both alternatives exclude that prime from $`l`$. This proves the main term including derivatives.

For clarity, shift the zero-frequency contour to $`\Re z=-1/4+\rho`$ with small fixed $`\rho>0`$. The correction to the symmetric-square Euler factor is $`1+O(p^{-2-4\Re z}+p^{-2-2\Re z})`$ as in source lines 226–258. It is absolutely summable there. Omitted prime corrections are skipped, and the inverse symmetric-square Euler polynomials and $`L_H`$ cost $`O_{\epsilon,\rho}((HJ)^\epsilon)`$, since each is absolutely bounded per prime. The fixed symmetric square has polynomial growth on the strip, with the CM factorization understood as in the source. This gives total shifted error $`O_\epsilon(X^{3/4+\epsilon})`$ after taking $`\rho`$ small enough and summing $`J^{-1}(HJ)^{o(1)}`$ over retained $`d`$. Extending the residues costs $`O_\epsilon(X^{1+\epsilon}/Y)`$ by the same product estimates on a fixed small circle about zero and $`J\ge d^2`$. Equivalently differentiate at zero, where the logarithmic factors are absorbed into the small powers. All of these estimates allow $`\epsilon`$ to be decreased before combining them.

## 3. A partial sum bound retaining the phase

Write $`e(x)=\exp(2\pi i x)`$. For the fixed form one has uniformly in $`x`$
```math
\sum_{n\le V}\lambda(n)e(nx)
                           \ll_E \sqrt V\log(2V).                \tag{2}
```
Indeed $`y|f(x+iy)|`$ is bounded on the upper half-plane by modularity and cuspidality. At height $`1/V`$, extracting the initial Fourier sum by convolution with the one-sided Dirichlet kernel costs $`O(\log(2V))`$ in $`L^1`$. This gives $`O(V\log(2V))`$ for the exponential sum of $`a_n e^{-2\pi n/V}`$, uniformly for every shorter partial sum. Remove the exponential by partial summation, then pass to $`\lambda(n)`$ by dyadic summation. If $`b(n)`$ is any multiplier of modulus at most one and period $`M`$, the right side in (2) acquires a factor at most $`\sqrt M`$ by finite Fourier inversion, Parseval and Cauchy–Schwarz.

For nonzero Poisson frequency $`\nu`$, define the multiplicative coefficients
```math
A(l)=1_{(l,H)=1}\lambda(l)
        \frac{G_\nu(l)}{\epsilon_l\sqrt l}
                \left(\frac{\sigma JH}{l}\right),\quad
 G_\nu(l)=\sum_{y\bmod l}(y/l)e(\nu y/l).
```
Here $`\epsilon_l=1,i`$ according as $`l=1,3\bmod4`$, and the formula is only needed on odd $`l`$. Multiplicativity of the normalized Gauss sums follows by reciprocity, as in source lines 292–329. Define
```math
\chi(n)=(\sigma J_0 H\nu/n)
```
using the Kronecker symbol on odd integers and zero on even ones. This is a possibly imprimitive character of period dividing $`4HJ_0|\nu|`$. Then as a Dirichlet convolution $`A=(\lambda\chi)*c`$, where
```math
\sum_{d'\ge1}|c(d')|(d')^{-1/2-\rho}
                         \ll_{\rho,\epsilon,E}(HJ|\nu|)^\epsilon
                                                               \tag{3}
```
for every fixed $`\rho>0`$.

Indeed for $`p\nmid 2HJ\nu`$ the Euler series before correction is $`1+\lambda(p)\chi(p)p^{-s}`$. Multiplication by the inverse quadratic Hecke polynomial leaves no term in degree one, with bounded coefficients in degrees two and three. At an exceptional prime, $`|G_\nu(p^l)|\le p^l`$ already suffices. The absolute local sum on $`\Re s=1/2+\rho`$ is bounded by $`\sum_{l\ge0}(l+1)p^{-l\rho}`$ times a bounded factor from the inverse Euler polynomial. This costs $`O_\rho(1)`$ per exceptional prime, and hence $`O_{\rho,\epsilon}((HJ|\nu|)^\epsilon)`$ in total. In particular the square part of $`J`$ absent from the character conductor does not cause a power loss.

Set $`\omega(l)=\epsilon_l e(\nu c_J\bar l/H)`$ on the units modulo $`H`$, and zero otherwise. The order of multiplication matters. Expand the convolution for $`A`$ *before* treating $`\omega`$. For fixed $`d'`$, the multiplier $`n\mapsto\chi(n)\omega(d'n)`$ is bounded by one and has period dividing $`4HJ_0|\nu|`$. It follows from (2)–(3) that
```math
\sum_{l\le V} A(l)\omega(l)
          \ll_{\rho,E} \sqrt{Hq|\nu|}\,
                (HJ|\nu|)^\rho V^{1/2+\rho}.                    \tag{4}
```
In this step bound the logarithm in (2) by the small power of $`V/d'`$, using (3) at the same exponent. There is no separate factor for the number of progression characters.

## 4. Summing the nonzero frequencies

Put
```math
W(x,y)=\int_0^\infty\Phi(t)V(x/(Qt))e(-yt)\,dt .
```
For $`i=0,1`$, any $`B>0`$ and small fixed $`\rho>0`$,
```math
|(x\partial_x-y\partial_y)^i W(x,y)|
         \ll_{B,\rho} x^{-\rho}(1+x)^{-B}(1+|y|)^{-B}.
```
Move the Mellin line for $`V`$ to $`\rho`$ or far right according to $`x`$, and integrate by parts in $`t`$ as many times as needed. The extra derivative in the oscillatory argument is paid for by one more integration.

The Poisson formula at this frequency, omitting the outer $`2X/(HJ)`$ and the $`m_1`$ weight, is
```math
\sum_{l\ge1}\frac{A(l)\omega(l)}{l}
             W\left(\frac{m_1 l}{X},\frac{\nu X}{HJl}\right).
```
Let $`U=X/m_1`$ and $`R=|\nu|X/(HJ)`$. On a dyadic segment $`l\asymp V`$, partial summation with (4) bounds the sum by
```math
\ll\sqrt{Hq|\nu|}(HJ|\nu|)^\rho U^\rho V^{-1/2}
                   (1+V/U)^{-B}(1+R/V)^{-B}.
```
The dyadic sum of the last three factors is at most
$`C_A R^{-1/2}(1+R/U)^{-A}`$ with $`B=A+2`$. Take out the common decay using $`(1+V/U)(1+R/V)\ge1+R/U`$, then sum below and above $`R`$. This estimate holds even when $`R<1`$.

In the resulting bound the factor $`|\nu|^{1/2}`$ cancels against $`R^{-1/2}`$. For $`A`$ sufficiently large,
```math
\sum_{\nu\ne0}|\nu|^\rho(1+|\nu|m_1/(HJ))^{-A}
                              \ll_\rho (HJ/m_1)^{1+\rho}.
```
Include the weight $`|\lambda(m_1)|/\sqrt{m_1}`$. Its product with $`m_1^{-1-\rho}`$ is summable even without $`m_1\mid H^\infty`$. Restoring the prefactor $`2X/(HJ)`$ now gives the bound
```math
T_{\ne0}(J)\ll_{E,\Phi,\epsilon}
           X^{1/2+\epsilon}\,H\sqrt{qJ}.                        \tag{5}
```
Here $`HJ\le HqY^2\le X^{3/2}`$, so all the fixed small powers are absorbed by choosing $`\rho`$ sufficiently small. Summing (5) with $`J\le qd^2`$ costs $`O(X^{1/2+\epsilon}HqY^2)`$. Balance this against $`X^{1+\epsilon}/Y`$ with
```math
Y=X^{1/6}(Hq)^{-1/3}.
```
It lies in the permitted range. This proves (1).

## 5. Consequences

For $`q=1`$, $`a=\sigma=1`$, division by $`2X(\log X)^j/H`$ proves the asymptotic in (2) of the twists note, with error $`O(X^{-1/6+\epsilon}H^{4/3})`$ or better. For $`j=0`$ the main term at $`q`$ divided by that at 1 is exactly
```math
\prod_{p\mid q}\frac{p^{-1}-p^{-2}}{D_p(0)} .
```
If $`\Phi\ge0`$ has nonzero integral, $`M_1(0)^{\pm1}\ll_{\epsilon,E,\Phi} H^\epsilon`$ by the symmetric-square factorization and bounded positive local factors with bounded inverses. In particular the normalized divisibility estimate follows for $`H=X^{o(1)}`$ and every $`q\le X^{1/8-\delta}`$ prime to $`H`$, with a power saving even after summing the absolute probability errors over that range. Indeed the unnormalized errors up to $`Q_1`$ sum to
```math
O_\epsilon(X^{5/6+\epsilon}H^{1/3} Q_1^{4/3}),
```
and the main term at 1 is $`X^{1-o(1)}`$. The probability normalization at 1 costs at most a further $`X^{o(1)}`$ because the product of the main-term local probabilities is $`O_\epsilon(q^{-1+\epsilon})`$.

This proves the two uniform analytic estimates conditional on the stated inputs. It provides no evaluation of the resulting twist average by the original curve's Tate–Shafarevich group.

## 6. Stronger bounds from the omitted square divisors

Write $`D=Hq`$, and let $`\mathcal E(q)`$ denote the difference between $`S(q)`$ and its stated main term. The individual estimate improves to
```math
\begin{array}{lll}
 |\mathcal E(q)|\ll_\epsilon X^{5/6+\epsilon}
     & (D\le X^{1/3}) &\text{with the inputs of §1},\\
 |\mathcal E(q)|\ll_\epsilon X^{5/6+\epsilon}D^{-1/3}
     & (D\le X^{1/4}) &\text{also assuming elliptic RH over }\mathbb Q .
 \end{array}                                                     \tag{6}
```
In particular the second estimate saves a power relative to $`X/D`$ throughout $`D\le X^{1/4-\delta}`$. With just the inputs of §1 we also have
```math
\sum_{\substack{q\le R\\(q,H)=1}}\mu^2(q)|\mathcal E(q)|
       \ll_\epsilon X^{5/6+\epsilon}R^{2/3}
                  \qquad(H^3R^4\le X).                          \tag{7}
```
The summed estimate is useful when no zero-free region for the family is assumed. A further approach using the quadratic large sieve at the nonzero frequencies is treated separately.

First,
```math
J=q d^2/(q,d),\qquad
 \sum_{v>Y}(q,v)^\beta/v^2
 \le\sum_{g\mid q}g^{\beta-2}\sum_{w>Y/g}w^{-2}
 \ll_\epsilon q^\epsilon/Y\qquad(0\le\beta\le1).
```
Consequently the zero-frequency shift in §2 costs $`O(X^{3/4+\epsilon}/D)`$, and extending the residues costs $`O(X^{1+\epsilon}/(DY))`$. In the extension one may use the same bound with $`v^{-2+\rho}`$, losing an absorbable factor $`Y^\rho`$.

In the omitted terms $`n=tv^2`$, $`v>Y`$, necessarily $`(v,H)=1`$. The conditions on $`t`$ are a single progression modulo $`D/(q,v)`$. There are at most $`2X(q,v)/(Dv^2)+1`$ possible $`t`$ at this $`v`$. Cauchy–Schwarz on the small positive Mellin line, using that count and the unrestricted second moment as in §2, bounds the tail by
```math
\ll_\epsilon X^\epsilon
   \sum_{Y<v\le\sqrt{2X}}\left(\frac{X(q,v)}{Dv^2}+1\right)^{1/2}
                 \frac{\sqrt X}{v}
 \ll_\epsilon \frac{X^{1+\epsilon}}{Y\sqrt D}+X^{1/2+\epsilon}.
```
Here and below small exponents can be decreased before combining estimates. Balance against (5) summed over $`d`$ with $`Y=X^{1/6}D^{-1/2}`$. This proves the first line of (6).

For (7), choose a common $`Y`$. In the absolute tail sum first over $`q\mid tv^2`$. The additional factor is at most the divisor count of $`tv^2`$, hence $`O_\epsilon(X^\epsilon)`$. Apply the preceding argument with $`q=1`$, so the tail costs $`O_\epsilon(X^{1+\epsilon}/(Y\sqrt H)+X^{1/2+\epsilon})`$. The residue extensions and shifts sum with just a logarithm since their estimates retain $`1/q`$. The nonzero terms cost $`O_\epsilon(X^{1/2+\epsilon}H R^2Y^2)`$ by (5). Take $`Y=X^{1/6}H^{-1/2}R^{-2/3}`$, which is at least one in the indicated range.

For the second line of (6), the extra assumption is RH for the primitive elliptic twists appearing at squarefree $`t`$. In unitary normalization put $`\mathscr L_t(s)=L(E^{(\sigma t)},s+1/2)`$. For $`0<\eta<1/4`$, elliptic RH gives
```math
\mathscr L_t(1/2+\eta+i u)
         \ll_{E,\epsilon,\eta}(t(2+|u|))^\epsilon .
```
For completeness, the absolutely convergent bound at 2 and the functional equation of conductor $`Nt^2`$ at $`-1`$ give a polynomial bound on the intervening strip by Phragmén–Lindelöf. Apply Borel–Carathéodory to the Euler branch of $`\log\mathscr L_t`$ about $`2+i u`$ with outer radius $`3/2-\eta/4`$. On radius $`3/2-\eta/2`$ it is $`O_{E,\eta}(\log(2t(2+|u|)))`$. On radius $`1/2`$ it is bounded by absolute convergence. Hadamard's three-circles theorem at radius $`3/2-\eta`$ gives a power strictly below one on that logarithm. Exponentiation proves the bound.

In the extended summand at $`tv^2`$, the deleted local Euler factors cost at most $`\prod_{p\mid v}(1+p^{-1/2-\eta})^2\ll_\epsilon v^\epsilon`$. This follows directly by factoring its Mellin series, including when $`p\mid t`$. By the bound just proved and rapid vertical decay, the entire extended summand is $`O_\epsilon(X^\epsilon)`$ after taking $`\eta`$ small enough. Counting the omitted terms directly gives
```math
\ll_\epsilon X^{1+\epsilon}/(DY)+X^{1/2+\epsilon}.
```
Now take $`Y=X^{1/6}D^{-2/3}`$, proving (6).

For $`H=X^{o(1)}`$, (7) and the normalization argument of §5 give a power saving in the sum of the absolute probability errors for $`R\le X^{1/4-\delta}`$ in the even family. No high-rank leading coefficient formula has been used.
