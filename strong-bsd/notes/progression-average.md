# Summing the divisibility errors through level one half

Calculation. This uses the notation, residue and Poisson formula of §§1–4 of

[`progression.md`](progression.md)

The large-sieve argument below uses the quadratic large sieve of Heath-Brown in the form displayed at lines 110–116 of

[Goldfelds / build/sections/01-nonvanishing.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/01-nonvanishing.tex)

Lines 103–144 and 332–346 there explain the fixed-form second moment and the use of primitive twists. We make the dependence on the auxiliary conductor explicit. In addition to the analytic inputs of the progression note, we use standard newform twisting, including the conductor bound and local parameter bounds stated in §2 below. We do not assume a Riemann hypothesis or an individual Lindelöf bound.

## 1. Statement

Let $`E/\mathbb Q`$ have conductor $`N`$, with associated weight-two newform $`f`$ in unitary normalization. Fix $`\Phi\in C_c^\infty((1,2))`$. Let $`8\mid H,\ N\mid H,\ (a,H)=1,\ \sigma\in\{\pm1\},\ \sigma a\equiv1\bmod4`$. Choose $`j\in\{0,1\}`$ so that the twists $`E^{(\sigma n)}`$ at squarefree $`n>0,\ n\equiv a\bmod H`$ have sign $`(-1)^j`$. All sums over $`q`$ below are over positive squarefree integers prime to $`H`$. Use $`M_q`$ of §1 of the progression note, and put
```math
\begin{aligned}
 S(q)&=\sum_{\substack{n>0\ {\rm squarefree}\\n\equiv a\bmod H\\q\mid n}}
                  \Phi(n/X)L^{(j)}(E^{(\sigma n)},1),\\
 B(q)&=\frac{2X}{H}\operatorname*{Res}_{z=0}
                     \frac{X^z M_q(z)}{z^{1+j}}.
 \end{aligned}
```
For $`X\ge2,\ R\ge1,\ H^{3/2}R\le X^{1/2}`$ and every fixed $`\epsilon>0`$ the estimate is
```math
\boxed{\displaystyle
     \sum_{q\le R}|S(q)-B(q)|
          \ll_{E,\Phi,\epsilon} X^{3/4+\epsilon}H^{1/4}R^{1/2}.}       \tag{1}
```
In particular for $`H=X^{o(1)}`$ this saves a power against $`X/H`$ throughout $`R\le X^{1/2-\delta}`$ for any fixed $`\delta>0`$. The estimate is summed in $`q`$. It need not give a small error relative to $`B(q)`$ individually near the upper endpoint.

The proof averages the product of the squarefree part of the divisibility modulus with the Poisson frequency. This supplies a family large enough to use the second moment after a Mellin contour shift. Absolute values outside the frequency sums are allowed.

## 2. A second moment with auxiliary conductor

Let $`\xi`$ be a primitive Dirichlet character of conductor dividing $`H`$, and $`h`$ the primitive newform of the twist of $`f`$ by $`\xi`$. We use that $`h`$ has weight two, conductor $`M\mid NH^2`$, and normalized coefficients bounded in modulus by the divisor function $`\tau`$, also at bad primes. Indeed the twist conductor divides $`N\operatorname{cond}(\xi)^2`$, and at good primes the normalized parameters have modulus one. At bad primes the parameter bound is at most one. The same bounds hold for the dual form. For squarefree $`t`$ prime to $`H`$ let $`\Delta_t=\pm t`$ be the odd fundamental discriminant with $`\Delta_t\equiv1\bmod4`$. The principal case $`\Delta_1=1`$ is allowed. The primitive quadratic twist of $`h`$ then has conductor $`Mt^2`$, coefficients $`\lambda_h(n)\chi_{\Delta_t}(n)`$, and gamma factor $`\Gamma(s+1/2)`$ in unitary normalization. These assertions use $`(t,2M)=1`$.

For fixed $`0<\rho<1/4`$, $`s=1/2+\rho+i b`$, and $`Z\ge1`$, we have
```math
\sum_{\substack{t\le Z\ {\rm squarefree}\\ (t,H)=1}}
       |L(s,h\otimes\chi_{\Delta_t})|^2
   \ll_{E,\rho,\epsilon} (HZ)^{1+\epsilon}(1+|b|)^C .                \tag{2}
```
Here $`C`$ may depend on $`\rho,\epsilon`$. The constant is uniform in $`\xi`$.

For details work on $`t\asymp Z`$, with the initial range recovered by dyadic summation. For $`n\asymp P\ge1`$ and arbitrary coefficients $`|b_n|\le\tau(n)n^{-1/2}`$, the square root of the second moment of
$`\sum b_n\chi_{\Delta_t}(n)`$ is
```math
\ll_\epsilon (ZP)^\epsilon(\sqrt Z+\sqrt P).       \tag{3}
```
Write $`n=u l^2`$ with $`u`$ squarefree and take the triangle inequality in the norm over $`t`$ for the sum over $`l`$. At each $`l`$ discard the condition $`(t,l)=1`$ only after taking absolute squares. Split $`t\bmod4`$ to fix the sign of $`\Delta_t`$. For even $`u`$ pull out the single factor $`\chi_{\Delta_t}(2)`$ before taking the norm. The remaining odd-squarefree coefficients have squared norm $`O_\epsilon(P^\epsilon/l^2)`$, by the divisor bound. The quadratic large sieve gives, up to small powers, the sum over $`l\ll\sqrt P`$ of $`\sqrt{Z+P/l^2}/l`$, proving (3). Complex phases in the coefficients cost nothing.

Put $`A_t=\sqrt M\,t/(2\pi)`$, $`D=\sqrt M\,Z`$. The two pieces of the approximate functional equation are obtained by integrating
```math
L(s+w,h\otimes\chi_{\Delta_t})e^{w^2}
   \frac{\Gamma(s+1/2+w)}{\Gamma(s+1/2)}A_t^w\,\frac{dw}{2\pi i w}
```
on $`\Re w=2`$ and using the functional equation on the reflected line. The second piece uses $`1-s`$ and the dual form, with a root number of absolute value one and an external multiplier bounded by $`O_\rho(D^{-2\rho}(1+|b|)^C)`$. Expand each piece on its initial line and split the Dirichlet series into dyadic intervals $`n\asymp P`$. For each finite interval move to $`\Re w=\beta`$, where $`\beta>0`$ is fixed and sufficiently small when $`P\le D`$, and $`\beta=2`$ when $`P>D`$. No pole is crossed. Stirling's formula and $`e^{w^2}`$ give an integral of the absolute gamma weight bounded by $`O_{\beta,\rho}((1+|b|)^C)`$. The factor $`A_t^w`$ has modulus $`O_\beta(D^\beta)`$. Apply (3) inside the integral. The bound for the two pieces together in the square-root norm at scale $`P`$ is
```math
\ll (1+|b|)^C (ZP)^\epsilon(\sqrt Z+\sqrt P)
       (D/P)^\beta\big(P^{-\rho}+D^{-2\rho}P^\rho\big).
```
For $`P\le D`$ the last parentheses are bounded. For $`P>D`$ the power $`2`$ gives a summable tail. Taking the small exponents sufficiently small and using $`Z\le D\ll_E HZ`$ proves (2). In particular no implied constant from a fixed-form moment is applied to a varying form.

## 3. Averaging the Dirichlet series at nonzero frequency

For a retained square divisor $`d^2\mid n`$ in the Möbius expansion we can take $`d`$ squarefree and $`(d,H)=1`$. Write
```math
g=(q,d),\qquad u=q/g,\qquad J=[q,d^2]=u d^2 .
```
Thus $`u`$ is squarefree, $`(u,Hd)=1`$, and $`J_0=u`$ in the progression note. For each $`\nu\ne0`$ take $`A(l),\omega(l)`$ as in §3 there with this $`J`$. The multiplier $`\omega`$ is supported on the units modulo $`H`$, of modulus one there. On those units expand
```math
\omega(l)=\sum_{\psi\bmod H}b_{\psi,u,d,\nu}\psi(l),
    \qquad \sum_{\psi\bmod H}|b_{\psi,u,d,\nu}|^2=1 .
```
This is Parseval for probability measure on the unit group. Retain the dependence of these coefficients on the progression and on both summation variables. Define
```math
D_{\psi,J,\nu}(s)=\sum_{l\ge1} A(l)\psi(l)l^{-s},\qquad
 D_{J,\nu}(s)=\sum_{\psi\bmod H} b_{\psi,u,d,\nu}D_{\psi,J,\nu}(s).
```
At $`s=1/2+\rho+i b`$, for $`U,V\ge1`$, take the dyadic intervals $`U\le u<2U`$ and $`V\le|\nu|<2V`$. The bound needed is
```math
\sum_{\substack{u\asymp U\ {\rm squarefree}\\ (u,Hd)=1}}
        \sum_{|\nu|\asymp V}|D_{u d^2,\nu}(s)|
   \ll_{E,\rho,\epsilon}
       HUV (HdUV)^\epsilon(1+|b|)^C.                              \tag{4}
```
The same estimate holds with any further restrictions on the two indices.

To prove this, first fix $`\psi`$. The convolution and Euler factor computation in §3 of the progression note applies with $`\psi`$ inserted throughout. The character at a good prime outside $`2HJ\nu`$ is $`\psi(p)(\sigma H u\nu/p)`$. There the residual factor after multiplying by the inverse Hecke polynomial has no linear term. At exceptional primes the trivial Gauss-sum estimate gives a bounded local sum at $`\Re s\ge1/2+\rho`$, exactly as in (3) of that note. Any additional inverse Euler polynomials used to pass to primitive newforms are bounded at those primes. The product of these bounds is $`O_{\epsilon,\rho}((Hd u|\nu|)^\epsilon)`$.

In particular write
```math
m=u|\nu|=t_H t v^2,\qquad
    t_H t\ {\rm squarefree},\qquad t_H\mid\operatorname{rad}(H),
             \quad(t,H)=1 .
```
Separate the sign of $`\nu`$, the choice of $`t_H`$ and the class of $`t\bmod4`$. The primitive character giving the Euler factors away from the exceptional primes is a product of $`\chi_{\Delta_t}`$ with the primitive character $`\xi`$ underlying
```math
\psi(\cdot)
             \left(\frac{\sigma\,\operatorname{sgn}(\nu)\,
                      (t/\Delta_t)\,H t_H}{\,\cdot\,}\right)
```
on the units of $`H`$. This $`\xi`$ is fixed on each separated piece. Its conductor divides $`H`$ by reciprocity, since the odd conductor primes occur to exponent at most one and the factor at 2 divides 8. In passing from the character to its primitive version the square part $`v^2`$ affects only primes dividing $`v`$, already covered by the exceptional-prime bound. There is no restriction that $`v`$ be prime to $`t_H t`$. We therefore have
```math
|D_{\psi,J,\nu}(s)|
            \ll (Hd u|\nu|)^\epsilon
                   |L(s,h\otimes\chi_{\Delta_t})|
```
with $`h`$ from §2. This bound comes from a holomorphic factorization on $`\Re s>1/2`$ and uses no division by a possibly vanishing global value.

Each $`m\le 4UV`$ has at most $`\tau(m)`$ representations per sign. Apply (2) with $`Z=4UV/(t_H v^2)`$ when $`Z\ge1`$. Summing the square bound over $`v,t_H`$ costs only small powers beyond $`HUV`$, since $`\sum v^{-2}<\infty`$ and $`\sum_{t_H\mid\operatorname{rad}(H)}1/t_H\ll_\epsilon H^\epsilon`$. We get uniformly for each $`\psi`$
```math
\sum_{u,\nu}|D_{\psi,u d^2,\nu}(s)|^2
                 \ll HUV(HdUV)^\epsilon(1+|b|)^C .
```
Finally apply Cauchy–Schwarz jointly in $`u,\nu,\psi`$. The sum of squares of the $`b_{\psi,u,d,\nu}`$ is $`O(UV)`$, and there are at most $`H`$ characters in the second-moment bound. This proves (4).

## 4. From the joint bound to Poisson summation

Let $`T_{\ne0}(J)`$ include the full prefactor $`2X/(HJ)`$ and the $`m_1\mid H^\infty`$ sum of §4 of the progression note. For a fixed $`m_1,\nu`$, split the inner $`l`$-sum smoothly at dyadic scales $`P`$, using a fixed smooth partition of unity on the positive axis. The Mellin transform at $`s=1/2+\rho+i b`$ of the localized weight
```math
l^{-1} W\left(\frac{m_1 l}{X},\frac{\nu X}{HJl}\right)
```
is bounded for any fixed $`B`$ by
```math
\ll_{B,\rho} P^{-1/2}(X/m_1)^\rho
       (1+m_1P/X)^{-B}
       (1+|\nu|X/(HJP))^{-B}(1+|b|)^{-B}.
```
Indeed the derivative estimate for $`W`$ in §4 there holds to every fixed order by the same repeated integrations by parts. Invert first to the right of absolute convergence against $`D_{J,\nu}(s)`$, and shift to the indicated line. The factorization in §3, the functional equation and strip bounds of the primitive twist justify each shift. There are no poles. Summing over $`P`$ by the dyadic bound of §4 of the progression note, and restoring the outer weights, gives
```math
\begin{split}
 |T_{\ne0}(u d^2)|\ll
 \frac{X^{1/2+\rho}}{\sqrt H\,d}
 \sum_{m_1\mid H^\infty}\frac{|\lambda(m_1)|}{m_1^{1/2+\rho}}
 \sum_{\nu\ne0}
 \frac{(1+|\nu|m_1/(Hu d^2))^{-A}}{\sqrt{u|\nu|}}
 \int_{\mathbb R}|D_{u d^2,\nu}(1/2+\rho+i b)|
                      (1+|b|)^{-B}\,db .
 \end{split}                                                     \tag{5}
```
Here $`A`$ may be any large fixed constant, and one starts with sufficiently many derivatives for both $`A`$ and $`B`$.

Sum (5) over $`u\asymp U`$, apply (4) with $`|\nu|\asymp V`$, and take $`B>C+2`$ for the integral. The remaining dyadic $`V`$-sum satisfies
```math
\sum_{V\ {\rm dyadic}\ge1}
          V^{1/2+\epsilon}(1+V m_1/(H U d^2))^{-A}
          \ll (H U d^2/m_1)^{1/2+\epsilon}.
```
This also holds when $`H U d^2/m_1<1`$ by summing the decreasing tail. The square root of $`H d^2`$ cancels the denominator in (5). The remaining $`m_1`$-series is bounded by $`\sum_{m_1\ge1}\tau(m_1)m_1^{-1-\rho-\epsilon}`$. We obtain
```math
\sum_{u\asymp U}|T_{\ne0}(u d^2)|
            \ll X^{1/2+\rho}H U (H d U)^{O(\epsilon)}
```
over the same $`u`$ as in (4). At each $`d\le Y\le\sqrt X`$, sum over $`g\mid d`$ and dyadic $`U\le R/g`$. Since $`\sum_{g\mid d}1/g\ll_\epsilon d^\epsilon`$, taking $`\rho`$ and all intermediate small exponents sufficiently small gives
```math
\sum_{q\le R}\ \sum_{\substack{d\le Y\ {\rm squarefree}\\ (d,H)=1}}
              |T_{\ne0}([q,d^2])|
       \ll_{E,\Phi,\epsilon} X^{1/2+\epsilon} H RY .                \tag{6}
```

## 5. Summed tails and the balance

Use the same cutoff $`Y`$ for every $`q\le R`$. In the omitted square-divisor terms write $`n=t v^2`$ with $`t`$ squarefree and $`v>Y`$. After taking absolute values, summing first over $`q\mid n`$ costs at most $`\tau(n)`$, in addition to the at most $`\tau(v)`$ choices of square divisor. Keep $`t\equiv a v^{-2}\bmod H`$ in the counting factor of Cauchy–Schwarz, since $`(v,H)=1`$. There are at most $`2X/(H v^2)+1`$ choices. In the second-moment factor drop this progression but keep the fundamental discriminant and coprimality to $`2N`$. The fixed-form second moment at lines 103–144 of the source applies, independently of $`H`$. The omitted Euler factors and the positive Mellin line cost $`O_\epsilon(X^\epsilon)`$ as in §2 of the progression note. Consequently the aggregate square-divisor tail costs
```math
\ll X^\epsilon\sum_{Y<v\le\sqrt{2X}}
       \left(\frac{X}{H v^2}+1\right)^{1/2}
       \left(\frac{X}{v^2}\right)^{1/2}
  \ll_\epsilon X^\epsilon\left(\frac{X}{\sqrt H\,Y}+\sqrt X\right),
```
where intermediate exponents have been decreased to absorb the logarithm.

For frequency zero keep the denominator $`1/J=(q,d)/(q d^2)`$ throughout. For $`Y\ge1`$,
```math
\sum_{d>Y}\frac{(q,d)}{d^2}
       \le\sum_{g\mid q}g\sum_{\substack{d>Y\\g\mid d}}\frac1{d^2}
       \ll \tau(q)/Y .
```
The same estimate with $`d\ge1`$ on the left gives $`O(\tau(q))`$. Any factor $`d^\eta`$ in the numerator for $`0<\eta<1`$ costs at most $`O_\eta(Y^\eta)`$ in the tail bound by dyadic summation. Thus the shifted integrals and the cost of extending the residues in §2 of the progression note are together
```math
\ll_\epsilon X^\epsilon\left(\frac{X^{3/4}}H+
                                     \frac{X}{H Y}\right)
```
after summing over $`q\le R`$, using $`\sum_{q\le R}\tau(q)/q\ll\log^2(2R)`$. In particular no factor $`R`$ is needed here.

Balance (6) with the first tail by taking
```math
Y=X^{1/4}H^{-3/4}R^{-1/2}.
```
The restriction in §1 ensures $`1\le Y\le\sqrt X`$. Both contributions are $`O_\epsilon(X^{3/4+\epsilon}H^{1/4}R^{1/2})`$, and the remaining terms fit this estimate. This proves (1).

## 6. Normalized divisibility probabilities

Suppose now that $`\Phi`$ is nonnegative with positive integral and that the central values or derivatives in $`S(q)`$ are nonnegative. In the application to the progression $`a=\sigma=1`$ of the twists note this last assertion follows from its low-rank and vanishing inputs. Define
```math
\begin{aligned}
 \theta_p&=\frac{p^{-1}-p^{-2}}{D_p(0)},\qquad
 \Theta(q)=\prod_{p\mid q}\theta_p,\\
 \Theta_0(q)&=\Theta(q),\\
 \Theta_1(q)&=\Theta(q)\left(1-
      \frac{\sum_{p\mid q}D'_p(0)/D_p(0)}
                 {\log X+M'_1(0)/M_1(0)}\right).
 \end{aligned}
```
For $`H^{5/2}R\le X^{1/2-\delta}`$ with fixed $`\delta>0`$, we have $`S(1)>0`$ for sufficiently large $`X`$ and
```math
\boxed{\displaystyle
    \sum_{q\le R}\left|\frac{S(q)}{S(1)}-\Theta_j(q)\right|
         \ll_{E,\Phi,\epsilon,\delta}
             X^{-1/4+\epsilon}H^{5/4}R^{1/2}.}                     \tag{7}
```
For $`j=0`$ the comparison probabilities are multiplicative. For $`j=1`$ the secondary term in the derivative is retained in (7).

Indeed $`M_q/M_1=\prod_{p\mid q}(p^{-1}-p^{-2})/D_p(z)`$ near zero. Differentiation gives $`B(q)/B(1)=\Theta_j(q)`$. The fixed symmetric-square value at one is positive by the Rankin–Selberg residue formula as in source lines 263–270. The remaining correction product is absolutely convergent with positive factors at zero. Varying the primes in $`H`$ changes the product by factors bounded above and below by positive constants per prime, so $`M_1(0)^{\pm1}\ll_\epsilon H^\epsilon`$. For the derivative, compare with the same product at $`H=\operatorname{lcm}(8,N)`$ using the prescribed local classes there. There are finitely many such choices. Each added prime changes the logarithmic derivative by $`O(\log p/\sqrt p)`$ from the local $`L`$-factor and $`O(\log p/p)`$ from $`D_p`$. Hence
```math
M'_1(0)/M_1(0)\ll_{E,\Phi}1+\sqrt{\log(2H)},\qquad
        \sum_{p\mid q}|D'_p(0)/D_p(0)|\ll 1+\log\log(3q).
```
For the first bound split the prime sum at $`\log(2H)`$, use the elementary Chebyshev bound and partial summation below the split, then $`\sum_{p\mid H}\log p\le\log H`$ above it. The second bound follows in the same way at $`\log(3q)`$. Therefore $`B(1)\gg_\epsilon XH^{-1-\epsilon}(\log X)^j`$, and $`\sum_{q\le R}|\Theta_j(q)|\ll_\epsilon R^\epsilon`$ since $`\theta_p=p^{-1}+O(p^{-2})`$. Applying (1) with sufficiently small exponent proves $`S(1)\sim B(1)`$ in the indicated range. Finally
```math
\left|\frac{S(q)}{S(1)}-\Theta_j(q)\right|
 \le \frac{|S(q)-B(q)|+|\Theta_j(q)|\,|S(1)-B(1)|}{S(1)} .
```
Sum this inequality and use (1), absorbing all small powers. This proves (7).

The estimate compares weighted divisibility probabilities to their analytic main terms. It does not evaluate the full twist mass in terms of the arithmetic invariants of the original curve.

## Checks

For $`H=8,24,40,72,120,232`$, I checked the formula for $`[q,d^2]`$ and its squarefree part in 2,275 cases with $`q\le80,d\le40`$. I also checked the residual Jacobi character's periodicity modulo $`H`$ in 1,040,320 cases and the character factorization away from the square part in 991,464 cases. These tests used $`1\le|\nu|\le40`$, both signs of $`\sigma`$, and odd denominators up to 99 prime to $`H`$. They test the indexing and local character identities. The estimates are mathematical arguments subject to the stated inputs and have not been formally verified.
