# Two height residues and the incidence residue

Supplement to [`incidence-fibers.md`](incidence-fibers.md) and [`incidence-tube.md`](incidence-tube.md). The coefficients below use the simultaneous pencil normalization (17) of [`incidence-recursion.md`](incidence-recursion.md). Put
```math
c=b+s-1,\qquad u=a+c-1,\qquad
    Z(t)=\zeta^S(t),\qquad
    \kappa_S=\prod_{p\in S}(1-p^{-1}),\qquad
    e_S=\frac{\pi}{2}\prod_{p\in S}(1-p^{-2}).
```
Treat $`a,b,c`$ as independent, so $`s=1+c-b`$. The two residues are taken with the other coordinates held fixed. We first work on bounded strips in $`b,c`$ with $`\Re a`$ sufficiently large depending on the strip. We then continue their leading coefficients separately.

## 1. Statement for fixed first direction

Take a fixed smooth real and locally constant exceptional angular test $`f`$. Use separately primitive representatives modulo sign as in the tube note. At a fixed first direction $`v`$ set $`Q_v(w)=F(v,w)`$, with the **unscaled primitive integral** $`v`$ even at infinity. Write $`dP_l`$ for projective probability in the second variable at each place $`l`$. Use unit representatives $`w_l`$ in that variable. Set
```math
\begin{aligned}
  G_v(t)&=\int f(v,w)
       \prod_{l\in S\cup\{\infty\}} |Q_v(w_l)|_l^{t-1}
                                \prod_l dP_l(w_l),\\
  g_v&=G_v(1)=P_2f(v),\\
  K_v(A,t)&=\frac{\pi}{2\zeta(2)}
       \prod_{p\notin S}\int H_p(A,1,t;v,w)\,dP_p(w).
 \end{aligned}                                                       \tag{1}
```
Here $`A`$ denotes a global first height exponent, and $`H_p(A,1,t)`$ denotes the local kernel with arguments $`p^{1-2A},p^{-1},p^{1-t}`$. The product is initially taken at large real parts. The integral defining $`G_v`$ uses only the displayed finite list of places. A test on the product decomposes into finitely many products for the purpose of these integrations, by the fixed finite levels.

For a double fiber choose $`T\in{\rm GL}_2(\mathbb Z)`$ with $`Q_v(Tw)`$ a constant times $`w_1^2`$. Put
```math
r_v(t)=\|Te_2\|^{-2t} f(v,Te_2),\qquad
 D_v(a,t)=\frac{\kappa_S}{2}r_v(t)\,
                V_v(a,t,2-t)\,Z(2t)Z(1-t),                       \tag{2}
```
using the product $`V_v`$ in (10) of [`incidence-double.md`](incidence-double.md). Set $`D_v=0`$ on all nonsingular fibers.

**The two residue formulas.** As meromorphic functions in $`t`$,
```math
\boxed{\begin{aligned}
  B_f(a,t)&=\left.\operatorname{Res}_{b=1}\mathcal H[f]\right|_{c=t}
      =\sum_v\|v\|^{-2a}g_v K_v(a,t),\\
  C_f(a,t)&=\left.\operatorname{Res}_{c=1}\mathcal H[f]\right|_{b=t}
      =\sum_v\|v\|^{-2a}
             \big(G_v(t)K_v(a+1-t,t)+D_v(a,t)\big).
\end{aligned}}                                                       \tag{3}
```
In particular the second expression includes an extra root term only when the fiber is a square. The singular integrals in it are interpreted by continuation as explained below.

## 2. Derivation using the divisor equation

For the first identity of (3), start with $`\Re t>2`$, $`b`$ real decreasing to one, and real parts of the first heights large. As usual, an angular average of primitive columns satisfies
```math
\lim_{\eta\downarrow1}(\eta-1)
      \sum_{[w]}\|w\|^{-2\eta} g(w)
         =\frac{\pi}{2\zeta(2)}\int g\,dP.                         \tag{4}
```
Here $`g`$ is any continuous function on the product of the compact real and finite projective lines, and $`dP`$ is product probability. Indeed in a disk of radius $`Y`$ the counting main term divided by $`Y^2`$ for finite-level tests is $`\pi/(2\zeta(2))`$ times the integral. This follows by Möbius inversion for primitivity and real Riemann sums, since the tail of the Möbius sum is bounded by a constant times $`\sum_{d>N}d^{-2}`$. At finitely many prescribed levels the permitted primitive residues are uniform by the Chinese remainder theorem. Uniform approximation and partial summation prove (4), also for functions converging uniformly as $`\eta\downarrow1`$.

The kernels entering (4) converge uniformly in all directions as $`b\downarrow1,\ c=t`$. Indeed the $`C`$-degree zero term in local notation is $`(1-p^{-2a})^{-1}(1-p^{-2b})^{-1}`$, and the positive degrees have summable uniform errors by (B) of the tube note since $`\Re(c-b)>1`$ with a positive margin. The total mass bound in (4) and summability of the first heights give the first formula. This is the angular form of (17) of the tube note.

For the second formula take $`\Re b>2`$, let $`c\downarrow1`$ be real, and start on the off-incidence part. Under the divisor equation the parameters become
```math
(a+c-b,\ c,\ 1+b-c).
```
The test changes by $`\delta^{b-c}`$ with $`\delta`$ as in (12) of the tube note. The real unit normalization of the first vector changes this power by $`\|v\|^{-2(b-c)}`$ relative to the choice in (1). Combining with $`\|v\|^{-2(a+c-b)}`$ restores $`\|v\|^{-2a}`$. The altered function vanishes on incidence and is continuous there, since $`\Re(b-c)>1`$. Thus the missing root directions can be inserted with value zero. Formula (4) at the transformed parameters gives exactly $`G_v(b)K_v(a+1-b,b)`$. For the interchange with the first sum, $`G_v`$ and the corresponding varying tests grow at most polynomially in $`\|v\|`$ on compact subsets, since the coefficients of $`Q_v`$ do. The good-prime product is bounded uniformly just as in the first case.

On the original side, the incidence sum over points with both fibers unramified is regular as $`c\to1`$ for $`\Re b>2,\ \Re a`$ sufficiently large. Indeed in (27) of the tube note its positive auxiliary parameter is $`\Re(b-c)`$. The second inequality reads $`\Re(b+c)-1>1`$, and the other two hold for large first exponent. The zeta factor is $`Z(c-b)`$, regular there. The finitely many points with a repeated first fiber and distinct second fiber have the same regularity by the last part of §8 there, since their additional possible pole is $`a+s=2`$. For a repeated **second** fiber the original root contribution is
```math
r_v(b)V_v(a,b,1+c-b)\,Z(2b)Z(2c-1)Z(c-b).
```
Its residue is exactly (2), because the residue of $`Z(2c-1)`$ in $`c`$ is $`\kappa_S/2`$. This proves the second formula first in the stated half-plane. The continuation of the original full sum used here is (8) of the fibers note. For example with $`\Re b>2`$ fixed, the convergence box (6) of the tube note joins the range $`1<\Re c<\Re b-1`$ to the initial range $`\Re c>\Re b+1`$ at sufficiently large $`\Re a`$. All identities then continue by meromorphic uniqueness.

## 3. Singular tests and convergence of the right sides

We give direct continuations at each fiber to justify summation of (3). First let the discriminant be nonzero. Write $`K`$ for the associated quadratic étale algebra, including $`\mathbb Q\times\mathbb Q`$ in the split case. Use $`L_K^S(t)`$ for its finite zeta function with the factors above $`S`$ omitted. With the trivial character use $`U_{p,i}`$ of (4) of the fibers note, and let $`P_{p,v}(x)`$ be the polynomial in (1) there for the primitive order of this fiber. Then
```math
\begin{split}
 K_v(A,t)&=e_S L_K^S(t)\,\mathcal U_v(A,t),\\
 \mathcal U_v(A,t)&=\prod_{p\notin S}
    \frac{\sum_{i\ge0}p^{(1-2A)i}U_{p,i}(v,1;1,t)}
         {P_{p,v}(p^{-1})}.
\end{split}                                                         \tag{5}
```
To see this, projective probability is proportional to $`|Q_v(w)|_p d^\times w`$ on the torus, by the determinant calculation of §2 of the fibers note. The two excluded directions in the split case have measure zero. The total mass before division is
```math
(1-p^{-2})P_{p,v}(p^{-1})L_{K_p}(1)
```
by (1) there. The numerator after integrating $`H`$ is the local series of (4) there, with factors $`L_{K_p}(1)L_{K_p}(t)`$. Canceling the first factor and multiplying gives (5), since $`\pi Z(2)/(2\zeta(2))=e_S`$. The denominator is positive, equal to one at maximal order, and its reciprocal is $`O(p^{O(h_p)})`$ at order exponent $`h_p>0`$, by the explicit positive formula for $`Z_b`$ at $`b=1`$ there. The bounds in (5) of that note and $`\prod p^{h_p}\ll (1+\|v\|)^2`$ give normal convergence and a polynomial height bound for $`\mathcal U_v`$ on bounded $`t`$-strips for sufficiently large $`\Re A`$.

The integral $`G_v(t)`$ is the normalized product of local transforms of $`|Q_v|^t f`$ on the tori, divided by the local integrals of $`|Q_v|`$ with trivial test. For the real and exceptional **field** factors there are no roots and the integrals are entire. At a split place a simple root has smooth local coordinate $`Q_v`$ in a unit chart. At a finite place the only possible denominator is $`1-p^{-t}`$. It cancels against the omitted inverse Euler polynomial in $`L_K^S(t)`$. At infinity Taylor subtraction at the two simple roots gives at most simple poles $`t=-2j`$ for $`j\ge0`$. In a real quadratic field the trivial zeros of the finite Dedekind zeta function cancel these, including the simple zero at zero. For the split algebra $`L_K(t)=\zeta(t)^2`$ cancels all of them except the possible pole at zero. The only remaining poles of $`G_v(t)K_v(A,t)`$ are therefore at one, of order at most two for the split algebra and at most one for a field, and at zero of order at most one in the split case.

These assertions are locally uniform after clearing the stated poles, with at most fixed polynomial growth in $`1+\|v\|`$ on bounded real strips. For details, the real linear identification with the standard norm has matrix and inverse of polynomial size by the integral discriminant bound. The real Taylor coefficients and remainder integrals then have polynomial bounds as in §4 of the fibers note, and the real mass used for division is bounded below by an inverse polynomial by integrating on a compact chart of the standard torus. At the exceptional primes the same finite-shell calculation there gives a cost $`p^{O(1+v_p(\operatorname{disc}Q_v))}`$, allowing fixed angular levels. The mass for division has the same inverse bound by (1) of the fibers note, also with content. Use the standard polynomial vertical-strip bound for the degree-two zeta function in its conductor, with compact imaginary parameters, and remove any coincident apparent poles by Cauchy's formula. These estimates are enough for the first-direction summation with large $`\Re a`$.

**Double fibers.** In the notation of the double-fiber note,
```math
K_v(A,t)=e_S Z(2t-1)Z(t)\, U_v(A,1,t).                   \tag{6}
```
Indeed divide the zero mode (10) there by $`1+\lambda`$ for projective probability, and use $`B=\lambda,\ W=p^{1-2t},\ z=p^{-t}`$. The products $`U_v,V_v`$ are holomorphic for large first exponent on each bounded strip. The substitution $`w=T(1,x)`$ at the exceptional places and infinity gives
```math
e_S\,G_v(t)=\frac{\kappa_S}{2}
              \widehat f_{\infty,t}(0)\prod_{p\in S}
                                     \widehat f_{p,t}(0)           \tag{7}
```
in the notation of that note. Indeed the scalar multiplying the square in $`Q_v(Tw)`$ has absolute values with product one over these places, as it is a unit at all good primes. The angular densities on this chart have real constant $`1/\pi`$ and finite constants $`1/(1+p^{-1})`$. These give precisely $`\kappa_S/2`$ after multiplication by $`e_S`$.

In (6) at $`A=a+1-t`$ one has $`U_v(a+1-t,1,t)=U_v(a,t,2-t)`$. This follows from the divisor reflection on the affine chart. At a good prime, $`Q_v(T(1,x))`$ is a unit, so its primitive valuation is twice $`\log_p\|(1,x)\|_p`$. The divisor multiplier exactly changes the norm exponent, hence the two affine functions coincide off the root. The zero-mode denominators are symmetric under this exchange of the two heights $`b,c`$. Equivalently use the explicit expression after (10) of the double-fiber note, reversing the geometric polynomial $`S_m(C)`$.

For clarity, (6)–(7) and (2) produce the following continuation of the term inside the second sum of (3),
```math
\frac{\kappa_S}{2}\left(
      \widehat f_{\infty,t}(0)\prod_{p\in S}\widehat f_{p,t}(0)
             Z(2t-1) Z(t) U_v(a,t,2-t)
      +r_v(t)Z(2t)Z(1-t)V_v(a,t,2-t)\right).                     \tag{8}
```
The apparent pole of the first summand at $`t=1/2`$ cancels against the second. In detail the finite tail factors are removed by $`Z(2t-1)`$, leaving $`\zeta(0)=-1/2`$ and $`\kappa_S`$ times the exceptional values at the root there. The real residue is the corresponding real root value with weight $`\|Te_2\|^{-1}`$. The second term has the opposite residue by $`\operatorname{Res}_{t=1/2}Z(2t)=\kappa_S/2`$ and $`U_v=V_v`$ at $`t=1/2`$. Other real tail poles $`1/2-j`$, $`j>0`$, cancel by the trivial zeros of $`\zeta(2t-1)`$. Hence (8) has at most a double pole at one and a simple pole at zero. This completes the justification of (3) on the stated strips, for every fiber type.

## 4. A common leading coefficient

Define the meromorphic factors
```math
\mathcal L(a)=\prod_{n\ge1} Z(2na)Z(2na+1)Z(4na)Z(4na+2),
       \qquad C_0(a)=\frac{e_S\kappa_S^2}{2}\mathcal L(a).          \tag{9}
```
For the two residues in (3) we have the identity
```math
\boxed{\displaystyle
   [(t-1)^{-2}]B_f(a,t)=[(t-1)^{-2}]C_f(a,t)
                    =C_0(a)\Theta_{P_2 f}(a,0).}                 \tag{10}
```
Here the theta function of (15) of the tube note uses $`P_2 f`$ in the first direction only. In the original three-variable germ this is the value at $`b=c=1`$ of
$`(b-1)(c-1)(b+c-2)\mathcal H[f]`$.

To prove (10), only split and double fibers can contribute by (5)–(8). For either kind of fiber take the local second mean at $`b=1,\ s=1`$ in (17) of the recurrence note. At this point its variables are
```math
x=\sqrt{\lambda},\qquad z=\lambda,\qquad z'=1,\qquad
        q=p^{-2a}.
```
At a split fiber with root separation $`h`$, the root counts $`R_j`$ of (1) of [`pencil-reflection.md`](pencil-reflection.md) are $`p^{\lfloor j/2\rfloor}`$ for $`0\le j\le2h`$, and $`2p^h`$ afterwards. For a double root use $`h=\infty`$. Thus
```math
\Phi_{\sqrt{\lambda}}=(1-\lambda)\sum_{j\ge0}R_j\lambda^j
                           =1+\lambda
                           =\frac{1-\lambda x^2}{1-x^2}.
```
By (2) of [`joint-reflections.md`](joint-reflections.md) with $`h^*(\sqrt p)=1`$, the normalized $`G^*_{\sqrt\lambda}`$ is exactly $`1+\lambda`$, independently of the order and the direction. As a result
```math
(1-\lambda^2)\int H_p(a,1,1;v,w)\,dP_p(w)
       =\frac{(1-\lambda)^{-2}}{L(\sqrt\lambda,p^{-2a})},          \tag{11}
```
where $`L(x,q)`$ is the local product in (12) of the recurrence note.

This calculation uses the **continued mean**. One justification is to take $`t`$ first with $`\Re t>2`$, where the power series identity is absolutely convergent at large $`\Re a`$, and continue at the fixed prime to $`t=1`$. The left side is given by (5) or (6) locally with their geometric Euler factors. On the right the small-$`q`$ series for $`h^*`$ and its reversed argument converge uniformly along any fixed compact interval $`1\le t\le3`$ at sufficiently large $`\Re a`$, by §1 of [`global-reflections.md`](global-reflections.md) and the product formula for $`h^*`$ there. More explicitly on this interval $`|x|,|1/x|\le p^{5/2}`$ while $`|q|\le p^{-2\Re a}`$, so the Newton-series terms are bounded by $`O(p^{5/2})(10|q|)^n`$ for $`n\ge1`$ and the denominator products are bounded away from zero. The root series is normally convergent near that interval since $`R_j\le2p^{j/2}`$. This proves (11), including at double roots.

For a split algebra the local finite zeta factor at one is $`(1-\lambda)^{-2}`$, and for a double fiber the two geometric denominators of (6) have the same product there. Hence (11) shows that after removal of those factors both remaining global products at $`t=1`$ are exactly $`\prod_{p\notin S}L(\sqrt\lambda,p^{-2a})^{-1}=\mathcal L(a)`$. For a split fiber the leading Laurent coefficient of $`K_v(a,t)`$ is $`e_S\kappa_S^2\mathcal L(a)`$ by (5). For a double fiber (6) gives half of this by the slope in $`2t-1`$. The extra term (2) is regular at $`t=1`$. Both tests in (3) give the same $`g_v`$ at one. Counting two rational points over a split direction and one over a double direction proves (10).

## 5. The simple coefficients and a derivative of the incidence residue

Write $`B_{-1}(a),C_{-1}(a)`$ for the coefficients of $`(t-1)^{-1}`$ in (3). Differentiating the leading factors in §4 gives
```math
\begin{split}
 C_{-1}(a)-B_{-1}(a)
     =\sum_{P\in X(\mathbb Q)}\|x(P)\|^{-2a}
          \left(C_0(a)G'_{x(P)}(1)-C_0'(a)g_{x(P)}\right).
\end{split}                                                        \tag{12}
```
Indeed a simple-pole fiber has the same residue in both terms of (3). At a double-pole fiber the finite part of the leading multiplier changes by $`G'_v(1)`$, and the first argument $`a+1-t`$ produces the negative first derivative. Formula (2) contributes nothing at these orders. Under the sum $`G'_v(1)`$ is the integral of $`f`$ times $`\sum_l\log |Q_v(w_l)|_l`$. This is integrable even at double roots by the same local computations as for (7).

For $`f`$ independent of the second direction write
```math
L_S=\log 2+\sum_{p\in S}\frac{p\log p}{p^2-1}.
```
If the fiber has two rational directions $`Y,Y'`$ counted with multiplicity, then
```math
G'_v(1)=f(v)
                  \big(\log\|Y\|+\log\|Y'\|-2L_S\big).              \tag{13}
```
Indeed factor $`Q_v`$ as a scalar times the two brackets with these primitive representatives. The scalar is a unit outside $`S`$ by primitivity and Gauss's lemma, so its logarithmic contribution vanishes by the product formula. The real unit-direction mean of $`\log|\sin\theta|`$ is $`-\log2`$. For a primitive root vector the probability of a bracket divisible by $`p^j`$ is $`1/((p+1)p^{j-1})`$ at $`j\ge1`$, and the sum of these probabilities is $`p/(p^2-1)`$. This proves (13), also when $`Y=Y'`$.

Sum (13) over the rational points. In each two-point fiber the two logarithms are each counted twice, and the same statement with multiplicity gives $`2\log\|Y\|`$ at a single double root. Consequently
```math
\boxed{\displaystyle
 C_{-1}(a)-B_{-1}(a)
   =-C_0(a)\,\partial_2\Theta_f(a,0)
       -\big(2L_S C_0(a)+C_0'(a)\big)\Theta_f(a,0).}               \tag{14}
```
Both (10) and (14) continue separately to $`\Re a>0`$, since the tails of (9) converge normally there and the point-lattice series and its first derivative converge normally on $`\Re(a+b)>0`$. In terms of the incidence residue of the tube note one can use
```math
\Theta_f(a,b)=\frac{R_f(a,b)}
                                      {\kappa_S\mathcal Z(a,b)}.   \tag{15}
```
Take the quotient by meromorphic cancellation before setting $`b=0`$ or taking the second-coordinate derivative. This is important because $`Z(2b)`$ and $`Z(1+2b)`$ in (14) of that note carry a zero and a pole at the evaluation point when $`S\ne\varnothing`$.

For another interpretation let $`x=b-1,\ y=c-1`$. The full germ after multiplication by $`xy(x+y)`$ is holomorphic near $`x=y=0`$ by (8) of the fibers note. Its first three Taylor terms are the right side of (10), $`C_{-1}(a)x`$ and $`B_{-1}(a)y`$. Therefore on the third plane the residue in the coordinate $`x+y`$ at fixed $`x`$ is
```math
-\frac{C_0(a)\Theta_{P_2 f}(a,0)}{x^2}
          -\frac{C_{-1}(a)-B_{-1}(a)}x+O(1).
```
These identities compare different Laurent coefficients of the angular series. They do not continue the whole three-variable germ to $`u=0`$, or determine the order of the Tate–Shafarevich group.
