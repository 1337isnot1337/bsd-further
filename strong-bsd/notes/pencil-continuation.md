# Continuing the reflection for a quadratic pencil

Research note supplementing [`pencil-reflection.md`](pencil-reflection.md). The continuation of the two-variable function proved here reaches $`\Re(w+s-1)>3/4`$ in a strip enlarged in §5. Its three separate polar coefficients continue farther. We evaluate a second one at the boundary, including its dependence on the Mordell–Weil lattice. Section 7 gives a limit of the absolute method. Section 8 proves that the continued residue on the reflected divisor admits no meromorphic germ at the corner in any positive algebraic rank, including rank two. Section 9 recovers every positive dual lattice length directly from the termwise endpoint after removing the angular cutoffs.

## 1. Statement and variables

Use the hypotheses and notation of §§1–2 of the reflection note, in particular $`2\in S`$, an integral binary quartic $`F`$ with distinct roots, $`U=\mathbb Z[1/p:p\in S]`$ and the local weights $`b_n(v)`$ there. For a fixed allowed test and its determinant Fourier transform put
```math
u=w+s-1,\qquad s'=s+2w-1,\qquad
   M_\Psi(v,\lambda)=\prod_{p\in S}\Psi_p(v)
        \int_0^\infty\Psi_\infty(\sqrt t\,v)t^\lambda\,\frac{dt}t
        \quad(v\ne0,\ \Re\lambda>0).
```
Use superscript $`S`$ on an Euler product to omit the primes of $`S`$. Define initially on the right half-plane
```math
B_v(z)=\sum_{(n,S)=1} b_n(v)n^{-z},\qquad
 C(u)=B_0(1+u),\qquad r(v)=\operatorname{Res}_{z=1} B_v(z)\quad(v\ne0).
```
Put $`P_\Psi(u)=\sum_{0\ne v\in U^2} r(v)M_\Psi(v,u)`$. This sum converges absolutely for $`\Re u>1/2`$. For a vertical line of real part $`\eta`$, define
```math
J_\Psi(u,s;\eta)=\frac1{2\pi i}\int_{(\eta)}
       \frac{\sum_{0\ne v\in U^2} B_v(z)M_\Psi(v,1+u-z)}{s-z}\,dz.
```

**Theorem.** In the open region
```math
\Re u>3/4,\qquad \Re s>1/2,\qquad \Re s'>1/2,                   \tag{1}
```
the series of the reflection note has the meromorphic continuation
```math
\boxed{\begin{aligned}
  2\mathcal Z_\Psi(w,s)={}&C(u)
       \left(\frac{\widehat\Psi(0)}{w-1}-\frac{\Psi(0)}w\right)
       +\frac{P_\Psi(u)}{s-1}+\frac{P_{\widehat\Psi}(u)}{s'-1}\\
    &+J_\Psi(u,s;\eta)+J_{\widehat\Psi}(u,s';\eta).
\end{aligned}}                                                     \tag{2}
```
Take $`1/2<\eta<\min(3/4,\Re s,\Re s',\Re u-1/4)`$. Both integrals with their sums are locally normally convergent, including across the indicated polar divisors with $`\eta`$ fixed locally. The reflection interchanges the two $`J`$'s and the two ray terms. In particular the continuation includes the strip $`-1/4<\Re w<5/4,\ \Re u>3/4`$. Analytic families of test functions as in §3 of the reflection note are allowed, using the transform of the given input on the right.

We give the proof with the classical quadratic large sieve. No elliptic Riemann hypothesis or BSD input is used.

## 2. The Dirichlet series on a single ray

Write $`v=g v_0`$, with $`v_0`$ a primitive integral vector, $`g>0`$ an $`S`$-integer, and write $`g=h\prod_{p\in S}p^{j_p}`$ with $`h`$ a positive integer coprime to $`S`$. Suppose first that $`F(v_0)\ne0`$. Let $`D`$ be the fundamental discriminant of the squareclass of $`F(v_0)`$, allowing $`D=1`$ for a square. At $`p\notin S`$, $`p\nmid h`$, put $`k=\lfloor v_p(F(v_0))/2\rfloor`$, $`x=p^{-z}`$, $`\chi=\chi_D(p)`$. Formula (9) of the reflection note gives the local factor
```math
\frac{1-x^2}{1-\chi x}
  \left((1-\chi x)\sum_{j=0}^{k-1}(p x^2)^j+(p x^2)^k\right).
```
At $`p\mid h`$ use $`C_p(x)=1-a_px+(a_p-1)x^2`$ instead of the whole factor. Thus
```math
B_v(z)=\frac{L^S(z,\chi_D)}{\zeta^S(2z)}\,Q_v(z),
```
where $`Q_v`$ is the product of the bracketed factors for $`k>0,\ p\nmid h`$, and $`C_p(x)(1-\chi x)/(1-x^2)`$ at $`p\mid h`$. For a branch direction $`F(v_0)=0`$, the roots modulo $`p^j`$ number $`p^{\lfloor j/2\rfloor}`$. Here
```math
B_v(z)=\frac{\zeta^S(2z-1)}{\zeta^S(2z)}
          \prod_{p\mid h}\frac{C_p(x)(1-px^2)}{1-x^2}.
```
These formulas are meromorphic on $`\Re z>1/2`$. All finite corrections are $`O_\epsilon(V^\epsilon)`$ on $`\Re z\ge1/2`$ for $`\|v\|\le V,\ V\ge2`$, on the support of the finite factors of either test. Indeed one fixed $`S`$-integer multiplier clears the bounded denominators, and the corrections are bounded by a constant per prime times $`k+1`$ where applicable. The integers $`h`$ and nonzero $`|F(v_0)|`$ are $`O_F(V^4)`$ up to fixed support constants. Apply the divisor bound.

Only the square and branch directions have a pole at 1. In either case the primitive local factor there is $`1+1/p`$. Consequently
```math
\begin{gathered}
 B_*=\frac{\prod_{p\in S}(1-p^{-1})}{\zeta^S(2)},\qquad
 R_p=\frac{C_p(1/p)}{1+1/p}
       =\frac{(1-1/p)(p+1-a_p)}{p+1},\\
 r(v)=B_*\,\kappa(v_0)\prod_{p\mid h}R_p,\qquad
 \kappa(v_0)=
 \begin{cases}
 1 & F(v_0)\text{ a nonzero square},\\
 1/2 & F(v_0)=0,\\
 0 & \text{otherwise}.
 \end{cases}                                                       \tag{3}
\end{gathered}
```
The half is the residue factor of $`\zeta(2z-1)`$. There are $`O_\epsilon(V^\epsilon)`$ primitive directions of norm $`\le V`$ with $`\kappa\ne0`$. Indeed, a rational lift to the pencil curve trivializes its torsor, and for a fixed degree-two morphism the canonical height of such a lift is $`O(1+\log V)`$ by standard height comparison on a curve. Mordell–Weil lattice counting suffices. Multiplying by the possible positive scalars gives $`O_\epsilon(V^{1+\epsilon})`$ vectors. This proves the convergence assertion for $`P_\Psi(u)`$.

## 3. Averaging the central line over quartic values

For $`1/2<\eta<3/4`$, every $`\epsilon>0`$ and some $`A>0`$, we use
```math
\sum_{\substack{|D|\le X\\D\ {\rm fundamental},\ D\ne1}}
       |L(\eta+i\tau,\chi_D)|^4
       \ll_{\epsilon,\eta} X^{1+\epsilon}(1+|\tau|)^A.              \tag{4}
```
Constants may be taken uniform on compact subintervals. For completeness the input is Heath-Brown, *A mean value estimate for real character sums*, Theorem 1 (1995), in the form displayed in

[Goldfelds / build/sections/01-nonvanishing.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/01-nonvanishing.tex)

at lines 110–116. We need only the bound
```math
\sum_{\substack{t\le X\\t\ {\rm odd,\ squarefree}}}
  \left|\sum_{\substack{a\le Y\\a\ {\rm odd,\ squarefree}}}
       c_a(t/a)\right|^2
 \ll_\epsilon (XY)^\epsilon (X+Y)\sum_a|c_a|^2
```
where $`(t/a)`$ denotes the Jacobi symbol.

**Deduction of (4).** Restrict $`|D|\asymp X`$ and separate the sign and 2-part of $`D`$. For coefficients on $`n\asymp Y`$ bounded by $`\tau_0(n)n^{-1/2}`$, with $`\tau_0`$ the divisor function, the $`\ell^2`$ norm over these $`D`$ of $`\sum c_n\chi_D(n)`$ is
```math
\ll_\epsilon (XY)^\epsilon(\sqrt X+\sqrt Y).
```
Write $`n=l^2 a`$ with $`a`$ squarefree. For each $`l`$ the extra condition $`(l,D)=1`$ may be dropped after squaring the inner sum. Split off a possible factor 2 of $`a`$ and apply the displayed sieve to the odd part with the fixed symbols absorbed in the coefficients. The remaining coefficient norm is $`O_\epsilon(Y^\epsilon/l)`$. Sum the norms over $`l`$, decreasing the initial $`\epsilon`$ to absorb logarithms.

Here are details on the smooth lengths in applying that estimate. Put $`z_0=1/2+\delta+i\tau`$, $`0<\delta<1/4`$, and let $`e`$ be the parity of the primitive character. For the square of the Dirichlet $`L`$-function the completed factor is
```math
G_D(z)=(|D|/\pi)^{z+e}\Gamma((z+e)/2)^2 .
```
The completed square is entire and invariant under $`z\mapsto1-z`$ for the characters in (4). Integrating its translate by $`\lambda`$ against $`e^{\lambda^2}/\lambda`$ and shifting from 2 to $`-2`$ expresses $`L(z_0,\chi_D)^2`$ as the sum of the two integrals
```math
\frac1{2\pi i}\int_{(2)}
    \frac{e^{\lambda^2}}{\lambda}\frac{G_D(b+\lambda)}{G_D(z_0)}
       \sum_{n\ge1}\frac{\tau_0(n)\chi_D(n)}{n^{b+\lambda}}\,d\lambda,
         \qquad b=z_0,\ 1-z_0 .
```
Split $`n`$ dyadically. On a block $`Y\le X`$ move the line to an arbitrarily small positive $`c`$, and for $`Y>X`$ retain $`c=2`$. Stirling's estimate, with the Gaussian in $`\lambda`$, makes the integrated gamma ratio bounded by a power of $`1+|\tau|`$ after removing the conductor power. The sieve norm of each block is bounded by the previous norm estimate times
```math
(1+|\tau|)^A(X/Y)^c
   \begin{cases}Y^{-\delta}& b=z_0,\\ X^{-2\delta}Y^\delta& b=1-z_0.\end{cases}
```
Indeed all $`D`$-dependent factors outside the Dirichlet polynomial can be bounded on the dyadic conductor range. The sum of these norms is $`O_\epsilon(X^{1/2+\epsilon}(1+|\tau|)^A)`$ by taking $`c,\epsilon`$ in the individual bounds sufficiently small. Squaring proves (4).

**Multiplicity of values.** For any nonzero integer $`b`$ the number of $`v\in\mathbb Z^2`$ of norm $`\le V`$ with $`F(v)=b`$ is $`O_{F,\epsilon}(V^\epsilon)`$. If all factors are linear, two independent integral linear forms each take one of divisor-many values. Otherwise choose an irreducible integral factor $`G`$ of degree $`j\ge2`$ using Gauss's lemma. Up to a fixed integer constant this is the norm of $`a x-\beta y`$, where $`a\ne0`$ is an integer and $`\beta`$ an algebraic integer of degree $`j`$. For example take $`a`$ to be the leading coefficient of $`G(X,1)`$ and $`\beta`$ to be $`a`$ times one root. The ideal of the resulting element has norm dividing a fixed multiple of $`|b|`$, giving $`O_\epsilon(V^\epsilon)`$ possibilities by prime ideal factorization. For each such ideal, all possible generators here have conjugate absolute values $`O_F(V)`$, and $`\gg_F V^{1-j}`$ by the nonzero norm. Relative to any one such generator the others differ by units of logarithms $`O_F(\log V)`$. Dirichlet's unit theorem gives only a logarithmic power of choices. The element determines $`(x,y)`$ uniquely. This proves the bound after shrinking $`\epsilon`$.

For $`S`$-integers on the finite support, clear the fixed denominators first, which does not change the squareclass. Each signed fundamental $`D`$ with $`|D|\asymp X`$ occurs at most $`O_\epsilon(V^{2+\epsilon}/\sqrt X)`$ times, since the corresponding nonzero integers $`F(v)`$ have a fixed squarefree part of size $`\asymp X`$ and magnitude $`O_F(V^4)`$. Thus Hölder's inequality and (4) yield
```math
\sum_{\substack{0<\|v\|\le V\\v\ {\rm on\ finite\ support}}}
       |B_v(\eta+i\tau)|
       \ll_\epsilon V^{5/2+\epsilon}(1+|\tau|)^A .                \tag{5}
```
Indeed each discriminant block costs at most a fixed power of $`1+|\tau|`$ times
$`V^{3/2+\epsilon}(V^2\sqrt X)^{1/4}`$, and $`X\ll V^4`$. The omitted Euler factors at $`S`$ and the reciprocal of $`\zeta^S(2z)`$ are bounded on the line. Section 2 bounds the corrections and the exceptional square and branch directions. For the latter use the standard polynomial vertical bounds for the Riemann zeta function.

## 4. Contour calculation

The Mellin transform $`M_\Psi(v,\lambda)`$ on positive real-part strips decays faster than any inverse power of $`|\Im\lambda|`$, times $`\|v\|^{-2\Re\lambda}`$ on the finite support. Substitute $`t/\|v\|^2`$ and integrate by parts, using the positive real part at zero. Consequently (5) gives absolute convergence of the two integrated sums in (2) as soon as $`1+\Re u-\eta>5/4`$ and the two poles of the denominators are to the right of the line. These are precisely the requirements in the choice of $`\eta`$.

Initially take $`\Re s`$ large at fixed $`w`$. The first integral in (4) of the reflection note, summed over $`n`$ with weight $`n^{-s}`$, is exactly $`J_\Psi(u,s;2)`$. For each nonzero $`v`$ use Mellin inversion on the incomplete integral
```math
K(v;x)=\prod_{p\in S}\Psi_p(v)\int_{1/x}^\infty
                              \Psi_\infty(\sqrt t\,v)t^w\,\frac{dt}t .
```
Its Mellin transform using $`x^{-\lambda}dx/x`$ is $`M_\Psi(v,w+\lambda)/\lambda`$ for $`\Re\lambda>0`$, $`\Re(w+\lambda)>0`$. Invert with $`z=s-\lambda`$ on $`\Re z=2`$. The bound $`\|b_n\|_\infty\ll_\epsilon n^{1/2+\epsilon}`$ and large $`\Re u`$ justify the interchanges. The second integral similarly gives $`J_{\widehat\Psi}(u,s';2)`$, since the reflected exponent of $`w`$ is $`1-w`$.

Shift each contour separately for each $`v`$ to $`\eta`$. The only residue crossed comes from $`z=1`$, giving the two ray terms in (2). The shifts for fixed $`v`$ use polynomial vertical bounds and Mellin decay. The summations after shifting converge by (3) and (5). The $`v=0`$ term of the reflection note gives exactly the term with $`C(u)`$, whose product converges absolutely for $`\Re u>1/2`$. This proves (2) in the initial region. For each admissible $`\eta`$ the resulting function is meromorphic on a connected tube. Any two such tubes overlap in a connected tube containing the initial region for sufficiently large $`\Re s`$. Uniqueness of continuation proves (1)–(2) throughout the claimed domain. The same estimates are locally uniform for the special tests in §3 of the reflection note.

## 5. Moving past the Cauchy pole

In fact the meromorphic continuation and reflection extend to
```math
\boxed{\displaystyle
  \Re u>3/4,\qquad
  \min(\Re s,\Re s')>\max(0,2-2\Re u).}                            \tag{6}
```
For $`\sigma=\Re z`$ put $`K_\Psi(u,z)=\sum_{v\ne0} B_v(z)M_\Psi(v,1+u-z)`$, using the same lattice as above. For $`0<\sigma<1`$, locally away from the zeros of $`\zeta^S(2z)`$, this series converges normally in the region
```math
\Re u>
     \begin{cases}
        1-\sigma/2 & 0<\sigma\le1/2,\\
        (1+\sigma)/2 & 1/2\le\sigma<1 .
     \end{cases}                                                   \tag{7}
```
At zeros one may clear the common denominator locally, so $`K_\Psi`$ is meromorphic.

To check (7), the proof of (4) holds also at $`\delta=0`$, with the same sieve estimate. For nonsquare nonzero quartic values this gives a bound $`V^{5/2+\epsilon}(1+|\tau|)^A`$ on the sum of the absolute Dirichlet $`L`$-values on the central line, before inserting any local corrections. Interpolating with the trivial $`O_\epsilon(V^2)`$ bound at $`1+\epsilon`$ gives $`O_\epsilon(V^{3-\sigma+\epsilon})`$ for $`1/2\le\sigma\le1`$ on compact $`z`$-sets. Explicitly, apply the three-lines theorem to each sum with fixed coefficients of modulus at most one and multiply by $`e^{z^2}`$ to absorb the polynomial dependence on the imaginary part. Take the supremum over those coefficients, choosing the initial small exponents sufficiently small. The corrections from §2 cost only $`V^\epsilon`$ in this range.

For $`0<\sigma<1/2`$ apply the Dirichlet functional equation. Its cost on compact sets is $`O(|D|^{1/2-\sigma})`$ relative to $`L(1-z,\chi_D)`$. Write $`v_0`$ for the primitive vector in §2, and put $`f_0=\prod_{p\notin S}p^{\lfloor v_p(F(v_0))/2\rfloor}`$. We have $`|D| f_0^2\le4|F(v_0)|`$. The bracketed local corrections of §2 now cost $`O_\epsilon(V^\epsilon f_0^{1-2\sigma})`$. The exceptional factors at $`p\mid h`$ cost $`O_\epsilon(V^\epsilon h^{1/2-\sigma})`$, since $`1-x^2`$ is bounded away from zero locally on $`\sigma>0`$. Thus the combined cost including the conductor is $`O_\epsilon(V^{2-4\sigma+\epsilon})`$ by $`h\|v_0\|\ll V`$. The sum for $`1-z`$ is $`O_\epsilon(V^{2+\sigma+\epsilon})`$, giving the exponent $`4-3\sigma`$. The split directions satisfy the same total bound by (3) and the correction estimates. On branch directions the corrections at $`p\mid h`$ cost at most $`O_\epsilon(V^\epsilon h^{3/2-3\sigma})`$. These also suffice. Multiplication by $`\|v\|^{-2(1+\Re u-\sigma)}`$ and dyadic summation now give (7).

For fixed $`\Re u>3/4`$, take $`\eta>1/2`$ sufficiently close to $`1/2`$ in §1. When $`s`$ moves to the left of that line the continuation of the $`J_\Psi`$ term is
```math
J_\Psi(u,s;\eta)+K_\Psi(u,s).
```
Indeed in the overlap $`1/2<\Re s<\eta`$, start with an allowed line to the left of $`s`$ and shift it to $`\eta`$. The residue of $`K_\Psi(u,z)/(s-z)`$ at $`z=s`$ is $`-K_\Psi(u,s)`$. The shift uses the rapid Mellin decay and the bounds of §3, uniform on the intervening strip. The resulting expression reaches the entire left part of (6) by (7). Apply the same argument to $`s'`$ for the other term. These descriptions agree on their initial overlaps and prove (6).

## 6. A second polar coefficient at the corner

The isolated $`s'=1`$ coefficient of (2) can be continued separately all the way to $`\Re u>0`$. Its behavior as $`u\downarrow0`$ involves both the residue and the rational split contribution from the original note.

For an arbitrary test $`T`$ as in §1, write $`v_0`$ for one sign representative of each primitive direction. Set
```math
\begin{split}
   G(u)&=\sum_{(h,S)=1}\frac{\prod_{p\mid h}R_p}{h^{2u}},\\
   A_T(v_0,u)&=\int_0^\infty T_\infty(\sqrt t\,v_0)t^u\,\frac{dt}t,\\
   D_{T,p}(v_0,u)&=\sum_{j\in\mathbb Z}p^{-2ju}T_p(p^j v_0).
\end{split}
```
Separating the positive scalar and the two signs in (3) gives initially for $`\Re u>1/2`$
```math
P_T(u)=2 B_* G(u)\sum_{v_0}\kappa(v_0) A_T(v_0,u)
                                      \prod_{p\in S}D_{T,p}(v_0,u). \tag{8}
```
The ray sum on the right converges normally for $`\Re u>0`$, since each finite series has a uniform lower cutoff and a geometric tail, while the primitive directions have the sparsity from §2. The scalar sum is
```math
\begin{split}
 G(u)&=\zeta^S(2u)\prod_{p\notin S}\left(1+(R_p-1)p^{-2u}\right)\\
 &=\frac{\zeta^S(2u)\,U_0(u)}
          {\zeta^S(1+2u)\zeta^S(1+4u)L^S(E,1+2u)},\qquad
                        U_0(0)=\zeta^S(2).                         \tag{9}
 \end{split}
```
Indeed with $`y=p^{-2u}`$, divide the numerator $`1+(R_p-1)y`$ by
```math
(1-y/p)(1-y^2/p)(1-a_p y/p+y^2/p).
```
Since $`R_p-1=-1/p-(1-1/p)a_p/(p+1)`$, Hasse gives a quotient $`1+O(p^{-3/2})`$ on $`\Re u\ge0`$, and still a summable error on a slightly larger half-plane. At zero the local quotient is $`(1-p^{-2})^{-1}`$. This proves (9) and the claimed separate meromorphic continuation. On a nontrivial torsor the ray sum is identically zero.

For the trivial torsor take the pencil $`|2O|`$. Denote its positive algebraic rank by $`r`$, its torsion order by $`d`$ and its regulator by $`R_E`$ for the full canonical $`x`$-height. Write $`r_{\rm an}`$ for the analytic rank, $`C_E=L^{(r_{\rm an})}(E,1)/r_{\rm an}!`$, and
```math
A_S=\prod_{p\in S}\frac{L_p(E,1)}{1-p^{-1}} .
```
Use $`T=\widehat\Psi`$ for an input with $`\widehat\Psi(0)\ne0`$. Then
```math
\boxed{\displaystyle
  \frac{P_{\widehat\Psi}(u)}{C(u)\widehat\Psi(0)}
     \sim -2^{\,1-r_{\rm an}}\left(\frac{\pi}{2}\right)^{r/2}
                    \frac{d}{\sqrt{R_E}}\,u^{-r/2}
                    \qquad (u\downarrow0).}                       \tag{10}
```
The estimate is also valid for the holomorphic family $`\Psi(w)`$ of the reflection note on the divisor $`s'=1,\ w=1-u`$, provided the limiting transform at zero is nonzero. In that case use $`\widehat{\Psi(1-u)}(0)`$ in the denominator.

To verify the normalization, uniformly in $`v_0`$ on primitive directions,
```math
A_T(v_0,u)=\|v_0\|^{-2u}\left(T_\infty(0)/u+O(1)\right),\qquad
   D_{T,p}(v_0,u)=T_p(0)/(1-p^{-2u})+O(1).
```
The first estimate follows by removing the constant at the origin after scaling to the unit circle. The second follows by local constancy. Also
```math
\sum_{v_0}\kappa(v_0)\|v_0\|^{-2u}
     \sim \frac{d}{2\sqrt{R_E}}\left(\frac{\pi}{2}\right)^{r/2}u^{-r/2}.
```
In fact $`\log\|v_0\|=H(P)+O(1)`$ for either rational lift $`P`$, by bounded difference of heights in the $`x`$-pencil. Each unbranched split direction has two lifts, while each branch direction receives weight one half. Apply ordinary Gaussian summation on the Mordell–Weil lattice.

From (9) and $`B_*`$ in (3), using $`\zeta(0)=-1/2`$,
```math
\frac{B_*G(u)}{\prod_{p\in S}(1-p^{-2u})}
       \sim -2^{2-r_{\rm an}}\,u^{2-r_{\rm an}}\frac{A_S}{C_E}.
```
In particular the finite scalar sums remove exactly the zeros contributed by the omitted Euler factors of $`\zeta^S(2u)`$. Meanwhile the residue calculation (6) of the reflection note gives
```math
C(u)\sim 2u^{1-r_{\rm an}} A_S/C_E .
```
Substitute these estimates into (8), including its two signs, to obtain (10). If the ranks agree, the isolated $`s'=1`$ coefficient of $`\mathcal Z`$, namely $`P_{\widehat\Psi}(u)/2`$, has order $`u^{1-3r/2}`$ along this real approach. Formula (10) compares the separately continued polar coefficients. Its derivation uses one Euler product and one lattice sum, and imposes no equality between their constants.

## 7. Limits of the absolute method

**Higher moments.** If (4) is replaced by a central moment of order $`b\ge2`$ with conductor exponent $`1+\delta+\epsilon`$, $`\delta\ge0`$, the same multiplicity argument costs
```math
V^{2-2/b+\epsilon}\left(V^2 X^{1/2+\delta}\right)^{1/b}
          \ll V^{2+(2+4\delta)/b+\epsilon}.
```
Here the moment is assumed on the lines just to the right of $`1/2`$, with polynomial growth in the imaginary part. The resulting threshold for (1) is $`\Re u>1/2+(1+2\delta)/b`$. A sixth moment would improve §1 by this argument only if $`\delta<1/4`$. Even a pointwise Lindelöf bound in this Dirichlet family would give only $`\Re u>1/2`$ by this approach.

**Divergence for a fixed vertical line.** The limitation at $`1/2`$ is intrinsic to the absolute integral of the separated terms on these lines. Fix $`1/2<\eta<1`$, $`0\le u\le\eta`$ real and $`s`$ off the line $`\Re z=\eta`$. Use either the real Gaussian $`e^{-\pi\|v\|^2}`$ with finite tests the indicators of $`\mathbb Z_p^2`$, or the test of §3 of the reflection note at real $`w`$, with nonzero nonnegative cutoffs and $`\psi\ge0`$. Then
```math
\sum_{0\ne v\in U^2}\int_\mathbb R
       \left|\frac{B_v(\eta+i\tau)M_\Psi(v,1+u-\eta-i\tau)}
                         {s-\eta-i\tau}\right|d\tau=\infty.       \tag{11}
```
Take primitive integral vectors of norm between $`V`$ and $`2V`$ in a fixed smaller open set where the angular and finite cutoffs are bounded below by positive constants. There are $`\gg V^2`$ such vectors by primitive lattice counting with fixed congruence conditions. This follows directly by Möbius inversion on the common divisor away from $`S`$, with positive density and $`O(V\log V)`$ error using an angular sector and finitely many residue classes. Remove the $`O_\epsilon(V^\epsilon)`$ exceptional rational directions of §2.

For each remaining $`v`$, $`B_v(z)`$ is holomorphic for $`\Re z>1/2`$. We have $`B_v(2)\ge\prod_{p\notin S}(1-p^{-2})>0`$, using the local root series with constant term one and nonnegative root counts before multiplication by $`1-p^{-2}`$. For the Gaussian use $`H(z)=1`$, and for the discriminant test use $`H(z)=\widetilde\psi(1+u-z)`$, entire and positive at 2. Cauchy's formula with the weight $`e^{(z-2)^2}`$ gives
```math
1\ll \int_\mathbb R |B_v(\eta+i\tau)H(\eta+i\tau)| e^{-\tau^2}\,d\tau .
```
Indeed integrate $`B_v(z)H(z)e^{(z-2)^2}/(z-2)`$ between $`\eta`$ and a line tending to the right. The far line vanishes by the Dirichlet series bound for $`\Re z\ge3`$ and at most exponential growth of $`H`$ in the real part. The horizontal limits follow from polynomial vertical growth on each fixed strip.

For the discriminant test the real Mellin transform is the displayed $`H(z)`$ times $`\rho_\infty([v])|F(v)|^{-(1+u-z)/2}`$. For the Gaussian it is $`(\pi\|v\|^2)^{-(1+u-z)}\Gamma(1+u-z)`$. In the Gaussian case the absolute gamma factor dominates a fixed positive multiple of $`(1+|\tau|)e^{-\tau^2}`$ by Stirling's formula and nonvanishing. The same domination holds for the constant factor one in the discriminant case. Thus each chosen vector contributes at least a constant times $`V^{-2(1+u-\eta)}`$ to (11), absorbing the linear denominator. Each dyadic annulus contributes $`\gg V^{2\eta-2u}`$. This proves (11), including equality of the exponents at the endpoint.

The argument leaves open cancellation across lattice vectors, between reflected terms, or after other contour deformations. The next obstruction uses the pole itself and applies even if new cancellation is available.

## 8. The reflected residue has no meromorphic germ at the corner

**Theorem.** Take the trivial torsor and pencil $`|2O|`$, with positive algebraic rank. Let $`\Psi(w)`$ be the tests of §3 of the reflection note with fixed cutoffs and $`\widehat{\Psi(1)}(0)\ne0`$. The same result holds for fixed allowed Schwartz tests with nonzero integral. Along $`s'=1`$, the coordinates are $`w=1-u,\ s=2u`$. The residue in $`s'-1`$ of $`\mathcal Z`$ is generically $`P_{\widehat{\Psi(1-u)}}(u)/2`$, by (2). Its continuation (8)–(9) to $`\Re u>0`$ has **no meromorphic extension at zero**, even after any finite substitution $`u=v^q`$ on the positive real approach.

Consequently there is no two-variable meromorphic germ of the full function at $`(1,0)`$ compatible with this continued residue. In particular a meromorphic continuation on a neighborhood of the whole real segment of $`s'=1`$ joining the domain of (2) to the corner is impossible. This conclusion concerns meromorphic continuation through the corner. It leaves open sectorial asymptotics approaching the corner.

**Removing the known scalar factors.** Let $`T(u)=\widehat{\Psi(1-u)}`$, $`c=T(0)(0)\ne0`$, with the first zero denoting the parameter. Define
```math
\mathcal H(u)=
       \frac{u\prod_{p\in S}(1-p^{-2u})}{B_*G(u)}\,P_{T(u)}(u).
```
By (9) the scalar removed is meromorphic at zero and not identically zero. Thus a convergent Laurent series in any finite root of $`u`$ for the residue would give one for $`\mathcal H`$.

For a point $`P\in E(\mathbb Q)`$ let $`v_P`$ be a primitive pair representing its image in the pencil. By (8), for small positive real $`u`$,
```math
\mathcal H(u)=\sum_{P\in E(\mathbb Q)}
                \|v_P\|^{-2u} b_\infty([v_P],u)
                                   \prod_{p\in S}b_p([v_P],u).      \tag{12}
```
Indeed $`2\kappa(v_P)`$ counts the rational points in the fiber, including the branch fibers. The weights are
```math
\begin{aligned}
 b_\infty([v],u)&=
    u\int_0^\infty T_\infty(u)(\sqrt t\,v/\|v\|)\,t^u\,\frac{dt}t,\\
 b_p([v],u)&=(1-p^{-2u})D_{T(u),p}(v,u),
\end{aligned}
```
where the finite argument is primitive at $`p`$. The real weight extends holomorphically across $`u=0`$ in the smooth functions on the real projective line. Subtract the value at the origin for $`0<t<1`$ to see this, also after any angular derivative, with a remainder $`O(\sqrt t)`$. It takes the constant value $`T_\infty(0)(0)`$ at zero. For the finite weights subtract the geometric tail. They are holomorphic near zero with fixed levels of local constancy, and likewise specialize to $`T_p(0)(0)`$. Their product at zero, including the real weight, is the nonzero constant $`c`$.

**Local height corrections.** Write $`H(P)`$ for the full canonical $`x`$-height. For $`P\ne O`$ one has
```math
\log\|v_P\|=H(P)+g_\infty(P)+\sum_{p\in S_1}g_p(P),               \tag{13}
```
where $`S_1\supseteq S`$ is fixed and finite, $`g_\infty`$ is smooth on $`E(\mathbb R)`$, and $`g_p`$ is locally constant on $`E(\mathbb Q_p)`$. We recall the ingredients to make precise the regularity in this step. Use the classical local height decomposition and Néron functions for elliptic curves, for instance Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Chapter VI. In minimal $`x`$-coordinates the naive height for the Euclidean norm at infinity is the sum of $`\frac12\log(1+x^2)`$ there and $`\log^+|x|_p`$ at finite places. Subtract the canonical local heights of $`2[O]`$, normalized to sum to $`H`$. At good primes the difference vanishes. At finite places the intersection term for $`2[O]`$ is $`\log^+|x|_p`$, and the remaining Néron correction depends only on the special-fiber component and the fixed normalization. This gives local constancy through $`O`$. At the real place the canonical local height is smooth away from $`O`$, and in a real parameter $`t`$ there it differs from $`-2\log|t|`$ by a smooth function, as follows also from the complex sigma-function formula. The Euclidean term has the same property since $`x=t^{-2}`$ times an analytic unit. Thus their difference is smooth across $`O`$. A rational projective change of the pencil coordinates adds the log ratios of the transformed to original homogeneous norms by the product formula. These ratios are smooth at infinity, locally constant at finite places and trivial outside finitely many primes. This gives (13).

The finite weights in (12) pulled back to $`E(\mathbb Q_p)`$ and the functions $`g_p`$ factor through fixed finite group quotients $`K_p`$. Indeed each is locally constant with a common finite partition, and by compactness one open subgroup suffices for all the cosets in the partition. Let $`K=E(\mathbb R)\times\prod_{p\in S_1}K_p`$, and write $`\iota`$ for the rational point map to $`K`$. Substitute (13) into (12), absorbing the exponentials of the local corrections into the weights. The possibly exceptional term at $`O`$ changes the sum by a function $`e_0(u)`$ holomorphic near zero. For a free basis $`P_1,\ldots,P_r`$, write $`A`$ for its positive definite Gram matrix, $`\det A=R_E`$. Summing the weights over torsion translates gives
```math
\mathcal H(u)-e_0(u)=\sum_{n\in\mathbb Z^r}
      e^{-2u n^{\mathsf t}A n}\,
       b\left(\sum_i n_i\iota(P_i),u\right),                       \tag{14}
```
where $`b`$ is holomorphic near zero with values in the smooth functions on $`K`$, and $`b(x,0)=dc`$ for every $`x\in K`$.

**Poisson and the inverse Laplace transform.** Expand
```math
b(x,u)=\sum_{\chi\in K^\vee}\sum_{j\ge0}
                    a_{\chi,j}u^j\chi(x).
```
For some $`R_0>0`$ one has $`\sum_\chi |a_{\chi,j}|\ll R_0^{-j}`$. Indeed $`K`$ is a finite union of circles. Integration by parts twice on the circles and Cauchy's estimate in $`u`$ on a fixed small circle give the bound. At $`j=0`$ only the trivial character occurs, with coefficient $`dc`$.

Write $`\chi(\iota(P_i))=\exp(2\pi i\theta_{\chi,i})`$ with representatives in $`[0,1)`$. Put $`y=1/u`$ and
```math
t_{\chi,l}=\frac{\pi^2}{2}
          (l-\theta_\chi)^{\mathsf t}A^{-1}(l-\theta_\chi),
                       \qquad l\in\mathbb Z^r.
```
Lattice Poisson summation in (14) gives, for sufficiently large real $`y`$,
```math
\sqrt{R_E}(2u/\pi)^{r/2}(\mathcal H(u)-e_0(u))
   =\sum_{\chi,l,j} a_{\chi,j}\,y^{-j}\exp(-t_{\chi,l}y).            \tag{15}
```
The sums converge absolutely since $`\sum_l e^{-y t_{\chi,l}}`$ is bounded uniformly in $`\chi`$ for $`y\ge1`$.

The right side of (15) is the Laplace transform on $`[0,\infty)`$ of a measure with atoms
```math
dc\sum_{l\in\mathbb Z^r}\delta_{t_{1,l}}.   \tag{16}
```
In fact for every $`j\ge1`$ the inverse transform of $`y^{-j}e^{-t y}`$ is the density
$`\mathbf1_{x>t}(x-t)^{j-1}/(j-1)!`$. The total variation norms after weighting by $`e^{-y_0x}`$, for fixed large $`y_0`$, sum absolutely by the bounds used in (15). Thus these terms together give an absolutely continuous measure, even when the shifts $`t_{\chi,l}`$ accumulate. No lower bound for elliptic logarithms is needed.

If $`\mathcal H(u)`$ had a convergent Laurent series in $`u^{1/q}`$, then the left side of (15) would have one in $`u^{1/(2q)}`$. It is bounded for small positive $`u`$ by (15), so only nonnegative powers occur. Substituting $`u=1/y`$, the constant term would give an atom at zero and all other terms would give an absolutely continuous measure. Indeed $`y^{-\alpha}`$ for $`\alpha>0`$ has inverse density $`x^{\alpha-1}/\Gamma(\alpha)`$, and exponential weighting again gives absolute summability by convergence of the series at $`y_0`$. Uniqueness follows by weighting the two measures by $`e^{-y_0x}`$ and pushing forward by $`x\mapsto e^{-x}`$. The transforms at $`y_0+n`$ give equality of all polynomial moments on $`[0,1]`$, hence equality of the finite measures. This contradicts the nonzero atoms at positive $`t_{1,l}`$ in (16), since $`r>0`$.

Finally, the Laurent coefficient of a two-variable meromorphic germ along the smooth divisor $`s'-1=0`$ is meromorphic in $`u`$ near zero. To see it write a quotient of holomorphic germs in the coordinates $`u,s'-1`$, remove the maximal power of $`s'-1`$ from the denominator, and compute the required coefficient by finitely many derivatives over the field of meromorphic germs in $`u`$. This proves the incompatibility asserted in the theorem. The obstruction does not compare the two BSD constants. It shows that any comparison at this corner must allow a more singular behavior than a meromorphic extension carrying the reflected residue.

**Recovering the dual length spectrum.** The function $`u^{r/2}\mathcal H(u)`$ alone suffices to recover the dual lengths, including multiplicities. Indeed the $`e_0`$ correction contributes no atoms since $`r>0`$. By (15)–(16) the atomic part of the inverse Laplace measure in $`y=1/u`$ is
```math
\left(\frac\pi2\right)^{r/2}
           \frac{dc}{\sqrt{R_E}}\sum_{l\in\mathbb Z^r}
                        \delta_{(\pi^2/2)l^{\mathsf t} A^{-1}l}.
```
Dividing by the single mass at zero gives the counting measure of the lengths in this convention. Its cumulative count through $`X`$ is asymptotic to $`v_r\sqrt{R_E}(2X/\pi^2)^{r/2}`$, where $`v_r`$ is the Euclidean unit ball volume. Thus this recovers the regulator independently of knowing the torsion order, from an input that already includes the rational split rays.

**The termwise specialization with fixed cutoffs.** There is a parallel obstruction for the sum at $`s=0`$ in §3 of the reflection note before exhaustion. Assume the fixed nonnegative angular cutoffs have positive product on at least one rational split direction. Then
```math
\sum_{D\ {\rm globally\ split}}\rho(D)H(D)^{-u}
```
has no convergent Laurent series in a finite root of $`u`$ near zero on the positive real approach. Here $`H(D)`$ denotes the square root of the order discriminant, distinct from the point height $`H(P)`$.

In fact the sum is one half the sum over rational lifts with the weight
```math
\rho([v_P])\|v_P\|^{-2u}
 |F(v_P/\|v_P\|)|_\infty^{-u/2}\prod_{p\in S}|F(v_P)|_p^{-u/2},
```
extended by zero at branch directions. The support is separated from the branch locus at each indicated place. The extra angular factors are therefore smooth at infinity and locally constant at the finite places, with the same regularity in $`u`$ as in (12). Apply (13)–(15). In this case the weight at $`u=0`$ is nonnegative and can vary with the angle. To see that at least one positive-location atom survives, retain only the terms $`j=0`$ in (15). They are exactly the Poisson transform of the same lattice sum with the weight frozen at zero, valid for every real $`u>0`$. If there were no atoms away from zero this normalized static sum would be constant. It is positive at each $`u>0`$ by the hypothesis on the cutoffs. As $`u\to\infty`$ it tends to zero if the weight vanishes on all torsion points, and to infinity otherwise, by the prefactor $`u^{r/2}`$. This proves the contradiction. The inverse Laplace argument above now applies unchanged. This last reasoning requires fixed separated cutoffs and gives no assertion about passage to their exhaustion.

## 9. The full split sum without angular cutoffs

Keep the trivial torsor and $`|2O|`$, with positive algebraic rank $`r`$. Use $`A,H(P),R_E,d`$ as in §8. Define
```math
B(u)=\sum_{D\ {\rm globally\ split}} H(D)^{-u}
       =\frac12\sum_{P\in E(\mathbb Q)\setminus E[2]}e^{-u h(P)},
       \qquad h(P)=\log H(D_P),\qquad \Re u>0 ,
```
with $`D_P=\{P,-P\}`$. This is the uncut sum in the termwise specialization of §3 of the reflection note. For a smooth $`\phi`$ compactly supported in $`(1,2)`$ of integral one, and fixed real $`b>0,\ x>0`$, set
```math
u=(b+iTt)^{-1},\qquad
          x_l=\frac{\pi^2}{2}l^{\mathsf t}A^{-1}l
                        \quad(l\in\mathbb Z^r).
```

**Theorem.** With the positive-real branch for $`u^{r/2}`$,
```math
\boxed{\displaystyle
  \int_1^2 \phi(t)e^{iTtx} u^{r/2}B(u)\,dt
   = \frac{d}{2\sqrt{R_E}}\left(\frac{\pi}{2}\right)^{r/2}
                 e^{-bx}\#\{l:x_l=x\}
           +O(T^{-1/(r+2)}) .}                                    \tag{17}
```
The implicit constant may depend on the fixed data, $`x,b,\phi`$. In particular the uncut termwise specialization has no meromorphic germ at zero, even after a finite root substitution. No elliptic logarithm estimate is needed.

**Local corrections and a height lower bound.** For the primitive pair $`v_P`$, set
```math
b_\infty(P)=|F(v_P/\|v_P\|)|_\infty,\qquad
  b_p(P)=|F(v_P)|_p\quad(p\in S).
```
Here the $`b_v`$ refer only to these local values in §9. On local points the finite expression uses any primitive local pair. By the discriminant formula and (13),
```math
h(P)=2H(P)+g(P),\qquad
    g(P)=2g_\infty(P)+2\sum_{p\in S_1}g_p(P)
                      +\tfrac12\sum_{v\in S\cup\{\infty\}}\log b_v(P).
                                                                    \tag{18}
```
There are constants $`c_1>0,c_2`$ with $`h(P)\ge c_1 H(P)-c_2`$. Indeed the fixed-place subspace theorem estimate (3) of §2 of [`quartic.md`](quartic.md) gives
$`\prod b_v(P)\gg \|v_P\|^{-3}`$. In brief, near a zero at each indicated place take the linear form of that root and an independent form, and elsewhere the two coordinates. The product of their absolute values after local normalization is bounded above by a constant times the product of the $`b_v`$, since all roots are simple. The subspace theorem bounds that normalized product below by $`\|v_P\|^{-3}`$ outside finitely many directions for each of the finitely many choices of forms. The exceptional nonzero quartic values can be absorbed in the constant. Therefore $`h(P)\ge\frac12\log\|v_P\|-O(1)`$, as required by (13). This also gives normal convergence of $`B(u)`$ on $`\Re u>0`$.

**A Fourier bound for truncated corrections.** Use the compact group
```math
K'=E(\mathbb R)\times\prod_{p\in S_1} E(\mathbb Q_p)
```
with the rational point map implicit. For a function with absolutely summable Fourier coefficients let $`\|f\|_{\rm abs}=\sum_\chi|\widehat f(\chi)|`$, using probability Haar measures. This norm dominates the sup norm and is submultiplicative by convolution. For large $`J`$ one can replace $`g`$ in (18) by a real function $`g_J`$ on $`K'`$ satisfying
```math
\|g_J\|_{\rm abs}\ll J,\qquad
  |g_J(P)-g(P)|\ll e^{-cJ}\quad\text{outside }\mathcal E_J,        \tag{19}
```
where $`\mathcal E_J`$ consists of points in a union of a bounded number of local balls of radii $`O(e^{-cJ})`$ around the local 2-torsion, for some fixed $`c>0`$. Include all rational 2-torsion there.

To see this, the fixed smooth and locally constant terms in (18) already have finite norm. On each real circle use an additive coordinate $`\theta\bmod1`$. The zeros of $`b_\infty`$ on the curve have order two by simple branching. Dividing by $`\prod_{Q}|1-e^{2\pi i(\theta-\theta_Q)}|^2`$ over the zeros on that circle leaves a smooth positive function. Replace each logarithm $`\log|1-e^{2\pi i(\theta-\theta_Q)}|`$ by
```math
\log|1-(1-e^{-J})e^{2\pi i(\theta-\theta_Q)}|.
```
Its absolute Fourier norm is $`\sum_{n\ge1}(1-e^{-J})^n/n=J`$. Its error is $`O(e^{-J/2})`$ when the original absolute value is at least $`e^{-J/2}`$. Extension by zero from one circle to the real group preserves the bound, since this is a coset of the identity component of finite index.

At a finite place near $`Q\in E(\mathbb Q_p)[2]`$, use a formal parameter $`z`$ at $`O`$ translated by $`Q`$. On a sufficiently small ball the logarithm is a constant plus $`2\log|z|_p`$ by the same branching, and away from the balls it is locally constant. The sets $`v_p(z)\ge j`$ for large $`j`$ are cosets of open subgroups. The indicator of any such coset has absolute Fourier norm one by character orthogonality in the finite quotient. Write the valuation as a fixed locally constant part plus the sum of these indicators. End the sum at $`\lfloor J/\log p\rfloor`$. This gives (19).

For $`Y\ge1`$ we have
```math
\#\{P\in\mathcal E_J:H(P)\le Y\}
                     \ll 1+(Y/J)^{r/2}.                            \tag{20}
```
Within one such ball two distinct points differ by a nonzero point locally within $`O(e^{-cJ})`$ of $`O`$. The local pole of order two of $`x`$ implies $`h_x(P-P')\gg J`$, and hence $`H(P-P')\gg J`$ by bounded difference of heights. Disjoint balls of radius a small multiple of $`\sqrt J`$ in the real Mordell–Weil lattice prove (20).

**Gaussian summation for the truncated weight.** Uniformly for every character $`\chi`$ of $`K'`$ and $`t\in[1,2]`$,
```math
\left|u^{r/2}\sum_{P\in E(\mathbb Q)}
                   \chi(P)e^{-2uH(P)}\right|\ll_b 1.               \tag{21}
```
In fact apply Poisson as in (15) with one character, using $`\Re(1/u)=b`$. The absolute sum on the dual side is bounded uniformly in the translate, and the torsion sum is at most $`d`$. Choose $`1\ll J\le T`$. By the power series of the exponential and (19),
$`\|e^{-u g_J}-1\|_{\rm abs}\le e^{O(J/T)}-1\ll J/T`$.
Therefore replacing $`2H`$ by $`h_J=2H+g_J`$ in the normalized Gaussian sum changes it by $`O(J/T)`$, uniformly in $`t`$.

Outside $`\mathcal E_J`$, the replacement of $`h_J`$ by $`h`$ in the normalized sum costs $`O(T^{r/2-1} e^{-cJ})`$. Indeed (19) gives the extra factor $`O(e^{-cJ}/T)`$, while the real part of $`u`$ is comparable to $`T^{-2}`$ and $`h_J\ge 2H-O(J)`$. Thus the absolute Gaussian sum before normalization is $`O(T^r)`$.

**Exceptional points.** For $`a\ge-CJ`$ and $`J\le T`$, the oscillatory integral satisfies
```math
\left|\int_1^2\phi(t)e^{iTtx}u^{r/2}e^{-ua}\,dt\right|
    \ll_{b,x,C,\phi} T^{-r/2-1/2}\exp(-c_b\max(a,0)/T^2).         \tag{22}
```
Write $`z=a/T^2,\ \delta=b/T`$. The phase divided by $`T`$ is
$`xt+zt/(t^2+\delta^2)`$. After removing $`T^{-r/2}`$, the amplitude and its first derivative are $`O((1+|z|)\exp(-c_b'\max(z,0)))`$. This uses the factor $`\exp(-bz/(t^2+\delta^2))`$. For $`z\le x/2`$, the phase derivative before multiplying by $`T`$ is bounded below by $`x/2`$ for large $`T`$, so integrate by parts. For $`z>x/2`$ the second derivative before multiplying by $`T`$ is
```math
\frac{2zt(t^2-3\delta^2)}{(t^2+\delta^2)^3}
                   \gg z.
```
Apply the second derivative estimate of van der Corput and decrease $`c_b'`$ to absorb the polynomial. This proves (22).

Use (22) separately for $`a=h(P)`$ and $`a=h_J(P)`$ on the exceptional points, using only the latter at the excluded branch points. The lower bounds for both heights and (20), summed in dyadic height ranges around $`T^2`$, give total cost
```math
O\left(T^{-r/2-1/2}
                       \left(1+\frac{T^r}{J^{r/2}}\right)\right).
```
Choosing $`J=T^{1-1/(r+2)}`$ balances this against $`J/T`$. Thus the left side of (17) differs from the same integral with $`B(u)`$ replaced by $`\frac12\sum_P e^{-2uH(P)}`$ by $`O(T^{-1/(r+2)})`$.

Finally Poisson summation gives
```math
\frac{u^{r/2}}{2}\sum_P e^{-2uH(P)}
   = \frac{d}{2\sqrt{R_E}}\left(\frac{\pi}{2}\right)^{r/2}
                    \sum_l e^{-b x_l}e^{-iTt x_l}.
```
Integration against $`\phi(t)e^{iTtx}`$ keeps precisely the terms $`x_l=x`$ up to a rapidly decreasing error, since the other frequencies are bounded away from $`x`$ and the Gaussian coefficients are summable. This proves (17).

For real $`u\downarrow0`$, $`u^{r/2}B(u)`$ stays bounded by the first height lower bound. If $`B`$ admitted a convergent Laurent series in a finite root of $`u`$, then $`u^{r/2}B(u)`$ would have only nonnegative powers in such a series, doubling the root degree if necessary. The identity theorem would give the same series on the small right half-disk. Along the path of (17) it would converge uniformly to its constant term, giving zero after oscillatory integration at any $`x>0`$. Taking $`x`$ equal to one positive dual length contradicts (17). The full termwise specialization multiplies $`B(u)`$ by $`2^{-|S|}\widetilde\psi(1+u)`$, nonzero at zero, so has the same obstruction.
