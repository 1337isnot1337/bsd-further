# Squarefree projective pairs and the local point discrepancy

Calculation. At a prime the full projective sum here is simply the number of points on the reduced elliptic curve minus the number of elements of the ground field. No coefficient is specified at any higher prime power. A cutoff on small primes grows with the size of the test, and the effect of coincident reductions of rational split directions is uniformly negligible. The analytic and arithmetic limits below are evaluated separately. Their required comparison remains open.

## 1. The finite test

Keep a minimal Weierstrass equation for $`E/\mathbb Q`$, its $`x`$-map and integral binary quartic $`F`$, the signed primitive columns and conventions of [`finite-pairs.md`](finite-pairs.md). Take $`T\to\infty`$ and use only primes $`p>T`$ in the following matrices. We take $`T`$ large enough to exclude the finitely many bad and small primes there. Let $`P_p=\mathbb P^1(\mathbb F_p)`$ and let $`\mathcal N_p`$ be the set of directions supporting no point of $`E(\mathbb F_p)`$, of cardinal $`N_p=p/2+O(\sqrt p)`$. For $`x\in P_p`$ write
```math
d_p(x)=\#\{P\in E(\mathbb F_p):x(P)=x\}
                                      -\mathbf1_{x\ne\infty}.
```
In particular $`d_p(\infty)=1`$. Form
```math
\begin{split}
    a_z(x)&=1-(p+1)\mathbf1_{x=z},\\
    B_p(x,y)&=\frac1{N_p}\sum_{z\in\mathcal N_p}a_z(x)a_z(y)
                             +\mathbf1_{x=y}d_p(x).
 \end{split}                                                       \tag{1}
```
There are two useful exact identities. With $`n_p=\#E(\mathbb F_p)=p+1-a_p`$,
```math
\begin{split}
         \sum_{x,y\in P_p}B_p(x,y)&=n_p-p=1-a_p,\\
         B_p(x,y)&=1+\mathbf1_{x=y}d_p(x)
                     \qquad(x,y\notin\mathcal N_p).
 \end{split}                                                       \tag{2}
```
Indeed the first term of (1) has zero row and column sums. Its entries on the indicated directions are one.

Set $`B_n=\prod_{p\mid n}B_p`$ for squarefree $`n`$ supported on $`p>T`$, using CRT on $`P(n)=\mathbb P^1(\mathbb Z/n\mathbb Z)`$, and set $`B_n=0`$ for all other positive integers. Take $`P(1)`$ a singleton and $`B_1=1`$. Define $`U_n=\sum_{x,y\in P(n)}B_n(x,y)`$. For primitive integral columns we use the reductions as arguments of $`B_n`$. There is a unique extension in the span of products of line indicators, fixed under Fourier in either column, as in §6 of [`central-theta.md`](central-theta.md). It has value $`U_n`$ at zero. No extension is needed for the sums below.

For every $`m\ge1`$ define
```math
Q_m(u,v)=\sum_{nj=m}(-1)^{j-1}B_n([u]_n,[v]_n),
       \qquad A_m=\sum_{nj=m}(-1)^{j-1}U_n.                        \tag{3}
```
The dependence on $`T`$ is suppressed. Use $`g`$ as in §3 of the central theta note, put $`I_j=\int t^jg(t)\,dt`$, and define
```math
c_T=\prod_{p\le T}(1-p^{-1})\prod_{p>T}(1-p^{-2}),
                 \qquad L_T=\prod_{p\le T}L_p(E,1).
```
At bad primes $`L_p(E,1)^{-1}`$ is the number of smooth points of the minimal special fiber divided by $`p`$.

## 2. The unrestricted sum at the moving cutoff

Suppose elliptic RH and analytic rank $`r\ge1`$, with $`C_E=L^{(r)}(E,1)/r!`$. We have
```math
\boxed{\displaystyle
  \lim_{T\to\infty}\frac{1}{L_T T^r}
       \sum_{m\ge1} \frac{g((\log m)/T)}m A_m
      =\frac{2\log2}{C_E}\frac{I_{r-1}}{(r-1)!}.}                 \tag{4}
```
For the proof write a superscript $`>T`$ for deleted small primes. By (2), initially in $`\Re s>3/2`$,
```math
\begin{split}
   \sum_n U_n n^{-s}
    &=\prod_{p>T}(1+(1-a_p)p^{-s})
       = \frac{\zeta^{>T}(s)}
                  {\zeta^{>T}(2s-1)L^{>T}(E,s)} D_T(s),\\
  D_{T,p}(s)&=\frac{(1+(1-a_p)x)(1-x)}
                         {(1-px^2)(1-a_px+px^2)},\qquad x=p^{-s}.
 \end{split}                                                       \tag{5}
```
The numerator minus denominator is $`(a_p-1)x^2-a_p p x^3+p^2x^4`$. Thus $`D_{T,p}=1+O(p^{-3/2})`$ uniformly on $`\Re s\ge1`$, and $`D_{T,p}(1)=1`$ exactly. The factor two in (4) comes from the ratio of zeta poles in (5).

As in §3 of [`central-theta.md`](central-theta.md) the weighted sum is the integral of $`G(z)`$ times (5) times $`(1-2^{1-s})\zeta(s)`$, at $`s=1+z/T`$, with $`dz/(2\pi i)`$. For fixed large $`T`$ the same contour shift is valid, with the extra inverse zeta absolutely convergent in the closed region of the shift. On $`z=1+i\tau`$ the extra small-prime ratio after dividing by $`L_T`$ is
```math
R_T(s)=
    \prod_{p\le T}\frac{1-p^{-s}}{1-p^{1-2s}}
                       \frac{L_p(E,s)}{L_p(E,1)}.
```
The logarithm with the branches from the local series satisfies
```math
|\log R_T(s)|\ll_E
        \min\left\{\frac{1+|\tau|}{\sqrt T},\frac{\sqrt T}{\log T}\right\}.
                                                                    \tag{6}
```
Indeed Hasse and the Euler factors give a bound $`O_E(p^{-1/2})`$ and a derivative bound $`O_E(p^{-1/2}\log p)`$ for each logarithm on the half-plane. Both sums have the stated bounds by the elementary prime counting upper estimate. In particular $`R_T\to1`$ at each fixed $`z`$, and the geometric mean of the two bounds in (6) is $`O_E(\sqrt{1+|\tau|}/\sqrt{\log T})`$. This is absorbed by the Gevrey decay $`e^{-c\sqrt{|\tau|}}`$ on the entire line.

For the remaining zeta ratio near $`s=1`$ use its removable value 2. Outside that neighborhood, $`|\tau|\gg T`$ on this line, so the crude $`|1/\zeta(2s-1)|\le\zeta(1+2/T)\ll T`$ suffices. With the inverse elliptic bound from the central theta note the large-ordinate majorant is again integrable independently of $`T`$. The normalized integrand thus tends under the integral to $`G(z)(2\log 2)z^{-r}/C_E`$, proving (4).

## 3. The mean at a rational pair

For $`u,v`$ primitive of nonzero determinant and $`M\ge1`$, let $`\sigma(u,v)`$ indicate that both directions are rationally split, including zero values. Then uniformly
```math
\begin{split}
 \sum_{m\le M} Q_m(u,v)
    ={}&M(\log2)c_T\,\sigma(u,v)\,J_T(u,v)\\
       &+ O_F\big(e^{O_F(T^{1/4})}M^{3/4}\|u\|^6\|v\|^6\big),\\
 J_T(u,v)={}&\prod_{\substack{p>T\\p\mid[u,v]}}
             \left(1+\frac{d_p([u]_p)}{p+1}\right).
 \end{split}                                                       \tag{7}
```
Only the split case uses $`J_T`$. If $`\max(\|u\|,\|v\|)\le e^{CT}`$ for fixed $`C`$, then
```math
J_T(u,v)=1+O_C(1/\log T)                              \tag{8}
```
uniformly since $`|[u,v]|\le e^{2CT}`$ has at most $`2CT/\log T`$ prime divisors above $`T`$ and $`|d_p|\le1`$.

For (7) use the argument of (4) of the central theta note. Here are all changes in that argument. With $`x=p^{-s}`$ and the characters $`\chi_u,\chi_v`$ there, the auxiliary local factor is
```math
H_p(s)=(1+B_p x)(1-\chi_u(p)x)(1-\chi_v(p)x)/(1-x)
```
where we set $`B_p=0`$ for $`p\le T`$. For $`p>T`$ outside the determinant and the nonzero quartic values, expansion of (1) gives $`B_p=\chi_u(p)+\chi_v(p)-1+O(p^{-1/2})`$. It is bounded at all primes off the determinant and $`O(p)`$ at primes of the determinant. Thus the coefficient absolute norm at $`3/4`$ satisfies the earlier bound with the additional factor $`\prod_{p\le T}(1+O(p^{-3/4}))\le\exp(O(T^{1/4}))`$. For split pairs the local main term at $`s=1`$ is $`1-p^{-1}`$ below the cutoff, and $`(1-p^{-2})(1+\mathbf1_{p\mid[u,v]}d_p([u]_p)/(p+1))`$ above. The hyperbola estimate and parity difference of (18) of [`finite-pairs.md`](finite-pairs.md) give (7).

## 4. A shell of logarithmic width one

Fix $`k\ge2`$. Use the finite witness masks $`f_\xi`$ from (1) of [`finite-kummer.md`](finite-kummer.md) with $`\mathcal S_k=\operatorname{Sel}_k(E/\mathbb Q)`$, $`\mathcal A_k`$ its rational Kummer image, $`e_\xi=|\{\xi,-\xi\}|`$, $`a_k=|\mathcal A_k|`$ and $`h_k=\#\mathrm{Ш}(E)[k]`$. All witness primes are fixed, eventually below $`T`$. Write $`r\ge1`$ for the free rank, $`d`$ for the torsion order, $`R_E`$ for the regulator of the full logarithmic canonical $`x`$-height, and $`v_r=\pi^{r/2}/\Gamma(1+r/2)`$. Define
```math
w_k(u,v)=\frac{a_k^2}{|\mathcal S_k|}
                 \sum_{\xi\in\mathcal S_k}
                 \frac{f_\xi(u)f_\xi(v)}{e_\xi^2}.
```
For $`0<\delta<1/64`$, set $`H(u,v)=\log\max(\|u\|,\|v\|)`$ and
```math
V_m=\sum_{\substack{u,v\ {\rm primitive},\ [u,v]\ne0\\
                   \delta\log m-1<H(u,v)\le\delta\log m}}
                         w_k(u,v)\,Q_m(u,v).
```
Then, unconditionally for this positive free rank,
```math
\boxed{\displaystyle
     \lim_{T\to\infty}\frac{1}{c_T T^r}
       \sum_{m\ge1}\frac{g((\log m)/T)}m V_m
      =(\log2) I_{r-1}\, r\delta^{r-1}v_r^2\frac{d^2}{R_E h_k}.}   \tag{9}
```
No asymptotic for an individual thin shell of the lattice is assumed.

Indeed, on dyadic blocks $`[M,2M)`$ apply partial summation with (7) at each pair. The size cut introduces at most two jumps of height $`O_g(1/M)`$ in a weight of variation $`O_g(1/M)`$. Summing errors and bounding column lengths by $`(2M)^\delta`$ costs
```math
e^{O_F(T^{1/4})} O_{E,k,g}(M^{-1/4+16\delta}).
```
The relevant $`M`$ are at least $`e^T/2`$, so the total error remains exponentially small after division by $`c_T\gg 1/\log T`$. The main term integrates against $`dx`$ instead of the discrete sum, with $`t=\log x`$ and weight $`g(t/T)\,dt`$. Since $`g,w_k\ge0`$, (8) gives relative error $`O(1/\log T)`$ on replacing $`J_T`$ by one.

Let $`N(h)`$ count the split pairs with determinant nonzero, $`H(u,v)\le h`$, and weights $`w_k`$. As in (6) of the central theta note, the full lattice count gives
```math
N(h)\sim B h^r,\qquad B=v_r^2 d^2/(R_E h_k).
```
In detail the accepted single-column count in a class up to sign is
$`\mathbf1_{\xi\in\mathcal A_k}(e_\xi/a_k)d v_r h^{r/2}/\sqrt{R_E}+o(h^{r/2})`$.
After squaring, the deleted proportional pairs have only $`O(h^{r/2})`$ mass, and the class ratio is $`1/h_k`$. The remaining integral is
```math
\begin{split}
  &\int_\mathbb R g(t/T)\big(N(\delta t)-N(\delta t-1)\big)\,dt\\
   &\qquad=\int_\mathbb R
          \big(g(t/T)-g((t+1/\delta)/T)\big) N(\delta t)\,dt\\
   &\qquad\sim -B\delta^{r-1} T^r\int x^r g'(x)\,dx
            =B r\delta^{r-1}T^r I_{r-1}.
 \end{split}
```
Here $`N(h)`$ is zero for $`h<0`$. The derivative approximation for the difference of test functions is uniform on a compact interval in $`t/T`$, and the full counting asymptotic suffices. This proves (9).

## 5. A translation variant

Fix $`A\in E(\mathbb Q)`$ with $`2A\ne O`$. In (1) one can replace the diagonal discrepancy by
```math
d_{p,A}(x,y)=
       \#\{P\in E(\mathbb F_p): x(P)=x,\ x(P-A)=y\}
                      -\mathbf1_{x=y\ne\infty}.                   \tag{10}
```
On the rational side omit the pairs lying on the image of the map $`P\mapsto(x(P),x(P-A))`$. Then (4) and (9) hold unchanged. In fact the full sum of (10) is $`n_p-p`$ and its entries are bounded by two. The indicated curve has a fixed integral bihomogeneous equation $`G_A`$ of bidegree $`(2,2)`$ by the two different degree-two pencils, as in [`incidence-pair.md`](incidence-pair.md). For a retained rational pair the changed entries occur only at divisors of the nonzero integer $`[u,v]G_A(u,v)`$, outside a fixed exceptional set eventually excluded. At primes of $`G_A`$ off the determinant the entries are $`O(1)`$, so the estimate on $`H_p`$ in §3 changes only by $`1+O(p^{-3/4})`$ factors there. To check the polynomial bound explicitly, for any fixed $`\epsilon>0`$ the combined extra cost at prime divisors of nonzero $`F(u),F(v),G_A(u,v)`$ off the determinant is $`O_{F,A,\epsilon}((\|u\|\|v\|)^\epsilon)`$. At primes of the determinant the cost is $`O(p^{1/4})`$ per prime, hence $`O_{F,\epsilon}(|[u,v]|^{1/4+\epsilon})`$ in total. This is more than sufficient for the exponent 6 of (7), since the characters have conductor $`O_F(\|u\|^4)`$ and $`O_F(\|v\|^4)`$. The product for split pairs is now over primes of $`[u,v]G_A(u,v)`$ with local multiplier $`1+d_{p,A}([u]_p,[v]_p)/(p+1)`$. Its uniform error is still $`O_A(1/\log T)`$ by the same size bound. Finally the extra excluded split pairs have cumulative count $`O_A(h^{r/2})`$ since the image has finite degree over the first column. This does not affect the shell argument.

## 6. The comparison that would be sufficient

Assuming elliptic RH, equality of the two ranks and finiteness of Sha, put $`b=\Omega_E\prod_p c_p(E)`$. For all sufficiently divisible $`k`$, (4) and (9) imply the following equivalence:
```math
\boxed{\displaystyle
  C_E\,\frac{d^2}{b R_E}=\#\mathrm{Ш}(E)
 \quad\Longleftrightarrow\quad
   \sum_{m\ge1}\frac{g((\log m)/T)}m
     \left(
          \frac{V_m}{c_T}
          -\frac{r!\,v_r^2\delta^{r-1} b}{2}\frac{A_m}{L_T}
     \right)=o(T^r).}                                            \tag{11}
```
Indeed $`h_k`$ then equals the full order of Sha. The right side uses only finite data at each $`T`$, with $`\#\mathrm{Ш}(E)`$ absent from the test. This is true with either discrepancy. The factor $`b`$ in (11) is specified by the desired comparison.

The arguments so far give no cancellation between the two sums in (11). In particular they show a sensitivity issue. On the rational side one can discard the discrepancy term in (1) or (10) entirely and obtain the same leading term (9). On the full projective side such deletion makes $`U_n=0`$ for every $`n>1`$. Thus the local point discrepancy is essential on that side, and pointwise estimates like (8) lose its entire contribution to (4). The actual discrepancy comes from the same curve that defines the nonsplit set in (1). A proof needs more than boundedness and coincidence support of that discrepancy.
