# Translation incidence and the square root of the elliptic factor

Work, following [`squarefree-theta.md`](squarefree-theta.md) and [`finite-kummer.md`](finite-kummer.md). We keep the pairs lying **on** the translation correspondence. The local weight there uses the square root of the number of points divided by the prime. With this choice the pair sums on and off the correspondence have matching powers of the logarithmic scale in every positive rank. Their constants enter a norm comparison in §5. That comparison remains open.

## 1. A single test on all primitive pairs

Use $`E/\mathbb Q`$, its minimal quartic $`F`$, $`x:E\to\mathbb P^1`$, $`d,R_E`$ and the local notation of the squarefree note. Fix a positive free rank $`r`$, an integer $`k\ge2`$ and $`A\in kE(\mathbb Q)`$ of infinite order. Let $`G_A=0`$ be the image of
```math
P\longmapsto (x(P),x(P-A)).
```
The two degree-two involutions are distinct, so this is a closed embedding of bidegree $`(2,2)`$ as in §1 of [`incidence-pair.md`](incidence-pair.md). It remains so outside finitely many primes. Use a fixed integral equation.

Let $`T\to\infty`$, $`Y=T^2`$, and $`X=\exp(\delta T)`$ with $`0<\delta<1/64`$. At $`p>Y`$ put $`n_p=\#E(\mathbb F_p)`$ and
```math
\begin{split}
    w_p&=(p+1)\sqrt{n_p/p}-p,\\
    K_p(x,y)&=\frac1{N_p}\sum_{z\in\mathcal N_p}a_z(x)a_z(y)
                         +(w_p-1)\mathbf1_{G_A(x,y)=0\bmod p}.
 \end{split}                                                       \tag{1}
```
Here $`a_z(x)=1-(p+1)\mathbf1_{z=x}`$, and $`\mathcal N_p`$ is the set of directions with no point above them, of size $`N_p=p/2+O(\sqrt p)`$. Take the product $`K_n`$ over squarefree $`n`$ supported on $`p>Y`$, zero otherwise, with $`K_1=1`$. For every primitive pair with nonzero determinant define
```math
Q_m(u,v)=\sum_{nj=m}(-1)^{j-1}K_n([u]_n,[v]_n).
```
On the correspondence the primitive columns necessarily have rational lifts by the embedding. Thus for **every** such pair the Dirichlet series of $`K_n`$ is the very same product
```math
D_Y(s)=\prod_{p>Y}(1+w_p p^{-s}).              \tag{2}
```
At a rationally split pair off the correspondence the weights at primes not dividing $`G_A(u,v)`$ are exactly one. This distinction does not require an explicit rational splitting test in (1).

## 2. The central factor in (2)

Use $`S_2(s)`$ for the symmetric-square function in unitary normalization, whose first logarithmic coefficient at a good prime is $`a_p^2/p-1`$, with $`a_p=p+1-n_p`$ here denoting the elliptic trace. We use holomorphy and nonvanishing of $`S_2`$ near one as in §2 of [`twists.md`](twists.md). Suppose elliptic RH and write $`r`$ also for the analytic rank, thus assuming equality of ranks where both uses occur. Take the branches of all powers from the positive real axis. In $`\Re s>1`$ one has by continuation
```math
\begin{split}
     D_Y(s)={}&
       \frac{\zeta^{>Y}(s)}{\zeta^{>Y}(2s)}
         L^{>Y}(E,s)^{-1/2}
         \left(\frac{\zeta^{>Y}(s)}{\zeta^{>Y}(2s-1)}\right)^{3/8}
         \left(\frac{S_2^{>Y}(2s-1)}{S_2^{>Y}(s)}\right)^{1/8}
          H_Y(s).
 \end{split}                                                       \tag{3}
```
The product $`H_Y`$ converges absolutely and uniformly on $`\Re s\ge1`$, with each factor equal to one at 1.

Indeed
```math
w_p=1-\frac{a_p}2+\frac12-\frac{a_p^2}{8p}
                                      +O(p^{-1/2}).
```
With $`x=p^{-s}`$, subtract $`\log(1+x)`$ and $`\tfrac12\log(1-a_px+px^2)`$ from $`\log(1+w_p x)`$. The result is
```math
\left(\frac12-\frac{a_p^2}{8p}\right)(x-px^2)+O(p^{-3/2}).
```
This uses the quadratic term $`-a_p^2x^2/8`$ of the first logarithm and holds uniformly on the stated closed half-plane. The coefficient is $`3/8-(a_p^2/p-1)/8`$, just the first log terms of the two fractional ratios. Their higher terms have size $`O(p^{-2})`$. At $`s=1`$, $`(1+w_p/p)/(1+1/p)=\sqrt{n_p/p}`$ exactly, and both ratios are locally one. This proves (3) first in absolute convergence and then by the zero-free half-plane assumption.

## 3. Uniform summation on the correspondence

Use a smooth $`g\ge0`$, not identically zero, supported in $`(1,2)`$ and satisfying
$`\|g^{(j)}\|_\infty\le C^{j+1}(j!)^{3/2}`$. Products of bumps $`e^{-1/x^2}\mathbf1_{x>0}`$ at the ends of a smaller interval work by Cauchy on disks of radius $`x/8`$. Write
```math
G(z)=\int g(t)e^{zt}dt,\quad I_\alpha=\int g(t)t^\alpha\,dt,
   \quad c_Y=\prod_{p\le Y}(1-p^{-1})\prod_{p>Y}(1-p^{-2}),
   \quad L_Y=\prod_{p\le Y}L_p(E,1).
```
On $`\Re z=1`$ one has $`|G(z)|\ll e^{-c|\Im z|^{2/3}}`$ by integration by parts with $`j`$ a small constant times $`|\Im z|^{2/3}`$.

In addition to the analytic assumptions of §2 take the elliptic prime estimate
```math
\sum_{p\le X}a_p\log p/\sqrt p\ll_E
                                  \sqrt X\log^2(2X)
```
as in §5 of [`split-sign.md`](split-sign.md). Then for every retained pair on the correspondence,
```math
\boxed{\displaystyle
 \lim_{T\to\infty}
  \frac{\sum_m m^{-1}g((\log m)/T)Q_m(u,v)}
       {c_Y\sqrt{L_Y}\,T^{1+r/2}}
   =\frac{(\log2)\,2^{3/8} I_{r/2}}
                           {\sqrt{C_E}\,\Gamma(1+r/2)}.}           \tag{4}
```
In fact the sum on the left is independent of the pair. Use the Mellin integral of §2 of the squarefree note with $`s=1+z/T`$, replacing its product (5) by (3). As there, the factor from (3) of that note is $`(1-2^{1-s})\zeta(s)`$. The shift to $`\Re z=1`$ is justified at each fixed $`T`$. The symmetric-square products and their reciprocals are bounded on the closed strip of this shift for that $`T`$ by absolute Euler comparison with powers of zeta, and the inverse elliptic bound in §3 of [`central-theta.md`](central-theta.md) applies.

For uniformity write $`z=1+i\tau`$. Delete the primes at most $`Y`$ in (3) and divide the deleted-prime corrections by their values at $`s=1`$, namely $`c_Y\zeta(2)`$ for the first zeta quotient, $`\sqrt{L_Y}`$ for the elliptic term, and one for the last two ratios. The logarithm of the combined normalized correction is
```math
\ll_E
       \min\left\{\frac{(1+|\tau|)\log^4(2T)}T,\,
                                     \frac{T}{\log(2T)}\right\}.   \tag{5}
```
For the second bound use Hasse and the absolute sum of $`p^{-1/2}`$ up to $`T^2`$. For the first, apart from the elliptic first powers, all logarithms have derivatives bounded in sum by $`O_E(\log^2(2Y))`$ on this half-plane. For the elliptic first powers write $`w=z/T`$. Partial summation from the assumed prime estimate gives $`\sum_{p\le x}a_p/p=O_E(\log^2(2x))`$. Sum against $`p^{-w}-1`$, of size at most $`|w|\log p`$ with derivative in the real prime variable bounded by $`|w|/p`$. This costs $`O_E(|w|\log^3(2Y))`$, also for large imaginary parts. This proves (5). Taking the first bound to power $`2/3`$ and the second to power $`1/3`$ shows the right side is $`o(1)(1+|\tau|)^{2/3}`$ uniformly. Thus the deleted factors are absorbed by the Gevrey decay.

Locally near one the undeleted symmetric-square quotient tends to one and the second zeta quotient tends to two. The undeleted first quotient contributes $`1/((s-1)\zeta(2))`$ to leading order. The inverse elliptic square root contributes $`C_E^{-1/2}(s-1)^{-r/2}`$. All these estimates also give bounds of the respective orders in a fixed sufficiently small half-disk. Outside that half-disk, $`|\tau|\gg T`$ on the final line. Absolute bounds on $`1/\zeta(2s-1)`$ and the two symmetric-square functions and inverses cost powers of $`T`$, while the elliptic reciprocal costs at most $`\exp(O_E(\log^2(3+|\tau|)))`$ as in the central theta note. Together with (5) these bounds give an integrable majorant after normalization. The limiting integral follows from
```math
\frac1{2\pi i}\int_{(1)}G(z) z^{-1-r/2}\,dz
                                     =I_{r/2}/\Gamma(1+r/2),
```
by the Laplace transform of $`t^{r/2}\mathbf1_{t>0}`$, proving (4).

## 4. Summation off the correspondence

For $`[u,v]G_A(u,v)\ne0`$ and $`M\ge1`$,
```math
\begin{split}
 \sum_{m\le M}Q_m(u,v)
   ={}&(\log2)c_Y M\,\mathbf1_{\rm both\ split}
           \prod_{\substack{p>Y\\p\mid G_A(u,v)}}
                               \sqrt{n_p/p}\\
     &+O_{E,A}\left(e^{O_{E,A}(\sqrt T)}
                           M^{3/4}\|u\|^6\|v\|^6\right).
 \end{split}                                                       \tag{6}
```
This uses no analytic hypotheses. In (7) of the squarefree note replace the small prime bound by $`\exp(O(Y^{1/4}))`$. At primes of $`G_A`$ but not of the determinant the kernel now costs $`O(\sqrt p)`$. The absolute local norm of the auxiliary factor at $`3/4`$ is $`1+O(p^{-1/4})`$, still costing $`O_\epsilon(|G_A(u,v)|^\epsilon)`$ over these primes. At primes of the determinant the previous $`O(p)`$ bound for the entries suffices. All other estimates in that proof are unchanged. At split pairs on a prime of $`G_A`$ the relative local factor is $`(1+w_p/p)/(1+1/p)`$, giving (6). In the range $`\|u\|,\|v\|\le X`$ this product is $`1+O_{E,A}(1/\log T)`$ uniformly. Indeed there are at most $`O_{E,A}(T/\log T)`$ prime factors of $`G_A(u,v)`$ above $`Y`$, each contributing $`O(1/T)`$ to its logarithm.

Using partial summation and summing the errors of (6) over both column balls costs
```math
O_{E,A,g}\big(\exp((-1/4+16\delta)T+O_{E,A}(\sqrt T))\big)
```
for the weight $`g((\log m)/T)/m`$, hence is exponentially small. This remains so after any bounded masks that are fixed with the curve and $`k`$.

## 5. A norm comparison using only translation and finite masks

Let $`\xi\in\mathcal S_k=\operatorname{Sel}_k(E/\mathbb Q)`$, $`f_\xi`$ the fixed masks of [`finite-kummer.md`](finite-kummer.md), $`\mathcal A_k`$ the rational Kummer image, $`e_\xi=|\{\xi,-\xi\}|`$, $`a_k=|\mathcal A_k|`$, and $`h_k=\#\mathrm{Ш}(E)[k]`$. Set $`V=v_r\delta^{r/2}`$ and
```math
Z_T(u,v)=\sum_m \frac{g((\log m)/T)}m Q_m(u,v).
```
All sums below run over integral primitive $`u,v`$ of length at most $`X`$, with nonzero determinant. Define the two real vectors
```math
\begin{split}
  J_\xi(T)&=\frac{(a_k/e_\xi)^2}
             {(\log2)c_Y I_0 T^{r+1}V^2}
        \sum_{G_A(u,v)\ne0} f_\xi(u)f_\xi(v) Z_T(u,v),\\
  H_\xi(T)&=\frac{a_k}{4e_\xi}
        \frac{\Gamma(1+r/2)}
            {(\log2)c_Y\sqrt{L_Y}\,2^{3/8}I_{r/2}T^{r+1} V}
        \sum_{G_A(u,v)=0} f_\xi(u)f_\xi(v) Z_T(u,v).
 \end{split}
```
With the hypotheses specified separately for (6) and (4), respectively,
```math
\boxed{\displaystyle
      J_\xi(T)\longrightarrow\mathbf1_{\xi\in\mathcal A_k}\frac{d^2}{R_E},
        \qquad
      H_\xi(T)\longrightarrow\mathbf1_{\xi\in\mathcal A_k}
                                  \frac{d}{\sqrt{R_E C_E}}.}       \tag{7}
```
For $`J`$, each accepted sign class has signed split-column count $`\sim(e_\xi/a_k)V T^{r/2}d/\sqrt{R_E}`$. This is the same lattice ball estimate as §4 of the squarefree note. Proportional and incidence pairs cost only $`O(T^{r/2})`$ in the square of that count. Equation (6) proves the first limit.

On the incidence curve, each rational $`P`$ gives one ordered pair of directions and hence four signed pairs of columns, with no division by the sign of $`P`$ since this map is an embedding. Proportionality requires $`2P=A`$ and costs only finitely many points. Both masks accept exactly when $`\kappa_k(P)=\pm\xi`$, since $`A\in kE(\mathbb Q)`$. The two length constraints have the same leading lattice volume as the first one alone. Indeed height comparison gives the intersection of two balls for the canonical norm, with radii $`\sqrt{\delta T+O(1)}`$ and centers a fixed displacement apart. Thus the count for accepted $`\xi`$ is $`\sim 4(e_\xi/a_k)V T^{r/2}d/\sqrt{R_E}`$. A class outside $`\mathcal A_k`$ has zero such points. Now apply (4) to get the second limit.

Write $`\mathbb E_\xi`$ for the uniform probability mean on $`\mathcal S_k`$. With finite Sha, for every sufficiently divisible $`k`$, the strong formula is equivalent to
```math
\boxed{\displaystyle
    \lim_{T\to\infty}\left[
        (\mathbb E_\xi J_\xi(T))^2
                        - b\,\mathbb E_\xi H_\xi(T)^2\right]=0,
             \qquad b=\Omega_E\prod_p c_p(E).}                    \tag{8}
```
Indeed the respective limits of the two nonnegative terms are
$`d^4/(R_E^2h_k^2)`$ and $`b d^2/(R_E C_E h_k)`$.
One can use the mean square of the finite Fourier transform of $`H`$ with matching normalization, by Parseval. That equality alone does not compare it to the mean of $`J`$.

The common weight (1) separates the two rates of summation without using $`C_E`$ as input. It uses the square root of the local point density by design. The sums in (7) are taken on disjoint sets, and the geometric coincidence condition that distinguishes them survives every prime on one set and only finitely many primes on the other. The estimates so far provide no reason that the two limits should obey (8).

## 6. Larger deleted range and variation of the exponent

For fixed $`D\ge2`$ take $`Y=T^D`$, choose $`1/2<\sigma<1`$ with $`D(1-\sigma)<1`$, and take $`0<\delta<(1-\sigma)/16`$. In $`g`$ use a derivative exponent $`1/\theta`$ with $`D/(D+2)<\theta<1`$, so the transform decays as $`\exp(-c|\tau|^\theta)`$. The bumps with $`e^{-1/x^{\theta/(1-\theta)}}`$ work by the same Cauchy estimate, reducing the relative disk radius as necessary. Then §§1–5 hold with these parameters, changing the error $`e^{O(\sqrt T)}M^{3/4}`$ of (6) to
```math
\exp(O(T^{D(1-\sigma)}))\, M^\sigma
```
and the uniform split product error to $`O_{E,A,D}(T^{1-D/2}/\log T)`$. In particular $`D=4,\sigma=7/8,\theta=5/6,\delta<1/128`$ give an error $`o(1/T)`$ in that product.

Indeed on the arithmetic side the auxiliary local norms at ordinary primes differ from one by $`O(p^{-\sigma-1/2}+p^{-2\sigma})`$. The omitted primes cost the stated exponential. Primes of the incidence equation off the determinant cost $`1+O(p^{1/2-\sigma})`$, and primes of the determinant cost $`O(p^{1-\sigma})`$. The same divisor estimate and hyperbola bound apply. The split product error follows by counting prime divisors again. On the analytic side (5) now has second entry $`T^{D/2}/\log T`$, with an implied constant depending on $`D`$. Interpolating with exponents $`\theta,1-\theta`$ gives $`o(1)(1+|\tau|)^\theta`$, as needed. The initial choice $`D=2,\sigma=3/4,\theta=2/3`$ is a special case.

For fixed real $`\alpha\ge0`$, change $`w_p`$ in (1) to
```math
w_p(\alpha)=(p+1)(n_p/p)^\alpha-p .
```
Equation (3) becomes
```math
D_{Y,\alpha}(s)=
       \frac{\zeta^{>Y}(s)}{\zeta^{>Y}(2s)}
        L^{>Y}(E,s)^{-\alpha}
       \left(\frac{\zeta^{>Y}(s)}{\zeta^{>Y}(2s-1)}\right)^{\alpha(\alpha+1)/2}
       \left(\frac{S_2^{>Y}(s)}{S_2^{>Y}(2s-1)}\right)^{\alpha(\alpha-1)/2}
                             H_{Y,\alpha}(s).
```
In fact after subtracting the ordinary squarefree logarithm and the inverse elliptic logarithm with exponent $`\alpha`$, the remaining terms through second order are
```math
\left(\alpha+\frac{\alpha(\alpha-1)}2\frac{a_p^2}{p}\right)
                              (x-px^2)+O_\alpha(p^{-3/2})
                     \qquad(x=p^{-s}).
```
All local quotients remaining in $`H`$ are one at 1. Thus the same proof gives on incidence
```math
\frac{\sum_m m^{-1}g((\log m)/T)Q_{m,\alpha}(u,v)}
             {c_Y L_Y^\alpha T^{1+\alpha r}}
           \longrightarrow
      \frac{(\log2)2^{\alpha(\alpha+1)/2} I_{\alpha r}}
                       { C_E^\alpha\Gamma(1+\alpha r)} .         \tag{9}
```
All bounds are uniform on compact $`\alpha`$-intervals in $`[0,\infty)`$ for sufficiently large $`T`$. Off incidence the main term of the pair average is unchanged since the split Euler correction has merely been raised from power $`1/2`$ to power $`\alpha`$. Thus after division by the small-prime factors the incidence count grows as $`T^{1+(\alpha+1/2)r}`$, and the count off incidence as $`T^{1+r}`$. The matching exponent $`1/2`$ is unique in this family for positive rank.
