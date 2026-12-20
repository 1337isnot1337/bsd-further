# A rational lift of the modular-symbol moment

Let $`E/\mathbb Q`$ have conductor $`N`$, analytic rank $`r\ge1`$, and first nonzero coefficient $`C_E=L^{(r)}(E,1)/r!`$. Use the rational plus symbols $`S`$ and a fixed positive integer $`D`$ such that $`D S(x)\in\mathbb Z`$ as in [`symbols.md`](symbols.md). For a prime $`q\nmid 6N`$ write $`\ell(u)=\log |u|`$ on the rational $`q`$-units $`\mathbb Z_{(q)}^\times`$. All tensor products of these groups use the multiplicative group as a $`\mathbb Z`$-module.

The main lift uses just two rational functions per summand. It comes from the Mellin transform of the boundary modular symbol with a smooth cutoff. Each term has the prescribed residue in every slot. The appendix gives a second construction using one repeated factor and a rational sine product. Both constructions work in the same tensor group as the arithmetic lift of [`rational.md`](rational.md).

## 1. Two rational functions

Fix an even integer $`b\ge2`$. Set
```math
m=\max(2,\lfloor q^{1/(4(b+1))}\rfloor),\qquad
 \delta=1/m,\qquad c=(r-1)! .
```
For $`1\le a<q,\ 0\le k<q`$, let $`n=a+kq`$, and use the two positive rationals
```math
\begin{aligned}
   y_n&=\frac{n}{q+1},\\
   D_n&=q^2 c\,\frac{(y_n^b+\delta^b)(1+\delta^b y_n^b)}
                          {y_n^{b-2}},\qquad
   u_n=\frac{D_n+n}{D_n+1}.
 \end{aligned}                                                     \tag{1}
```
For example, $`b=2`$ uses $`D_n=q^2 c(y_n^2+\delta^2)(1+\delta^2 y_n^2)`$. Define
```math
\mathcal V_{q,b}
           =q\sum_{a=1}^{q-1}D S(a/q)\sum_{k=0}^{q-1}
                         u_{a+kq}\otimes y_{a+kq}^{\otimes(r-1)}
                 \in(\mathbb Z_{(q)}^\times)^{\otimes r}.
```
For $`r=1`$ the tensor summand is just $`u_n`$. Then
```math
\boxed{\begin{aligned}
 \operatorname{red}_q^{\otimes r}\mathcal V_{q,b}
        &=\sum_{a=1}^{q-1}D S(a/q)\,a^{\otimes r},\\
 \frac{1}{qD}\ell^{\otimes r}(\mathcal V_{q,b})
        &=\frac{C_E}{\Omega_E}
           +O_{E,r,b,\epsilon}\big(q^{-b/(4(b+1))+\epsilon}\big).
 \end{aligned}}                                                    \tag{2}
```
Thus $`b=2`$ gives an error $`O_{E,r,\epsilon}(q^{-1/6+\epsilon})`$. Larger fixed $`b`$ give exponents arbitrarily close to $`1/4`$.

**Exact denominators and reduction.** The denominator $`q+1`$ gives $`y_n\equiv a\bmod q`$, while $`D_n\in q^2\mathbb Z_{(q)}`$ gives $`u_n\equiv a\bmod q`$. Explicitly write
```math
\begin{aligned}
 A_n&=m^{2b}(q+1)^{b+2}n^{b-2},\\
 B_n&=q^2 c\big(m^b n^b+(q+1)^b\big)
                      \big(m^b(q+1)^b+n^b\big),\\
 u_n&=(B_n+nA_n)/(B_n+A_n).
 \end{aligned}
```
The numerator and denominator are prime to $`q`$ and $`O_{r,b}(q^{4b+3})`$ since $`m^b\ll_b q^{1/4}`$ and $`n<q^2`$. In particular all logarithmic heights are $`O_{r,b}(\log q)`$. The $`q`$ choices of $`k`$ and the external factor $`q`$ give $`q^2`$ copies of the same reduced tensor. This is one copy since the target is killed by $`q-1`$. No scalar denominator enters the finite calculation.

## 2. The real Mellin integral

Use
```math
\begin{aligned}
  P_\delta(x)&=\frac{x^b}{(x^b+\delta^b)(1+\delta^b x^b)},\quad
  g_\delta(x)=\frac{P_\delta(x)}{cx},\quad
  w_\delta(x)=g_\delta(x)\log^{r-1}x,\\
  F(s)&=\frac{\Gamma(s)\cos(\pi s/2)}{\Omega_E(2\pi)^s}
                                         L(E,1+s).
 \end{aligned}
```
In particular $`F(s)=(C_E/\Omega_E)s^{r-1}+O(s^r)`$ near zero. The completed modular $`L`$-function and the positive rank make $`F`$ entire. It and its fixed derivatives have polynomial growth on fixed vertical strips by Stirling's formula and the usual vertical strip estimates for the modular $`L`$-function.

Let $`a_n(f)`$ denote the Fourier coefficients of the normalized newform. We claim
```math
\frac1{\Omega_E}\sum_{n\ge1}\frac{a_n(f)}{n}
        \int_0^\infty w_\delta(x)\cos(2\pi n x)\,dx
               =\frac{C_E}{\Omega_E}+O_{E,r,b}(\delta^b).          \tag{3}
```
The notation on the left integrates each frequency separately. No pointwise convergence of an unsmoothed boundary Fourier series is assumed.

The Mellin transform of $`P_\delta`$ with exponent $`-s`$ is
```math
M_\delta(s)=\int_0^\infty P_\delta(x)x^{-s}\frac{dx}{x}
       =\frac{\pi(\delta^{-s}-\delta^s)}
                       {b(1-\delta^{2b})\sin(\pi s/b)}
                         \qquad (|\Re s|<b).
```
Use $`P_\delta(x)=((1+(\delta x)^b)^{-1}-(1+(x/\delta)^b)^{-1})/(1-\delta^{2b})`$, the beta integral, and continuation across zero. Mellin inversion on $`1/2<\sigma<1`$ and the cosine transform yield the left side of (3) as
```math
\frac1{2\pi i}\int_{(\sigma)}
                           M_\delta(s)\frac{F^{(r-1)}(s)}{c}\,ds.
```
For the interchange, truncate the integral over $`x`$ at $`R`$. For $`s=\sigma+it`$ the integrals of $`x^{s-1}\log^{r-1}x\cos(2\pi n x)`$ up to $`R`$ are
$`O_{\sigma,r}((1+|t|)n^{-\sigma}(1+\log n)^{r-1})`$
uniformly in $`R`$, by splitting at $`1/n`$ and integrating by parts above it. This suffices by the Hecke bound $`|a_n(f)|\le\tau(n)\sqrt n`$ and the exponential decay of $`M_\delta`$ in $`t`$.

Now split the two terms of $`M_\delta`$. Move the $`\delta^{-s}`$ term to $`\Re s=-b-1/2`$, and the $`-\delta^s`$ term to $`\Re s=b+1/2`$. The pole at zero from the first term gives $`F^{(r-1)}(0)/(c(1-\delta^{2b}))`$. The other crossed poles, at $`-b,b`$, contribute $`O_{E,r,b}(\delta^b)`$. The two new lines are $`O_{E,r,b}(\delta^{b+1/2})`$ by the strip bounds and exponential decay of the reciprocal sine. This proves (3).

## 3. Sampling the smooth kernel at rational cusps

Periodize by $`p_\delta(x)=\sum_{k\ge0} w_\delta(x+k)`$ for $`0<x\le1`$. Since $`w_\delta(0+)=0`$, this defines a continuous periodic function. Put $`L_\delta=1+|\log\delta|`$. On one period,
```math
\|p_\delta\|_2\ll_{b,r}\delta^{-1/2}L_\delta^r,\qquad
       \|p_\delta'\|_2\ll_{b,r}\delta^{-3/2}L_\delta^r .
```
Indeed on $`0<x<1`$ substitute $`x=\delta v`$ in the $`k=0`$ term. The function is bounded by a constant times
$`\delta^{-1} v^{b-1}(1+v^b)^{-1}(L_\delta+|\log v|)^{r-1}`$
and the derivative by the same expression times $`1/(\delta v)`$. Both profiles are square integrable for $`b\ge2`$. The $`k\ge1`$ terms sum absolutely to $`O_{b,r}(L_\delta^r)`$ by splitting at $`1/\delta`$, and their derivatives to $`O_{b,r}(1)`$ by the bound $`O_{b,r}(x^{-2}(1+\log x)^{r-1})`$ for $`x\ge1`$.

Cauchy–Schwarz and Parseval, splitting at $`1/\delta`$ and using the derivative above it, give
```math
\sum_{j\in\mathbb Z}|\widehat p_\delta(j)|
       \ll_{b,r}\delta^{-1} L_\delta^r,\qquad
 \sum_{|j|>q/2}|\widehat p_\delta(j)|
       \ll_{b,r}q^{-1/2}\delta^{-3/2} L_\delta^r .
```
The additive Fourier estimate in the proof of (1) of [`symbols.md`](symbols.md) says for $`1\le |j|\le q/2`$
```math
\frac1q\sum_{a=1}^{q-1} S(a/q)e^{2\pi i ja/q}
     =\frac{a_{|j|}(f)}{2\Omega_E |j|}
                          +O_{E,\epsilon}(q^{-1/4+\epsilon}).
```
The zero coefficient is zero by positive rank. For the omitted frequencies use $`\sup_a|S(a/q)|\ll_E\log q`$, and the boundedness of $`a_n(f)/n`$. Thus
```math
\frac1q\sum_{a=1}^{q-1} S(a/q)p_\delta(a/q)
           =\frac{C_E}{\Omega_E}
                +O_{E,r,b,\epsilon}\!\left(\delta^b+
                   q^{-1/4+\epsilon}\delta^{-1}
                  +q^{-1/2+\epsilon}\delta^{-3/2}\right).           \tag{4}
```
Here $`\widehat p_\delta(n)+\widehat p_\delta(-n)`$ is twice the cosine integral at $`n`$ from (3), which accounts for the factor 2. Small powers of $`q`$ absorb the logarithms. The chosen $`\delta`$ balances the first two errors. Truncating the sum defining $`p_\delta(a/q)`$ to $`0\le k<q`$ costs
$`O_{E,r,b}(\delta^{-b}q^{-b}\log^r q)`$
in (4), by the bound for $`w_\delta(x)`$ at $`x\ge q`$.

## 4. From a rational sample to ordinary logarithms

Write $`x=n/q,\ y=y_n`$. From (1),
```math
\frac n{D_n}=\frac{q+1}{q^2}g_\delta(y),\qquad
          \frac1{D_n}=\frac{g_\delta(y)}{q^2 y}.
```
Since $`0\le v-\log(1+v)\le v^2/2`$ for $`v\ge0`$,
```math
|q\log u_n-g_\delta(y)|
       \ll_{b,r}\frac1q\left(g_\delta(y)+\frac1{y^2+\delta^2}\right).
```
Here $`g_\delta(y)^2+g_\delta(y)/y\ll_{b,r}(y^2+\delta^2)^{-1}`$ uses $`b\ge2`$. The absolute logarithmic derivative $`|xg_\delta'(x)/g_\delta(x)|`$ is bounded in terms of $`b`$. Since $`\log(y/x)=O(1/q)`$, we get
```math
\big|q\log u_n\,\log^{r-1}y_n-w_\delta(n/q)\big|
          \ll_{b,r}\frac{\log^{r-1}q}{q}
                      \left(g_\delta(y_n)+\frac1{y_n^2+\delta^2}\right).
```
The sum of the parentheses over $`1\le n<q^2`$, divided by $`q`$, is $`O_{b,r}(\log q+\delta^{-1})`$, using $`g_\delta(y)\le1/(cy)`$ and the integral test on the second term. After multiplication by $`S(a/q)`$ the additional error in the average (4) is consequently
$`O_{E,b,r}(q^{-1}\log^r q(\log q+\delta^{-1}))`$.
This is smaller than the errors in (4), and proves (2).

The formula preserves the full reduced moment and has the same $`1/q`$ archimedean scaling as the relation-lattice tensor in [`rational.md`](rational.md), apart from the fixed denominator $`D`$. Its two rational functions are independent of the Fourier coefficients. The smooth weight is concentrated on scales between $`\delta`$ and $`1/\delta`$. This construction supplies no equality between the analytic and arithmetic rational tensors.

## Appendix. One repeated rational factor

We give an explicit rational function of a signed residue representative, using just $`N,r,q`$. The same function is used in every tensor slot. There is no approximation of the individual symbols, of $`C_E`$, or of the points of $`E`$. The construction interpolates the known real Mellin kernel and the finite residues. Its purpose is to put the analytic lift and the arithmetic lift of [`rational.md`](rational.md) in the same rational group.

### A1. Result

There are rational units $`R_q(a)`$ for $`a\in\mathbb F_q^\times`$ with $`R_q(-a)=-R_q(a)`$ and $`R_q(a)\equiv a\bmod q`$. Put
```math
\mathcal U_q=\sum_{a\in\mathbb F_q^\times}
                    D S(a/q)\, R_q(a)^{\otimes r}
               \in(\mathbb Z_{(q)}^\times)^{\otimes r}.
```
Then
```math
\boxed{\begin{aligned}
   \operatorname{red}_q^{\otimes r}\mathcal U_q
      &=\sum_{a\in\mathbb F_q^\times} D S(a/q)\,a^{\otimes r},\\
   \frac1{qD}\ell^{\otimes r}(\mathcal U_q)
      &=\frac{C_E}{\Omega_E}+O_{E,r,\epsilon}(q^{-1/4+\epsilon}),\\
   \ell(R_q(b))&=\log b+
          O_{N,r}\big(q^{-1/2}\log^2 q\big)
             \qquad (1\le b\le q^{1/4}).
 \end{aligned}}                                                     \tag{A1}
```
The tensor before real evaluation has integral coefficients. In particular the reduction uses the full group of order $`q-1`$, even when this order meets $`D`$, $`r!`$, or the rational denominators of real approximation coefficients. We never divide in that group.

### A2. A rational version of the sine ratio

For $`1\le a<q`$, set
```math
\mathfrak s_q(a)=a\prod_{k=1}^{(q-1)/2}
              \frac{k^2 q^2-a^2}{k^2 q^2-1}.
```
It is positive and its denominator divides $`\prod_{k=1}^{(q-1)/2}(k^2q^2-1)`$, prime to $`q`$. Its reduction is $`a^{\,1+2(q-1)/2}=a`$. The exponent is the reason for the particular truncation. Euler's product for sine gives the uniform estimate
```math
\log \mathfrak s_q(a)=\log\left|\frac{\sin(\pi a/q)}{\sin(\pi/q)}\right|
                         + O(1/q).
```
Indeed the omitted logarithms are bounded in total by a constant times $`\sum_{k>(q-1)/2} k^{-2}`$. Thus the rational ratio $`\mathfrak s_q([ja]_q)/\mathfrak s_q([j]_q)`$, with least positive representatives, reduces to $`a`$ and has ordinary log within $`O(1/q)`$ of the $`j`$-th embedding log of $`(1-\zeta_q^a)/(1-\zeta_q)`$. This is an exact finite realization of each separate embedding used in [`cyclotomic.md`](cyclotomic.md).

For $`1\le s\le(q-1)/2`$, either of
```math
z=\mathfrak s_q(s)\qquad\text{or}\qquad z=s             \tag{A2}
```
works below. The former retains the sine ratio and the latter keeps all numerators and denominators of much smaller size. In both cases $`z\asymp s,\ z\equiv s\bmod q`$, and for $`s\le q^{1/4}`$,
$`\log z=\log s+O(q^{-1})`$. We take $`z=s`$ as the default.

### A3. Interpolation with a common unit in all slots

Define
```math
Q=\frac{\sqrt N}{2\pi},\qquad
 W_r(y)=\frac1{r!}\int_y^\infty e^{-u}\log^r(u/y)\,du,\qquad
 K(x)=4\sum_{m\ge1} W_r(m/Q)\cos(2\pi mx).
```
The positive kernel to approximate is
```math
V(x)=\exp\!\left(\big(1+K(0)+K(x)\big)^{1/r}\right).
```
The summands of $`K(0)`$ are nonnegative, so the quantity under the root is at least 1. Adding the constant $`1+K(0)`$ has no effect on the final modular-symbol sum because $`\sum_{a\ne0}S(a/q)=0`$. This holds by the Hecke relation and $`L(E,1)=0`$.

Write the least signed representative of $`a`$ as $`\delta s`$, with $`\delta=\pm1,\ 1\le s\le(q-1)/2`$. Put
```math
L=\min(q-1,\lceil\log_2 q\rceil^2),\qquad
       x_s=\frac{qs}{q^2+1},\qquad
       t_z=\left(\frac{q^2+1}{q^2+1+qz^2}\right)^L .
```
The point $`x_s`$ has denominator prime to $`q`$ and $`|x_s-s/q|\le 1/(2q^2)`$. For $`q>r`$ let $`V_q`$ be the rational polynomial in §A4. Its values at $`x_s`$ are integral at $`q`$, positive, and for each $`A>0`$
```math
\sup_{0\le x\le1}|V_q(x)-V(x)|
                           \ll_{A,N,r} q^{-A}.                     \tag{A3}
```
Set
```math
R_q(a)=\delta\big(t_z z+(1-t_z)V_q(x_s)\big).         \tag{A4}
```
For the finitely many $`q\le r`$ just put $`R_q(a)=\delta z`$.

The interpolation in (A4) preserves the finite residue exactly since $`t_z\equiv1\bmod q`$. At the real place it is a convex combination. At small $`s\le q^{1/4}`$, one has $`1-t_z\ll L z^2/q\ll Lq^{-1/2}`$, proving the last line of (A1). At $`s\ge\sqrt q`$, one has $`t_z\le(1+c)^{-L}`$ for an absolute $`c>0`$. Since $`V`$ is smooth and bounded away from zero on the interval, (A3) then gives
```math
\ell(R_q(a))^r=1+K(0)+K(a/q)+O_{N,r}(q^{-2}).
```
Here $`K`$ is even and periodic. On the entire grid $`|\ell(R_q(a))|\ll_{N,r}\log q`$. The exceptional range $`s<\sqrt q`$ contains $`O(\sqrt q)`$ points. Since $`|S(a/q)|\ll_E\log q`$, we obtain
```math
\frac{1}{qD}\ell^{\otimes r}(\mathcal U_q)
    =\frac1q\sum_{a\ne0}S(a/q)K(a/q)
                  +O_{E,r}(q^{-1/2}\log^{r+1}q).
```
The additive Fourier estimate and Mellin inversion in (1) of [`symbols.md`](symbols.md) prove the middle line of (A1).

### A4. Explicit rational polynomial and denominators

Here are finite formulas for (A3). They use convergent series and exact integrals of polynomials. The choice of truncation is conservative. For $`q>r`$ take $`d`$ to be the largest even integer at most $`\min(L^3,(q-2)/(r+1))`$, allowing $`d=0`$. Eventually $`d`$ is $`L^3`$ up to an error of 1. Set
```math
\begin{aligned}
  E_d(y)&=\sum_{j=0}^d y^j/j!,
 & C_d(y)&=\sum_{j=0}^d(-1)^j y^{2j}/(2j)!,\\
  A_d(y)&=\sum_{j=0}^d(-1)^j y^{2j+1}/(2j+1),
 & \pi_d&=4(A_d(1/2)+A_d(1/3)),\\
  \eta_d&=\frac1N\sum_{j=0}^d \binom{2j}{j}
                                \left(\frac{N-1}{4N}\right)^j ,
 & t_m&=2\pi_d m\eta_d,\\
  G_d(v)&=\sum_{j=1}^d
              \frac{(1-1/L)^j-(1-v/L)^j}{j}.
 \end{aligned}
```
The arctangent addition formula gives $`\pi_d\to\pi`$ and the binomial series gives $`\eta_d\to N^{-1/2}`$. Make the following polynomial substitutions,
```math
\begin{aligned}
   \widetilde W_m&=\frac{t_m}{r!}
             \int_1^L E_d(-t_m v)G_d(v)^r\,dv,\\
   \widetilde K(x)&=4\sum_{m=1}^L\widetilde W_m C_d(2\pi_d m x),\\
   B&=2^{\lceil\log_2(2+8N^{r+1})\rceil},\\
   G(x)&= B\sum_{j=0}^d\binom{1/r}{j}
         \left(\frac{1+\widetilde K(0)+\widetilde K(x)}{B^r}-1\right)^j,
       \qquad V_q(x)= E_d(G(x)).
 \end{aligned}
```
For every real argument $`E_d`$ is positive since its degree is even, by Taylor's remainder for negative arguments and the signs for nonnegative ones.

**Error.** The formula for $`W_r(y)`$ after $`u=yv`$ is
```math
\frac y{r!}\int_1^\infty e^{-yv}\log^r v\,dv .
```
The cutoffs at $`m,v\le L`$ cost $`O_{N,r}(e^{-c_N L})`$ in the kernel for a constant $`c_N>0`$. For example $`W_r(y)\le e^{-y}y^{-r}`$ follows by $`\log(u/y)\le (u-y)/y`$. The errors in $`\pi_d,\eta_d`$ are exponentially small in $`d`$ for fixed $`N`$. On $`[1,L]`$ the logarithm error in $`G_d(v)`$ is bounded by $`2L e^{-d/L}`$ by the logarithm series. On the required ranges the exponential argument is nonpositive of size $`O_N(L^2)`$, and the cosine argument has size $`O(L)`$. The Taylor remainders are bounded by $`(C_N L^2)^{d+1}/(d+1)!`$ and $`(C L)^{2d+1}/(2d+1)!`$ respectively. These errors, including fixed polynomial factors in $`L`$ in summation, are $`O_{A,N,r}(q^{-A})`$ for every $`A`$.

Finally $`K(0)\le 4N^{r+1}`$ by the bound for $`W_r`$ and a geometric series. Hence eventually the argument of the binomial series is in $`[-1+1/(2B^r),0]`$. Its discarded tail is exponentially small in $`d`$ for fixed $`N,r`$. The last exponential has bounded argument and the same accuracy. This proves (A3).

**Denominators.** The following integers bound denominators by divisibility. They need not be minimal.
```math
\begin{aligned}
 P&=6^{2d+1}(2d+1)!,\qquad T=P N(4N)^d,\qquad J=L^d d!,\\
 D_W&=T^{d+1}d!\,r!\,J^r((r+1)d+1)!,\\
 D_K&=D_W\big(P(q^2+1)\big)^{2d}(2d)!,\\
 D_G&=(r B^r D_K)^d d!,\qquad D_V=D_G^d d!.
 \end{aligned}
```
In fact $`P,T,J`$ clear $`\pi_d,t_m,G_d`$, respectively. The integrated polynomial has degree at most $`(r+1)d`$ before integration, so $`D_W`$ clears every $`\widetilde W_m`$. Then $`D_K`$ clears both $`\widetilde K(0)`$ and $`\widetilde K(x_s)`$, and the last two integers clear $`G(x_s)`$ and $`V_q(x_s)`$. All are prime to $`q`$ by the cutoffs, $`q>r`$ and $`q\nmid6N`$. For $`z=u/v`$ in (A2) with integers $`u,v>0`$ and $`q\nmid uv`$, a denominator in (A4) divides
```math
vD_V\big((q^2+1)v^2+qu^2\big)^L.
```
This is again prime to $`q`$. For the smaller choice $`z=s`$, the displayed bounds give logarithmic height $`O_{N,r}((\log q)^{24}\log\log q)`$, since the absolute real size is $`O_{N,r}(q)`$. No denominator bound here is a small practical complexity claim.

### A5. Scope

The original relation-lattice tensor in [`rational.md`](rational.md) and $`\mathcal U_q`$ can now both be reduced as tensors of rational $`q`$-units and contracted by the ordinary archimedean logarithm. There is no assertion that the two rational tensors agree. For example the finite residue property and the small-$`b`$ estimate also hold if $`K`$ is replaced by zero, giving zero in place of the leading term. A proof would still have to compare the specific Mellin kernel with the arithmetic determinant, beyond these local properties.
