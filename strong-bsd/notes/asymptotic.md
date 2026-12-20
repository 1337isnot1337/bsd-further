# Leading coefficients from prime sums and a finite Selmer criterion

This is a derivation conditional on the December rank, elliptic RH and finiteness results. It reduces the missing equality to two inequalities involving finite sums. I have no proof of those inequalities in general.

Use the pinned sources listed below for an elliptic curve $`E/\mathbb Q`$. Write
```math
r=\operatorname{rank} E(\mathbb Q),\quad c=L^{(r)}(E,1)/r!,\quad
 a=\log(2\pi/\sqrt N)+\gamma,\quad \kappa=e^{\gamma-3/2}.
```
Here $`\gamma`$ is Euler's constant and $`N`$ is the conductor. The positive real Euler product for $`s>3/2`$, continuity and elliptic RH give $`L(E,1+s)>0`$ for real $`s>0`$, so $`c>0`$.

## 1. An exact identity with a signed error

Let $`A(p^j)`$ be the trace of the $`j`$-th power of Frobenius at good primes and $`a_p^j`$ at bad primes. Use all finite Euler factors. Set $`y=j\log p`$, $`w(v)=(1-v)_+^2`$ for $`v\ge0`$, and
```math
F(t)=-\sum_{p,j}\frac{A(p^j)\log p}{p^j}(t-y)_+,\qquad
 W(T)=\sum_{p,j}\frac{A(p^j)}{jp^j}w(y/T).
```
The December explicit formula, retaining the noncentral terms, gives
```math
F(t)=\tfrac r2t^2+at+G(t)-D(t),\quad
 G(t)=2\sum_{u>0}\frac{1-\cos ut}{u^2},\qquad
 D(t)=\sum_{m\ge1}\frac{1-e^{-mt}}{m^2}.
```
Here $`1\pm iu`$ run over the noncentral zero pairs of the completed function with multiplicity. Both series are uniformly bounded by absolute convergence. In particular, the linear coefficient is fixed by the completion factor.

For every $`T>0`$ define
```math
Q(T)=W(T)-2a/T+2\int_T^\infty D(t)\,dt/t^3,\qquad
 \Delta(T)=2\int_T^\infty G(t)\,dt/t^3.
```
Then
```math
\boxed{Q(T)+r\log(\kappa T)=\log c+\Delta(T)}. \tag{1}
```
In particular the left side decreases to $`\log c`$. Moreover
```math
\left|\Delta(T)-\frac{2}{T^2}\sum_{u>0}u^{-2}\right|
 \le\frac8{T^3}\sum_{u>0}u^{-3}. \tag{2}
```

**Proof.** Integration of each triangle gives $`W(T)=-2\int_0^T F(t)\,dt/t^3`$. Thus $`W(T)+r\log T-2a/T`$ has derivative $`-2(G(T)-D(T))/T^3`$ and a finite limit $`b`$ at infinity. For real $`s>1/2`$, termwise Laplace transformation gives
```math
\log L(E,1+s)=\tfrac{s^3}{2}\int_0^\infty e^{-sT}T^2 W(T)\,dT.
```
The right side is real analytic for $`s>0`$ by the logarithmic growth just proved. Positivity extends the identity to this whole interval. As $`s\downarrow0`$, substitute $`x=sT`$ and use $`W(T)=-r\log T+b+O_E(T^{-1})`$ for $`T\ge1`$. The omitted range $`0<T<1`$ contributes $`O_E(s^3)`$ even with the logarithm. The density $`e^{-x}x^2/2`$ has logarithmic mean $`\Gamma'(3)/\Gamma(3)=3/2-\gamma`$. Hence $`\log c=b+r\log\kappa`$. Integrating the derivative from $`T`$ to infinity proves (1). Integrating $`\cos(ut)/t^3`$ by parts once bounds its tail by $`2/(uT^3)`$, proving (2).

A two-sided bound uses only the triangular sum up to $`T`$ and the elementary completion corrections. Let
```math
J(T)=T^{-3}\int_0^T G(t)\,dt
 =\sum_{u>0}\frac{2}{(uT)^2}\left(1-\frac{\sin(uT)}{uT}\right).
```
If $`J(T)<19/60`$, then every $`uT>1`$, since for $`0<x\le1`$ the alternating series gives $`2(1-\sin x/x)/x^2\ge 19/60`$. For $`x\ge1`$, $`\sin x/x\le\sin 1`$ by monotonicity up to $`\pi`$ and the bound $`1/\pi`$ thereafter. Consequently
```math
0\le\Delta(T)\le 4T^{-2}\sum_{u>0}u^{-2}
 \le 2J(T)/(1-\sin 1).
```
The test always applies for sufficiently large $`T`$ because $`J(T)=O_E(T^{-2})`$.

For higher accuracy fix an integer $`m\ge1`$. Choose an even polynomial $`f_m(x)`$ of degree at most $`2m`$ such that
```math
\int_0^1 f_m(x)\,dx=1,\qquad
  f_m^{(j)}(1)=-\left(2x^{-3}\right)^{(j)}\big|_{x=1}
  \quad(0\le j<m).
```
One construction takes the Taylor polynomial of $`-2y^{-3/2}`$ in $`y=x^2`$ at 1 through degree $`m-1`$, then adds a multiple of $`(1-x^2)^m`$ to fix the integral. For instance $`f_1(x)=(5-9x^2)/2`$. Set
```math
V_m(T)=T^{-2}\int_0^1 f_m(x)G(Tx)\,dx,\qquad
 g_m(x)=\begin{cases}-f_m(x)&0\le x\le1,\\2x^{-3}&x>1.\end{cases}
```
Whenever $`J(T)<1/4`$,
```math
|\Delta(T)-V_m(T)|\le 2\operatorname{Var}_{[0,\infty)}(g_m^{(m)})\,J(T)^{(m+3)/2}.
```
Indeed every $`y=uT>2`$, since for $`y\le2`$ the same alternating-series estimate gives a contribution at least $`4/15`$. Thus $`\sum y^{-2}\le J(T)`$. The difference is $`-2\sum y^{-2}\int_0^\infty g_m(x)\cos(yx)dx`$ because $`g_m`$ has integral zero. The matched derivatives, evenness at zero and decay at infinity justify $`m`$ integrations by parts with no boundary terms. One more integration against the bounded-variation derivative, counting its jump at 1, bounds the integral by $`\operatorname{Var}(g_m^{(m)})/y^{m+1}`$. Summing proves the claim. Thus finite triangular data up to $`T`$ suffice for error $`O_{E,m}(T^{-m-3})`$.

## 2. Whole local factors and the prime-square correction

Write $`M(t)=\sum_{p\le e^t}\log L_p(E,1)`$, with $`L_p`$ the local factor of the L-function, including bad primes. Then
```math
\boxed{\frac{2}{T^2}\int_0^T(T-t)M(t)\,dt
 =\log c-r(\log T+\gamma-3/2)-\tfrac12\log 2+o_E(1).} \tag{3}
```
Indeed the integral uses the weight $`w(\log p/T)`$ in place of $`w(j\log p/T)`$ in $`W(T)`$. For $`j=1`$ these agree, and for $`j\ge3`$ the difference tends to zero in sum by dominated convergence using $`|A(p^j)|\le 2p^{j/2}`$. Bad primes contribute a vanishing difference. At good primes put $`d_p=a_p^2/p-2`$, so $`A(p^2)=p d_p`$. The remaining difference is
```math
\frac{1}{2T}\sum_{p\le e^T,\, p\nmid N} d_p\frac{\log p}{p}
 f(\log p/T),\qquad f(v)=\frac{w(v)-w(2v)}v,\quad f(0)=2.
```
The mean of $`d_p`$ over primes is $`-1`$ by Sato–Tate. For non-CM the second moment of $`a_p/(2\sqrt p)`$ is $`1/4`$ under the semicircle law. For CM it is also $`1/4`$ under the half-arcsine, half-zero mixture. Partial summation gives $`\sum_{p\le X} d_p\log p/p=-\log X+o(\log X)`$ ignoring the finite bad set. Thus the signed measures $`T^{-1}\sum_{p\le e^T}d_p(\log p)/p\,\delta_{\log p/T}`$ on $`[0,1]`$ converge against interval indicators to minus Lebesgue measure, and have bounded total variation since $`|d_p|\le2`$. This gives convergence for the continuous test $`f`$. Integrating from $`\varepsilon`$ to 1 and changing variable in the second term yields $`\int_0^1f(v)\,dv=\lim_{\varepsilon\to0}\int_\varepsilon^{2\varepsilon}w(v)\,dv/v=\log2`$. Equation (1) now gives (3).

## 3. An arithmetic infimum and a finite criterion

Use the October conventions for the height $`H`$, the full real period $`\Omega`$, and the regulator $`R`$. Put $`b_E=\Omega\prod_p c_p`$, $`h=\#\text{Ш}(E/\mathbb Q)`$, $`d=\#E(\mathbb Q)_{\rm tors}`$, and $`B=b_E R h/d^2`$. For $`x>0`$ define
```math
\Theta(x)=\sum_{P\in E(\mathbb Q)} e^{-\pi H(P)/x}.
```
The free Mordell–Weil lattice $`\Lambda`$ has covolume $`\sqrt R`$ with this height. Gaussian Poisson summation gives
```math
\Theta(x)=\frac{d x^{r/2}}{\sqrt R}\theta^*(x),\qquad
 \theta^*(x)=\sum_{v\in\Lambda^*} e^{-\pi x\|v\|^2}.
```
Kummer exactness gives $`\#\operatorname{Sel}_n=n^r \#E(\mathbb Q)[n]\,\#\text{Ш}[n]`$. With $`x=\kappa Tn`$, equation (1) consequently gives
```math
\mathcal A(T,n)=
 \frac{e^{Q(T)}\Theta(x)^2\#E(\mathbb Q)[n]}{b_E\#\operatorname{Sel}_n}
 =\frac cB e^{\Delta(T)}\theta^*(x)^2\frac{h}{\#\text{Ш}[n]}. \tag{4}
```
This decreases in $`T`$ and under divisibility in $`n`$. The infimum is $`c/B`$ because finite $`\text{Ш}`$ has an exponent, $`\Delta(T)\to0`$, and $`\theta^*(x)\to1`$.

There is also a test with only finite sums and no rank, regulator, L-derivatives or group order of $`\text{Ш}`$ in its definition. For an integer $`k\ge1`$, replace $`T`$ by $`k`$ on the left of (4), replace $`Q(k)`$ by
```math
W(k)-2a/k+(1+\zeta(2))/k^2,
```
and replace $`\Theta(x)`$ by $`\sum_{P\in E(\mathbb Q)}(e^{-\pi H(P)/x}-e^{-\pi k})_+`$. Let $`A_k`$ be the minimum of the resulting expression over $`1\le n\le k`$. The sum is supported on $`H(P)<kx`$, a finite set. Then
```math
\log A_k=\log(c/B)+\frac{1+2\sum_{u>0}u^{-2}}{k^2}+O_E(k^{-3}).
```
In fact the lost theta mass is at most $`e^{-\pi k/2}\Theta(2x)\le 2^{r/2}e^{-\pi k/2}\Theta(x)`$ by the Poisson identity. Also $`\theta^*(x)=1+O_E(e^{-c_0 k})`$ uniformly in $`n\ge1`$ for some $`c_0>0`$ by discreteness of the dual lattice. The correction from $`D`$ differs from $`\zeta(2)/k^2`$ by $`O(e^{-k}/k^2)`$. Once $`k`$ exceeds the exponent of $`\text{Ш}`$, the minimum of $`h/\#\text{Ш}[n]`$ is exactly 1, so (2) proves the assertion. The added $`1/k^2`$ makes the displayed coefficient strictly positive without needing a lower bound on the zero sum.

It follows that strong BSD is equivalent to
```math
1<A_{2k}^2<A_k \qquad\text{for arbitrarily large integers }k.
```
If $`c=B`$, the inequalities hold for all sufficiently large $`k`$ by the positive second-order coefficient. Conversely, taking limits gives $`1\le(c/B)^2\le c/B`$, forcing equality. This reformulation does not provide either missing arithmetic inequality.

## 4. Where the rank argument loses information

The rank paper rescales the height pairing on division points to an approximate identity matrix. Even replacing a basis of the Mordell–Weil lattice by a basis of an index-$`m`$ sublattice leaves the real directions available while multiplying the determinant by $`m^2`$. Recovering an integral covolume requires additional control.

Even knowledge of the entire large-$`t`$ tail of $`F`$ alone can miss the coefficient in a broader class of Dirichlet series. For a prime $`p`$ and real $`\lambda`$, multiply $`L(E,1+z)`$ by $`\exp(\lambda[1-(1-p^{-z})^3])`$. It has the same zeros and its leading coefficient is scaled by $`e^\lambda`$. With $`\ell=\log p`$, the logarithmic derivative changes the triangular sum by
```math
-3\lambda\ell\left((t-\ell)_+-2(t-2\ell)_++(t-3\ell)_+\right),
```
zero for every $`t\ge3\ell`$. This modification need not respect the elliptic Euler factors or functional equation. It isolates the failure of a deduction solely from the triangular tail.

## 5. Numerical check of (1)

For $`y^2+y=x^3+x^2-2x`$ I used $`N=389`$ and $`r=2`$ as input. Direct point counts supplied $`a_p`$ for $`p\le e^{10}`$, using one local factor at 389. Independently of the triangular sum, for $`q=\sqrt{389}/(2\pi)`$ the even completed Mellin integral in rank two gives
```math
c=q^{-1}\int_1^\infty (\log t)^2\sum_{n\ge1}a_n e^{-nt/q}\,dt.
```
Multiplicativity and the local Hecke recurrence gave the coefficients. With the first 200 terms on $`[1,160]`$, composite Simpson quadrature with 40,000 and 80,000 panels gave 0.759316500284 and 0.759316500288, respectively. The following are floating-point consistency checks only.

| $`T`$ | $`Q(T)+2\log(\kappa T)-\log c`$ | $`J(T)`$ |
|---:|---:|---:|
| 4 | 0.047464460 | 0.052541064 |
| 6 | 0.022085538 | 0.022893147 |
| 8 | 0.012449677 | 0.012872807 |
| 9 | 0.010257091 | 0.009937212 |
| 10 | 0.008100196 | 0.008167517 |

## Pinned sources

All locations are at commit `da599f2cecbc41da346df8a6f7af76ef37f27771`.

- Rank and triangular sum, lines 259–288, 61974–61995, and normalization on division points at lines 3394–3405 of [bsd-rank / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex).
- Paired-zero and gamma terms in the explicit formula at lines 47137–47192 and both trace distributions at lines 45433–45438 of [rh-sym / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex).
- Finite Sha and Kummer sequence, lines 171–181 and 319–333 of [sha-finite / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex).
- Height, period and determinant conventions, lines 27–60 of [exact-low / build/sections/01-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/01-introduction.tex).
