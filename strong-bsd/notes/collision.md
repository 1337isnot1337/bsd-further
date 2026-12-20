# A positive finite sum over Selmer characters and reduction characters

I use the rank, finiteness and elliptic Riemann hypothesis inputs listed in [`asymptotic.md`](asymptotic.md). This is a conditional calculation. It yields a sharp extremal criterion. I have no independent proof that its extremal constant is one.

Write $`M=E(\mathbb Q)`$, $`D=M_{\rm tors}`$, $`d=|D|`$, and $`\Lambda=M/D`$ with its October height metric, so the squared length is the canonical logarithmic $`x`$-height, and the covolume is $`\sqrt R`$. Assume $`r=\operatorname{rank}M>0`$. Write $`C=L^{(r)}(E,1)/r!`$, $`b=\Omega_E\prod_p c_p`$, $`h_n=|\mathrm{Ш}(E)[n]|`$, $`h=|\mathrm{Ш}(E)|`$.

## 1. Increasing weights computed from local factors

Put $`\alpha=\sqrt{N_E}/(2\pi)`$, $`a=\gamma-\log\alpha`$, $`\kappa=e^{\gamma-3/2}`$. Using only local factors and archimedean data define
```math
U(t)=\exp\!\left(-W(t)+\frac{2a}{t}
       -2\int_t^\infty\frac{\zeta(2)-\operatorname{Li}_2(e^{-x})}{x^3}\,dx\right),
\quad W(t)=\sum_{p^j<e^t}\frac{A(p^j)}{jp^j}
                             (1-j\log(p)/t)^2.
```
Use $`A(p^j)=a_p^j`$ at bad primes and the trace of the $`j`$-th Frobenius power at good primes. The paired explicit formula, equation (1) of the cited note, is
```math
U(t)=\frac{(\kappa t)^r}{C}e^{-\Delta(t)},\qquad
 \Delta(t)=2\int_t^\infty \frac{G(x)}{x^3}\,dx,\qquad
 G(x)=2\sum_{\nu>0}\frac{1-\cos(\nu x)}{\nu^2}.
```
Ordinates have multiplicity. Hence $`U`$ is strictly increasing, with $`0\le\Delta(t)=O_E(t^{-2})`$. In particular $`dU`$ is a positive measure. The integral against it below will be a finite sum of differences of explicit weights.

## 2. A finite autocorrelation test

In dimension $`r`$ take a nonzero nonnegative smooth radial function $`f`$ of compact support. Normalize $`f*\check f`$, $`\check f(x)=f(-x)`$, first by its value at zero and then by dilation, giving a test $`\phi`$ with
```math
\phi(0)=\int\phi=1,\qquad
       0\le\phi\le1,\qquad\widehat\phi\ge0 .
```
Use the $`2\pi`$ Fourier convention. Let its support lie in the ball of radius $`B`$. Take $`T\ge1`$ and put $`X=\kappa T`$. Write $`w(x)=\phi(x/\sqrt X)`$ and
```math
Z=\sum_{P\in M} w(\bar P)
```
with bars denoting projection to $`\Lambda`$.

For $`k\ge1`$ let $`n=k^2`$, $`S=\operatorname{Sel}_n(E)`$, and $`A\subset S`$ the Kummer image. If $`\xi\in A`$, let $`v(\xi)\in n^{-1}\Lambda/\Lambda`$ be the free coordinate of any representing point divided by $`n`$. Form the finitely generated abelian group
```math
\mathcal L=\left\{(\xi,x,y,d_1,d_2):
     \xi\in A,\quad x,y\in n^{-1}\Lambda,\quad
     x\bmod\Lambda=v(\xi),\quad y\bmod\Lambda=kv(\xi),
                     \quad d_i\in D\right\}.
```
Its kernel at $`\xi=0`$ is identified with $`M^2`$ by a fixed splitting $`M\simeq\Lambda\oplus D`$. The answers below are independent of the splitting. Let $`\pi:\mathcal L\to S`$ be the coordinate map, and set
```math
Z(\psi)=\sum_{\ell\in\mathcal L}
                       w(x_\ell)w(y_\ell)\psi(\ell)
```
for a circle-valued character $`\psi`$. **Every $`Z(\psi)`$ is nonnegative.** The sum on the torsion kernel vanishes unless $`\psi`$ kills it. In the latter case one has the character transform of $`w\otimes w`$ on a lattice in a real vector space. Poisson summation makes it a positive multiple of a sum of translates of the nonnegative Fourier transform. All original sums are finite.

For later use put $`F_k=Z(1)/|S|`$. The calculation of (E) in [`jet-lattice.md`](jet-lattice.md) works also for this test. Specifically
```math
F_k=\frac{d^2 X^r}{R h_n}
    \sum_{\substack{u,v\in\Lambda^*\\ u+kv\in k^2\Lambda^*}}
         \widehat\phi(\sqrt X u)\widehat\phi(\sqrt X v)
      =\frac{d^2 X^r}{R h_n}\bigl(1+O_{E,\phi,A_0}(X^{-A_0})\bigr). \tag{1}
```
Here $`A_0>0`$ is arbitrary and the error is nonnegative and uniform in $`k`$. Indeed each free coset occurs $`|D[n]|`$ times, $`|S|=n^r|D[n]|h_n`$, and averaging the two translated lattice sums imposes exactly the displayed dual congruence. Bound the nonzero terms by summing a Schwartz majorant over the full dual lattice squared.

## 3. The sum of nontrivial reduction frequencies

For $`t\ge1`$ let $`M_t`$ be the kernel of the reductions at all good primes $`p\le e^t`$, and $`I_t=[M:M_t]`$. Write $`C_t=M/M_t`$. The characters to use are the nontrivial characters of $`C_t^2`$. Equivalently take the characters of all pairs of local reductions modulo those vanishing on the rational point image. For each such $`\chi`$ choose *any* extension $`\widetilde\chi`$ to $`\mathcal L`$ of its pullback to $`M^2`$. These exist since the circle is divisible, and can be taken to have finite order because $`M^2`$ has finite index. Define
```math
H_k(t,T)=\frac1{I_t^2}
               \sum_{1\ne\chi\in\widehat{C_t^2}}
               \ \sum_{\lambda\in\widehat S}
          \frac{Z(\widetilde\chi\cdot(\lambda\circ\pi))}{Z(1)} .
```
All summands are nonnegative. Finite character orthogonality first over $`S`$, then over $`C_t^2`$, gives
```math
H_k(t,T)=\frac{Z_t^2-Z^2/I_t^2}{F_k},
              \qquad Z_t=\sum_{P\in M_t}w(\bar P).                \tag{2}
```
Indeed the first average forces $`\xi=0`$, where the extension disappears, and the second projects each of the two points into $`M_t`$. Removing the trivial character gives the subtraction. Summing over the *full* Selmer dual is essential. If it is replaced by the dual of $`A`$ all values are divided by $`h_n`$. Equation (2) proves splitting independence as well.

## 4. A sharp upper bound for every finite cutoff

Let $`t_0=t_0(T)\ge1`$ be any threshold at which every nonzero point in the support of $`w`$ fails some good reduction test. Use thresholds $`t_0=O_{E,\phi}(\log(2T))`$, ignoring cutoffs with $`t_0\ge T`$. Such a choice is always possible for large $`T`$. In a global minimal integral model write $`x(P)=a_P/b_P^2`$ in lowest terms for $`P\ne O`$. Then $`2\log b_P\le B^2X+O_E(1)`$ on the support, and a good reduction to the identity forces $`p\mid b_P`$. It suffices to take the product of the tested primes larger than the resulting bound on $`b_P`$, by the prime number theorem. This includes nonzero torsion. The height comparison constant can be replaced by a computable upper bound as in III, lines 62122–62186 of the December rank paper.

Define the number computed by the character sum
```math
{\cal C}_k(T)= b\int_{t_0}^T H_k(t,T)\,dU(t).
```
The step function $`H_k`$ changes only at finitely many primes. In the entire range $`Z_t=1`$. Thus
```math
{\cal C}_k(T)=\frac b{F_k}
       \left[U(T)-U(t_0)-Z^2\int_{t_0}^T I_t^{-2}\,dU(t)\right].
                                                                   \tag{3}
```
This implies a strict bound, and it is sharp over the cutoffs and levels,
```math
\boxed{\quad
   0\le{\cal C}_k(T)<\frac{b R h_n}{C d^2},
      \qquad
      \sup_{k,T}{\cal C}_k(T)=\frac{b R h}{C d^2} .\quad}          \tag{4}
```
The upper bound uses $`F_k\ge d^2X^r/(R h_n)`$, $`U(T)\le X^r/C`$ and positivity of $`U(t_0)`$. To check sharpness, the shortest nonzero free vector of $`M_t`$ has squared norm $`\gg_E e^t`$ by the same denominator bound for every sufficiently large $`t`$. Packing gives $`I_t\gg_E e^{rt/2}`$ because $`M_t`$ has no torsion there. Also $`Z\ll X^{r/2}`$ for large $`T`$. We may increase $`t_0`$ to at least $`2\log(2T)`$, so the last subtraction in (3) divided by $`U(T)`$ is $`O(T^{-r})`$. Therefore uniformly in $`k`$
```math
{\cal C}_k(T)=\frac{bR h_n}{C d^2}
           \left[1+O_{E,\phi}\left(T^{-2}
                            +(\log(2T)/T)^r\right)\right].
```
Here and in the supremum we can just use the enlarged threshold. For the original threshold the upper bound and positivity give the same asymptotic by sandwiching between the two. Take $`k`$ through factorials to get (4).

One can avoid an externally imposed saturation threshold altogether, at the cost of the finite upper bound. With lower endpoint 1 the same limit holds. For fixed $`t`$, ordinary lattice counting gives $`Z_t/Z\to1/I_t`$. Uniformly for large $`t`$, packing gives $`Z_t\ll_E(1+\sqrt{X/e^t})^r`$, with a constant also depending on $`\phi`$. The integral of $`H_k`$ from 1 to $`t_0`$ tends to zero. Indeed on compact subintervals use dominated convergence in (2). For the remaining tail the bound from (1) is $`O_{E,\phi}(h(X^{-r}+e^{-rt}))`$, and $`U(t)=O_E(t^r)`$, so first sending $`T`$ to infinity and then the compact endpoint to infinity proves the assertion.

**What this tests.** Equality of the supremum in (4) to one would be strong BSD. The calculation explains why positivity of this character sum is insufficient by itself. Once the reduction tests separate all supported points from the identity, the sum over nontrivial frequencies consists of a single point contribution and the correction for the constant character. The large-cutoff dependence of the integral then comes from its total weight $`U(T)`$. Neither of the two projection identities identifies that weight with the Selmer-normalized point mass $`F_k/b`$.
