# The Gaussian transition for the original Kummer condition

> This proposed threshold concerns the smoothing error. The original BSD constant still requires independent evaluation.

This calculation uses the conditional inputs in [`selmer-sign-trace.md`](selmer-sign-trace.md) and [`kummer-critical.md`](kummer-critical.md), in particular the progression estimate (3) of the latter and its extensions in §9. This note studies a different weight, with the same coefficient index $`m`$ as Kummer multiplier. The purpose is to resolve when the extra term first competes with the leading coefficient. I do not evaluate that coefficient independently by Sha.

## 1. Statement

Keep the notation of those notes. Let $`k_*`$ be the number of shortest nonzero vectors of the dual free height lattice and let $`\mu>0`$ be their **squared** length. Put
```math
B_E=\frac{C d^2}{\Omega^+ P_E R},\qquad
 D_E=\frac{\Omega^\sigma M d^2}{\Omega^+ P_E R},\qquad
 \lambda=\frac T{n^2}.
```
Here $`P_E`$ is the Tamagawa product, $`d`$ the rational torsion order, $`R`$ the full regulator, $`C=L^{(r)}(E,1)/r!`$, and $`M`$ the limiting mass of the single-twist family. Use the twist data $`A_m,Z_Y`$ of the sign note at scale $`Y=T^2`$, thus $`X=e^{100Y}`$. For $`s=\log m+h(P)+h(Q)`$, take the finite sum
```math
\mathcal G_{T,n}=
  \frac{Z_Y(a_n^\circ)^2}{\pi^r P_E|\mathcal S_n|}
  \sum_m A_m\!
       \sum_{\kappa_n(P)=[m]\kappa_n(Q)}
                    e^{-s/T}w(s/Y).
```
Here $`w`$ is smooth with compact support in $`(-1,1)`$ and is one near zero. The coefficient $`a_n^\circ`$ is the order of the rational Kummer image at level $`n`$, and $`h_n=|\mathcal S_n|/a_n^\circ`$.

For $`T\to\infty`$ the following are the proposed asymptotics:
```math
\begin{array}{ll}
 \lambda\to\infty:\quad&
 h_n\mathcal G_{T,n}= B_E+o(1)+
       (D_E k_*+o(1))T^r e^{-2\pi^2\mu\lambda},\\[2mm]
 \lambda\asymp 1:\quad&
 h_n\mathcal G_{T,n}/T^r=D_E\,\mathcal P(\lambda)+o(1),\\[2mm]
 \lambda\to0,\ r\ge2:\quad&
 h_n\mathcal G_{T,n}/(n^r T^{r/2})
      \ \longrightarrow\ D_E\sqrt R\,\pi^{-r/2} S_r ,
\end{array}                                                        \tag{1}
```
where $`S_r=\sum_m a(m)(1+m^2)^{-r/2}`$ and
```math
\mathcal P(\lambda)=\sum_{m\ge1}a(m)
       \sum_{u\in\Lambda^*\setminus\{0\}}e^{-\pi^2\lambda(1+m^2)\|u\|^2}
                           >0 \quad(\lambda>0).                   \tag{2}
```
All constants in (1) except possibly $`B_E`$ are strictly positive under the indicated inputs. In rank at least two an immediate consequence for **arbitrary** level sequences is
```math
h_n\mathcal G_{T,n}-B_E\longrightarrow0
 \quad\Longleftrightarrow\quad
             2\pi^2\mu T/n^2-r\log T\longrightarrow+\infty .       \tag{3}
```
For example if the expression on the right tends to a real $`u`$, the left-hand difference tends to $`D_E k_* e^{-u}`$. Thus a parameter of order $`\sqrt{T/\log T}`$ can already affect the desired comparison by a fixed amount. Merely asking for $`n=o(\sqrt T)`$ misses this contribution.

## 2. Removing the remote cutoff

First take $`n\le T`$. Use (6) of the sign note and then replace the model sum by
```math
h_n\mathcal G_{T,n}
 = \frac{Z_Y M d^2 T^r}{P_E R}
 \sum_{u,b\in\Lambda^*} e^{-\pi^2\lambda(\|u\|^2+\|b\|^2)}
         \sum_{\substack{1\le j\le n\\ju+b\in n\Lambda^*}}
                 F_{j,n}(1/T)+O(e^{-c T}).                        \tag{4}
```
Here $`F_{j,n}`$ is a continued Dirichlet series. In particular there is no termwise assertion of absolute convergence at $`1/T`$.

To verify the replacement, write the transformed cutoff as $`f(s)=e^{-s/T}w(s/Y)`$ on $`s\ge0`$. Split it as $`e^{-s/T}-g(s)`$ there, with $`g(s)=e^{-s/T}(1-w(s/Y))\mathbf1_{s\ge0}`$. For inversion of the original sum one may extend $`f`$ smoothly with compact support on the negative half as in the displayed formula without the restriction. Its bilateral Laplace transform, initially integrated against the series on $`\Re z=1`$, is entire. Move to $`\Re z=1/(2T)`$, then split the transform using the same smooth negative extension for the exponential. On this line the transform of $`g`$ is $`O_A(e^{-cT}(1+|\Im z|)^{-A})`$ by its support away from $`s=0`$ by at least a constant times $`Y`$ and repeated integration by parts. The series and Gaussian point factors have only polynomial losses there by (10) of the sign note. The extended exponential has transform with pole $`1/(1/T-z)`$; to the right of the pole it is the transform of a function supported on the negative half-line, namely the negative extension minus the full exponential there. This function vanishes near zero and decays after weighting by $`e^{zs}`$ on that line. Shifting right to $`\Re z=1`$ picks up the value at $`1/T`$, and the remaining integral is zero by inversion on the absolute line. The vertical tails on the intervening strip follow by integration by parts using the exponential piece and cancellation of the boundary terms at zero. This gives evaluation at $`1/T`$ for the continued series times the point Gaussian. Poisson summation as in (4) of the critical note gives (4) here.

There is also a version before Poisson summation. For $`n\ge T`$, normalize the left side by $`n^r T^{r/2}`$ and use
```math
\frac{Z_Y M d^2}{\pi^r P_E T^{r/2}}
 \sum_{x,y\in\Lambda} e^{-(\|x\|^2+\|y\|^2)/T}
          \sum_{\substack{1\le j\le n\\x-jy\in n\Lambda}}
                          F_{j,n}(1/T).                           \tag{5}
```
The error is $`O(e^{-cT})`$ uniformly even for $`n>T^{100}`$. Indeed the coefficient replacement after this normalization has only polynomial losses in $`T`$ by the primal argument in §9 of the critical note. Perform the cutoff argument first for each fixed $`n`$, using the primal sum on the line $`\Re z=1/(2T)`$ to bound the discarded integral. For $`y\ne0`$ the number of contributing residues is at most $`O_E(\|y\|)`$ by one nonzero coordinate. For $`y=0`$ the residue sum is either empty or the full $`F(z)`$. The individual progression values have polynomial bounds in $`T,1+|\Im z|`$ independent of $`n`$, by (10) of the sign note up to $`T^{100}`$ and the argument of (15) of the critical note beyond. The latter argument works unchanged with real part $`1/(2T)`$, costing at most $`(2T)^3`$ in the absolute Euler product. Summing the Gaussian leaves the exponential saving. The same count controls the untruncated tails in (5).

## 3. The first surviving term in (4)

The zero vector contributes
```math
\frac{Z_Y M d^2}{P_E R} T^r F(1/T)=B_E+O(1/T)
```
by (8) of the sign note. The following point matters because the lattice has vectors shorter than those giving the exponential in (1).

Suppose $`\lambda\to\infty`$. If $`\lambda>L\log T`$ with $`L`$ sufficiently large for the fixed curve, (10) of the sign note and Gaussian decay already make the whole nonzero sum, including $`T^r`$, tend to zero, and likewise the displayed exponential term in (1). Otherwise $`n\ge\sqrt{T/(L\log T)}`$. Estimate (3) of the critical note applies at $`z=1/T`$. In particular the progression values are uniformly bounded and their difference from $`a(j)j^{-1/T}`$ is $`o(1)`$.

For $`u=0,\ b\ne0`$, the condition forces $`b\in n\Lambda^*`$, costing exponential decay in $`T`$. For $`u\ne0,\ b=0`$ and $`u`$ primitive it forces $`j=n`$. This progression has a special zero:
```math
F_{n,n}(z)= F(z)\prod_{p^e\parallel n}
        \frac{\sum_{i\ge e} a(p^i)p^{-iz}}
             {\sum_{i\ge0} a(p^i)p^{-iz}}.                         \tag{6}
```
At $`z=1/T`$ the denominators are bounded away from zero uniformly. At zero they equal $`L_p(E,1)/D_p`$ off the omitted primes and 1 otherwise, and for large primes the coefficients are uniformly small. Hence $`F_{n,n}(1/T)\ll_\epsilon T^{-r}n^{-1/2+\epsilon}`$, using the finite degree and coefficient bounds. These primitive terms after multiplication by $`T^r`$ are $`o(1)`$. For nonprimitive $`u`$, the squared norm is at least $`4\mu`$.

When both vectors are nonzero the minimum possible sum of squared norms is $`2\mu`$. For a pair at equality and large $`n`$, integral coordinates in a fixed basis have every two-by-two minor divisible by $`n`$, hence zero. Both are primitive, so $`b=\pm u`$. The two residues are 1 and $`n-1`$ respectively for $`b=-u`$ and $`b=u`$. Their progression values tend to 1 and 0. The finite number of shortest vectors therefore gives the factor $`k_*`$. All larger squared lengths have a fixed gap by discreteness. For each $`u\ne0`$ the multiplicity of residues is $`O_E(\|u\|)`$, so the longer terms together are $`o(e^{-2\pi^2\mu\lambda})`$ before the outside factor $`T^r`$. This proves the first line of (1), including its additive $`o(1)`$.

## 4. Bounded and small ratios

For $`\lambda`$ in a compact subinterval of $`(0,\infty)`$, apply §3 of the critical note to (4), with $`v=1`$ and no contour integral. The exact small integer slopes give (2), with Gaussian tails absolutely convergent. For $`\lambda\to0`$ and $`n\le T`$, apply the dual argument of §9 there, again at $`v=1`$. The scaled dual Gaussian sum in (2) has limit
```math
\lim_{\lambda\downarrow0}\lambda^{r/2}\mathcal P(\lambda)
              =\sqrt R\,\pi^{-r/2} S_r
```
by the same Riemann sum with integrand $`e^{-\pi^2\|x\|^2}`$. In the remaining range $`n\ge T`$, use (5). The zero free pair contributes $`O(T^{-r-r/2})`$ by the central zero. Cut at coordinate size $`T^{1/2+\alpha}`$ for sufficiently small fixed $`\alpha>0`$, using the uniform polynomial bounds and the multiplicity count of §2 for the tail. Apply (16) of the critical note with the enlargement used just below it, giving $`O_\epsilon(T^{r/2+2r\alpha}n^\epsilon)`$ triples. Indeed the two bounds are $`O_\epsilon(T^{r/2+r\alpha}n^\epsilon)`$ and $`O(T^{r+2r\alpha}n^{1-r})`$. The normalized progression errors from (3) and (15) there are $`o(1)`$. For $`n\le T^{100}`$ discard $`j>T^{1/4}`$ by the same bound on triples and $`a(j)\ll_\epsilon j^{-1/2+\epsilon}`$. For larger $`n`$ discard $`j>n^{1/4}`$ instead. The remaining congruences are equalities in the lattice by coordinate size. This leaves the Riemann sum over $`x=my`$ with $`y\ne0`$, dominated after normalization by $`O_E(|a(m)|(1+m^2)^{-r/2})`$. Its integral gives $`\pi^{r/2}/\sqrt R`$ times $`S_r`$ before the outside constants in (5). This proves the last line of (1).

## 5. Positivity at every ratio

Here is a bound independent of the lattice shape and rank. For
$`Q(t)=\sum_{u\ne0}\exp(-t^2\|u\|^2)`$ on any fixed Euclidean lattice,
```math
Q(ct)\le c^{-1}Q(t)\qquad(c\ge1).         \tag{7}
```
Partition the nonzero vectors into positive multiples of primitive vectors. In dimension one it suffices to show that $`t\sum_{k\ge1}e^{-k^2t^2}`$ decreases. This follows by differentiating termwise for $`t\ge1/\sqrt2`$. Below that point Poisson summation gives
$`\sqrt\pi/2-t/2+\sqrt\pi\sum_{k\ge1}e^{-\pi^2 k^2/t^2}`$.
The positive part of its derivative is
$`2\pi^{5/2}t^{-3}\sum k^2 e^{-\pi^2 k^2/t^2}<1/2`$.
Indeed each term increases up to $`1/\sqrt2`$ on this interval and there the sum is bounded using $`\sum k^2 e^{-18k}=e^{-18}(1+e^{-18})/(1-e^{-18})^3`$. This proves (7).

To bound the total negative weight write $`c=c_p^*`$ off $`H`$. In the notation of §2 of the sign note,
```math
\frac1c=(1-1/p)\left(1+\frac{1+1/p}{p}
                                   -\frac{a_p(E)^2}{p^2(p+1)}\right).
```
This comes from $`1/(pK_p)=(1+1/p)/p-a_p(E)^2/(p^2(p+1))`$. The Hasse bound gives
```math
1\le c\le
 (1-(4p^2-3p+1)/(p^3(p+1)))^{-1}\le1+4/p^2\quad(p\ge5).
```
The local loss $`|a(p)|/p+|a(p^2)|/p^2`$ is at most
```math
b_p=(1+4/p^2)\frac{2}{\sqrt p(p+1)}+\frac4{p^4}.
```
The following numerical inequalities can be checked by rational products. Over primes from 5 through 300, $`\prod (1+b_p)<1.718`$ and $`\prod(1-b_p)>0.553`$, even if each square root in the denominator is rounded down to three decimal places. Above 300, $`b_p<2.01p^{-3/2}`$; the two residue classes modulo six give
```math
\sum_{p>300} b_p\le 4.02\sum_{j\ge50}(6j)^{-3/2}
              \le 8.04/(6^{3/2}\sqrt{49})<0.079.
```
Taking the absolute product above and the signed product below, we have
```math
2\sum_{a(m)<0}\frac{|a(m)|}{m}
     =\sum_{m\ge1}\frac{|a(m)|}{m}-F(1)
     <1.718/(1-0.079)-0.553(1-0.079)<1.36.
```
Since $`a(1)=1`$, by (7) the negative terms in (2) in absolute value cost at most $`0.68\sqrt2`$ times the term at 1. In particular
```math
\mathcal P(\lambda)\ge(1-0.68\sqrt2)\,Q(\pi\sqrt{2\lambda})>0      \tag{8}
```
for the dual lattice. This proves the asserted positivity and, by passing to subsequences in the three ranges of (1), criterion (3).

The comparison (3) only measures when the extra term disappears. If the levels are eventually divisible by the exponent of finite Sha, the desired original comparison still requires an independent proof of $`B_E=|\mathrm{Ш}(E)|`$.

## Finite checks

The file [`kummer-critical-check.cc`](../checks/kummer-critical-check.cc) checks the two rational product inequalities in §5 and the one in §8 of [`kummer-critical.md`](kummer-critical.md) with integer arithmetic. All three passed. The command used GCC 16.2.1 with `-std=c++20 -Wall -Wextra -O1`. With the rounded 389a1 height matrix in [`numerics/curves.json`](../numerics/curves.json), direct Gaussian enumeration and dual enumeration agreed in 1,050 comparisons over all scalar residues for levels 1 through 20 at five temperatures. The largest observed relative difference was below 2.7 times ten to the minus 17. At ratios 0.0001, 0.001, 0.01, 0.1, 0.5, 1 the truncated profiles divided by the shortest contribution were approximately 288.57, 30.29, 3.98, 1.154, 1.000062 and 1.000000004. These floating-point checks concern the Gaussian and the series in (2). They do not evaluate the full twist sum or verify any analytic estimate.
