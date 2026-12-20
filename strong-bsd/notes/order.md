# How large is the finite arithmetic regulator?

Take an elliptic curve $`E/\mathbb Q`$ of **algebraic** rank $`r\ge1`$ with a fixed free basis. Use the finite tensor of (8)–(9) in [`symbols.md`](symbols.md) with fixed rational lifts in the polarized extensions. Define
```math
o_q=\operatorname{ord}\mathcal R_q,\qquad o_q\mid q-1
```
at primes of good reduction outside the fixed support. This is the additive order of the tensor, with the zero tensor having order one. The results also apply to the normalized tensor of (3) in [`rational.md`](rational.md), and to either tensor multiplied by a fixed nonzero integer.

## 1. Statements

No rank conjecture or finiteness of Sha is required here. The quantitative estimates use the **additional** hypothesis of the extended Riemann hypothesis for Dedekind zeta functions, as asserted in [The / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex). The fixed-prime density assertion in §2 just uses classical theorems.

* For sufficiently large primes $`\ell`$, the primes $`q`$ with $`\ell\mid q-1`$ at which the full $`\ell`$-part of $`q-1`$ fails to divide $`o_q`$ have density $`O_E(\ell^{-2})`$ among **all** primes. This includes CM curves.
* Assume Dedekind ERH. Put $`\alpha=1/(2r+4)`$. For every fixed $`0<c<\alpha`$ and any $`y=y(X)\to\infty`$, all but $`o(X/\log X)`$ primes $`X<q\le2X`$ retain the entire part of $`q-1`$ supported on $`y<\ell\le X^c`$ in $`o_q`$.
* Under the same hypothesis, for **every** function $`u(q)\to\infty`$, the inequality
```math
o_q>q^{1/u(q)}                            \tag{1}
```
holds on a set of primes of relative density one. For any fixed $`0<a<c<\alpha`$, a positive lower proportion of the primes in every sufficiently large dyadic interval have $`o_q`$ divisible by a prime between $`X^a`$ and $`X^c`$.
* Let $`\mathcal P_X`$ comprise the primes $`X<q\le2X`$ with any $`o(X/\log X)`$ omissions. Then, for every fixed $`0<\beta<\alpha`$, for all sufficiently large $`X`$,
```math
\log \operatorname{lcm}_{q\in\mathcal P_X} o_q
                                    \ \ge\ X^\beta .                \tag{2}
```
In particular, for rank two one may take any $`\beta<1/8`$. The lower bound is for the **logarithm** of the least common multiple.

## 2. A nonnegative excess of fixed points

Let $`\ell`$ be sufficiently large and odd. Use the residual 1-motive on the vector space
```math
V_\ell=\mathbb F_\ell(1)^r\oplus E[\ell]\oplus\mathbb F_\ell^r,
     \qquad
     g=\begin{pmatrix}\chi(g)&L(g)&K(g)\\0&T_g&X(g)\\0&0&1\end{pmatrix},
```
in chosen splittings. The first and last diagonal entries denote scalar blocks. For the normalized version the extension rows have been pushed out by the fixed power $`b`$ and translated lifts are allowed. Omit the primes dividing $`b`$. Then
```math
D_\ell(g)=\# V_\ell^g-\ell^r\ge0                    \tag{3}
```
for **every** $`g`$, because the last $`r`$ rows of $`g-1`$ vanish. If $`g=\mathrm{Fr}_q`$ with $`q\equiv1\bmod\ell`$, the first $`r`$ columns vanish as well. On deleting these columns and the last rows the remaining square matrix, after row permutation, is exactly the one in (9) of the modular-symbol note. Hence
```math
\begin{split}
 v_\ell(o_q)<v_\ell(q-1)
 &\iff \mathcal R_q\text{ vanishes after projection to order }\ell\\
 &\iff D_\ell(\mathrm{Fr}_q)>0\\
 &\implies D_\ell(\mathrm{Fr}_q)\ge\ell^r(\ell-1).
 \end{split}                                                       \tag{4}
```
The equivalence uses $`q\equiv1\bmod\ell`$ and the cyclic tensor product. No assumption that $`\ell\nmid\#E(\mathbb F_q)`$ is used.

To compute the mean of (3) over the Galois image, count its orbits on $`V_\ell`$, writing vectors as $`(z,w,v)`$.

**Galois input.** For sufficiently large $`\ell`$, the image on $`E[\ell]`$ contains $`-1`$, is absolutely irreducible with scalar endomorphisms, and has boundedly many orbits on the nonzero vectors. For non-CM curves this is Serre's open image theorem. In the CM case use openness over the CM field in the units of the endomorphism order. Away from finitely many primes the residual image over that field contains the full Cartan. A split Cartan has three orbits on the nonzero plane, and a nonsplit one is transitive. Over $`\mathbb Q`$, complex conjugation interchanges the two eigenlines over an algebraic closure, giving absolute irreducibility and scalar endomorphisms in both cases.

On the kernel of the elliptic action modulo $`\ell`$ the point columns $`X`$ range over the whole space $`E[\ell]^r`$. Indeed restriction detects all independent basis Kummer classes by inflation-restriction, since the central scalar $`-1`$ kills the first cohomology of the image by the usual cocycle argument. A proper submodule of the sum of copies of this simple module would be killed by a nonzero scalar combination of the coordinates, contradicting independence. On this kernel the Weil pairing determines the rows $`L`$ by the dual point columns, up to a common sign and the fixed nonzero factor $`b`$ in the normalized version. Commutators therefore realize all symmetric toric blocks $`K`$ with $`X=L=0`$. More explicitly they give entries proportional to
```math
e(x_i,y_j)+e(x_j,y_i)
```
for a perfect alternating form $`e`$. Taking the columns supported in single slots gives the off-diagonal generators and twice the diagonal generators. The initial toric blocks, including lift changes, cancel in these commutators.

**Orbit count.**

1. For each $`v\ne0`$ there is one orbit. The term $`Xv`$ first moves $`w`$ freely. Symmetric matrices $`K`$ then move $`z`$ freely because $`K\mapsto Kv`$ is onto. This follows by taking $`v`$ to the first basis vector and changing symmetric matrices by congruence.
2. For $`v=0,\ w\ne0`$, the term $`Lw`$ moves $`z`$ freely. These orbits are exactly the nonzero orbits on the elliptic plane. Write their number as $`b_\ell=O_E(1)`$.
3. For $`v=w=0`$, the cyclotomic image is all nonzero scalars, giving $`1+(\ell^r-1)/(\ell-1)`$ orbits.

Burnside's formula now gives
```math
\operatorname{mean} D_\ell
                    =b_\ell+\frac{\ell^r-1}{\ell-1}
                    =O_E(\ell^{r-1}).                              \tag{5}
```
Dividing by the lower bound in (4) and applying Chebotarev proves the fixed-prime density assertion. In particular any fixed rational multiplier tested by comparing two integral multiples of $`\mathcal R_q`$ at density-one sets of primes, after clearing denominators, is unique if it exists. A nonzero integer difference could not kill all the orders since one can take arbitrarily large $`\ell`$ for which the density of full retention is positive.

In fact $`o_q\to\infty`$ in relative density without ERH. For a fixed threshold, choose a larger $`Y`$. Among any fixed block $`Y<\ell\le Z`$, the density of primes with at least one failure in (4) is $`O_E(1/Y)`$. The density of primes for which no member of the block divides $`q-1`$ is $`\prod_{Y<\ell\le Z}(1-1/(\ell-1))`$ by Dirichlet's theorem. Let $`Z`$ grow and then $`Y`$ grow.

## 3. The uniform estimate

Use a fixed smooth nonnegative $`w`$ supported in $`(1/2,3)`$ and at least one on $`[1,2]`$. Let $`W=\int w`$. Under Dedekind ERH the prime-ideal explicit formula gives
```math
\sum_q (\log q)w(q/X)\,\#V_\ell^{\mathrm{Fr}_q}
    = X W \,\#(V_\ell/G_{\mathbb Q})
          + O_{E,w}\!\left(\sqrt X\,\ell^{2r+2}\log(2\ell)\right).  \tag{6}
```
Omit all primes in the fixed bad support and $`\ell`$ itself. Here are details of the degree dependence. Take the finite étale algebra whose geometric points are the elements of $`V_\ell`$. Its fields correspond to the orbits and their degrees sum to $`\ell^{2r+2}`$. They are unramified outside the indicated support by good integral reduction of the 1-motive. For a field of degree $`n`$ the local different bound $`e-1+e v_p(e)`$ bounds its log discriminant by $`O_E(n(\log(2\ell)+\log(2n)))`$. The contribution of its zeros to the smooth prime-ideal formula is $`O_w(\sqrt X(\log|\Delta|+n))`$ by ERH, unit-interval zero counts and rapid decay of the Mellin transform. Prime powers and residue degrees above one cost $`O_w(n\sqrt X)`$ by the rational prime-power bound. Removing the ramified support costs $`O_E(n\log(2\ell))`$. The remaining degree-one primes count exactly the fixed points. This is the same prime-ideal argument as in §4 of [`adelic.md`](adelic.md), with this particular permutation representation. The degree of a normal closure is not needed.

Subtract $`\ell^r`$ times the corresponding sum for the rational field, using the **same** weight. Nonnegativity in (3) allows the result to bound the count on the desired interval. Equations (4)–(6) imply
```math
\sum_{\substack{X<q\le2X,\ \ell\mid q-1\\
                     v_\ell(o_q)<v_\ell(q-1)}}\log q
 \ll_E X/\ell^2 + \sqrt X\,\ell^{r+1}\log(2\ell).                 \tag{7}
```
For $`y<\ell\le X^c`$, the summed bound is $`O_E(X/y+X^{1/2+c(r+2)}\log X)=o(X)`$. This proves simultaneous retention in the stated range.

## 4. Prime factors of the shifted primes

For $`X<q\le2X`$ let $`Z(q)`$ count prime divisors of $`q-1`$ in an interval $`(L,X^c]`$, with $`L\ge3`$ and $`c<\alpha`$. Average with weights $`(\log q)w(q/X)`$ over **all** primes in the support, normalized to mass one. Apply the same prime-ideal formula to primitive $`m`$-th roots of unity for $`m`$ a prime in the interval or a product of two distinct such primes. The orbit is transitive of degree $`\varphi(m)`$, with $`\varphi(m)`$ fixed points exactly at $`q\equiv1\bmod m`$. Thus
```math
\Pr(m\mid q-1)=1/\varphi(m)+O_w(X^{-1/2}\log(2X)).
```
This estimate is uniform here. Summing the errors for the second moment costs $`O_w(X^{2c-1/2}\log X)=o(1)`$. With $`A=\sum_{L<\ell\le X^c}1/(\ell-1)`$, independence of the main terms at distinct primes gives
```math
\mathbb E Z=A+o(1),\qquad
               \operatorname{Var} Z\le A+o(1).
```
The first-moment error multiplied by $`A`$ is still $`o(1)`$. If $`L=X^{1/v(X)}`$ with $`v(X)\to\infty`$ as slowly as desired and $`v(X)\le\sqrt{\log X}`$, then $`A\to\infty`$ by Mertens' theorem. Chebyshev's inequality and the majorant imply that only $`o(X/\log X)`$ primes in the dyadic interval have $`Z=0`$. Choose $`v(X)\le\frac12\inf_{X<q\le2X}u(q)`$ as well, so that $`L\ge q^{1/u(q)}`$ there for large $`X`$. Combining with (7) proves (1), first dyadically and then by summing intervals.

For $`L=X^a`$ with fixed $`0<a<c`$, one has $`A\to\log(c/a)>0`$. Take instead a nonnegative nonzero smooth weight supported **inside** $`(1,2)`$. Cauchy–Schwarz gives $`\Pr(Z>0)\ge(\mathbb E Z)^2/\mathbb E Z^2`$, bounded below by a positive constant. Hence a positive proportion of the primes in $`(X,2X]`$ retain some such prime divisor in $`o_q`$, also after any density-zero omissions.

Finally fix $`\beta<a<c<\alpha`$. Each prime $`\ell>X^a`$ can account for at most $`1+X^{1-a}`$ primes $`q`$ in the interval by the progression alone. Thus at least $`\gg_{a,c} X^a/\log X`$ distinct such primes divide the least common multiple in (2), proving the claim.

## 5. Rigidity and the remaining problem

Suppose two rational numbers $`A/B`$ and $`C/D`$, possibly depending on $`X`$, are tested on the same integral tensors $`\Theta_q`$ by
```math
B\Theta_q=A\mathcal R_q,\qquad
               D\Theta_q=C\mathcal R_q .
```
Assume both systems hold outside $`o(X/\log X)`$ exceptions in the interval. Then the least common multiple of the surviving orders divides $`AD-BC`$, without inverting any scalar. By (2), for any fixed $`\gamma<1/(2r+4)`$ and all sufficiently large $`X`$, these numbers must coincide if the logarithms of the absolute numerators and denominators are bounded by $`X^\gamma`$ (use $`\log\max(1,|\cdot|)`$). Overlapping intervals give the same conclusion for successive estimates if their overlap has a fixed positive proportion and the tests hold there with density-one coverage, by applying the proof on a fixed smaller interval.

This result limits the ambiguity in a **common rational** comparison. It gives no construction of that comparison for the modular-symbol tensors. It does not imply that the real leading coefficient divided by the real period and regulator satisfies the finite comparisons. The last implication is still needed for strong BSD.
