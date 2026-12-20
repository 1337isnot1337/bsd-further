# A sum of split torus integrals with no height cutoff

> [Check of the period calculation](pair-period-audit.md). The cutoff differences in the numerical examples give no rigorous error bounds.

Calculation. A kernel on pairs gives an ordinary height weight at infinity and singles out the rational fibers through its finite Euler factors. The condition on the pair is just distinctness and avoidance of the branch locus. There is no prescribed test for a rational lift and no height cutoff in the sum. The prime products are taken for **each rational pair** before summing. This order of operations is important.

## 1. Statement

Use the minimal quartic $`F`$ of [`ideal-reflections.md`](ideal-reflections.md) with $`E/\mathbb Q`$ of positive algebraic rank $`r`$, torsion order $`d`$, regulator $`R_E`$ in the canonical logarithmic $`x`$-height, and $`b=\Omega_E\prod_p c_p`$. Assume rank equality and the elliptic prime estimate of §5 in [`split-sign.md`](split-sign.md). Write $`C_E=L^{(r)}(E,1)/r!`$.

Let $`G=\operatorname{PGL}_2`$ and $`T`$ be its diagonal torus. For $`g\in G(\mathbb Q)`$ put
```math
F^g(X,Z)=F(g(X,Z)^{\mathsf t})/\det(g)^2,\qquad
                f_g(t)=F^g(t,1)/t^2.
```
Use the vectors $`(1,0),(0,1)`$ at $`\infty,0`$, respectively. A star on a sum excludes $`F^g(\infty)F^g(0)=0`$. Use the local functions $`U_v(a,s)=|a|_v^{s-1/2}G_v(a,s)`$ of (1) in [`triple-orbit.md`](triple-orbit.md), with the real and finite quadratic gamma factors specified there. For small $`s>0`$, define
```math
\begin{split}
    J_v(g,s)&=\int_{\mathbb Q_v^\times} U_v(f_g(t),s)
                                      \frac{dt}{|t|_v},\\
    z&=p^{-s},\quad z'=p^{s-1},\quad R=z'/z,\quad
    \beta_p=\frac{1-z^2}{1-(z')^2},\quad a_p^*=\frac{1-R}{1-z^2},
       \qquad m_p=\frac{1-p^{-1-s}}{1-p^{s-1}},\\
    c_p^*(s)&=\frac{1-p^{-1-2s}}{1-p^{-1}}\,m_p^{-2}
                            (1+p^{-1})\beta_p^3(a_p^*)^2,\\
    \mathcal P_s(g)&=\frac{J_\infty(g,s)}{4\zeta(2)^2s}
                              \lim_{X\to\infty}\prod_{p\le X}c_p^*(s)J_p(g,s).
 \end{split}                                                       \tag{1}
```
Here $`dt`$ gives $`\mathbb Z_p`$ measure 1 and is usual Lebesgue measure at infinity. All integrals are absolutely convergent. Right multiplication by a diagonal element just rescales $`t`$, so these are functions on $`G/T`$. Each factor is positive, but the limit of the product can be zero. We prove
```math
\boxed{\displaystyle
 \lim_{s\downarrow0} s^{2r}\!
       \sum_{g\in G(\mathbb Q)/T(\mathbb Q)}^{*}\mathcal P_s(g)
            =\frac14\left(\frac{\pi}{2}\right)^r
                              \frac b{C_E}\frac{d^2}{R_E}.}        \tag{2}
```
The series converges for every sufficiently small positive $`s`$. The sum on the left is indexed by ordered distinct rational directions on a projective line. The integrand is one quadratic gamma factor on the multiplicative group at each place. We have not evaluated the sum independently via a global trace or unfolding.

## 2. Local change of variables

Write $`u,v`$ for the columns of a rational representative of $`g`$, and choose them primitive integral separately using the right torus. For any place $`\ell`$ put
```math
L_\ell(u_1,u_2)=\int_{\mathbb P^1(\mathbb Q_\ell)}
       U_\ell(F(x),s)|[u_1,x][u_2,x]|_\ell^{-2s}\,d\lambda_\ell(x).
```
As in §2 of the triple note, use unit representatives at infinity, primitive at finite places, and the determinant brackets. The measures in the affine chart are $`d\lambda_p=dx/\max(1,|x|_p)^2`$ and $`d\lambda_\infty=dx/(1+x^2)`$. Use the original columns, without normalizing them, in the brackets. Simple roots and Hölder as there give absolute convergence for sufficiently small $`s`$, uniformly on unit columns at each fixed place. Changing coordinate to $`x=[t u+v]`$ gives
```math
L_\ell(u,v)=|\det g|_\ell^{-2s} J_\ell(g,s).              \tag{3}
```
In fact the Jacobian before projective normalization supplies $`|\det g|_\ell`$, the two brackets supply $`|\det g|_\ell^{-4s}|t|_\ell^{-2s}`$, and the quartic supplies $`|\det g|_\ell^{2s-1}`$. The powers of the norm of $`tu+v`$ cancel since $`4(s-1/2)-4s=-2`$. Inserting $`t^{-2}`$ in the quadratic argument then produces $`dt/|t|_\ell`$. The determinant powers cancel globally by the product formula.

At the real place one obtains
```math
s L_\infty(u,v)=(\Omega_E+o(1))\,(\|u\|_2\|v\|_2)^{-2s},     \tag{4}
```
uniformly in the columns. On the projective circle $`s U_\infty(F(x),s)`$ tends in $`L^{3/2}`$ to $`2\mathbf1_{F(x)>0}|F(x)|^{-1/2}`$ by the gamma ratios. For unit columns the determinant powers tend to one in $`L^3`$ uniformly by Hölder and rotation invariance, even when the directions approach one another. The two branches give the indicated period.

## 3. The finite kernel on distinct directions

Use projective probability $`\mu_p`$, and write
```math
k_y(x)=\frac{(1+p^{-1})(1-R)}{1-p^{2s-2}}\,
                         |[y,x]|_p^{-2s},\qquad
      W(x)=\beta_p U_p(F(x),s).
```
The kernel $`k_y`$ gives $`D_s`$ of the reflections note, with $`D_s1=1`$. Suppressing the prime in the expectation, set
```math
V_p(u,v)=\langle W k_u k_v\rangle
                       =(1+p^{-1})\beta_p^3(a_p^*)^2 L_p(u,v).              \tag{5}
```
Each of the two kernels contributes $`(1+p^{-1})\beta_p a_p^*`$ before its distance factor. Changing the single measure via $`d\lambda_p=(1+p^{-1})d\mu_p`$ cancels just one of the two factors $`1+p^{-1}`$. Let $`g_p`$ now denote the positive angular eigenfunction of projective mean one at $`s`$, and $`\nu_p`$ its eigenvalue. Put
```math
A_p(u,v)=\frac{1-p^{-1-2s}}{1-p^{-1}}\,
                   \frac{V_p(u,v)}{\nu_p\,g_p(u)g_p(v)} .
```
For sufficiently large good $`p`$, $`0<s\le1/32`$, we have
```math
\begin{array}{ll}
 A_p(u,v)=1+O(p^{-3/2+8s}),&p\nmid [u,v],\\
 A_p(u,v)=1+O(\min(1,s\log p)\,p^{-1+8s}),&\text{all }u,v .
 \end{array}                                                       \tag{6}
```
At every fixed prime, $`A_p\to1`$ uniformly. In this paragraph and below $`u,v`$ in finite estimates use primitive representatives.

To prove (6), write $`N_s=D_s-P_0`$, $`M=\langle W\rangle`$. From the uniform estimates (6)–(8) of the reflections note,
```math
M-\nu_p=-(1-z^2)/p+O(p^{-3/2+2s}),\quad
     \|N_s W\|_{\rm op}\ll \beta_p p^{-1+4s},\quad
     \|g_p-1\|_\infty\ll \beta_p p^{-1+4s}.
```
Here $`N_s W`$ means multiplication by the weight followed by $`N_s`$. In particular
```math
(D_s W)(u)=\nu_p g_p(u)+M-\nu_p+O(\beta_p^2p^{-2+8s}).
```
This follows by applying the operator to $`1-g_p`$, whose weighted mean is $`M-\nu_p`$. Expand
```math
V_p(u,v)=(D_s W)(u)+(D_s W)(v)-M
                           +\langle W(k_u-1)(k_v-1)\rangle .      \tag{7}
```
Outside its own depth-one disk $`|k_u-1|\ll\beta_p p^{-1+2s}`$. Also $`\langle W|k_u-1|\rangle\ll\beta_p p^{-1+4s}`$ by summing the positive conditional-average expansion of $`D_s`$ as in the operator norm estimate. When the two disks are disjoint the last term of (7) is $`O(\beta_p^2p^{-2+6s})`$. The rest of (7) is $`\nu_p g_p(u)g_p(v)+M-\nu_p+O(\beta_p^2 p^{-2+8s})`$. Since $`\nu_p=1+O(p^{-1/2})`$, multiplication by the displayed scalar in $`A_p`$ gives the first bound.

For arbitrary pairs, Cauchy–Schwarz bounds the last term by the supremum of $`\langle W(k_y-1)^2\rangle`$. This is $`O(\beta_p^2 p^{-1+8s})`$. Indeed on depth exactly $`j\ge1`$ one has $`p^{2sj}-1\le j\beta_p p^{2sj}`$ and the weighted measure of depth at least $`j`$ is $`O(p^{-j+\lfloor j/2\rfloor})`$ by (6) of the reflections note. Summing separately over even and odd depths proves the stated bound. This and the operator estimates give the second bound of (6), using $`\beta_p\ll\min(1,s\log p)`$. At a fixed prime use $`W\ll_p|F|_p^{-1/2}`$ and uniform $`L^3`$ convergence of the two kernel factors together, as at the real place, followed by (3)–(4) in the reflections note.

## 4. Prime limit first, then the sum

For a fixed rational nonbranch direction put
```math
B_s(u)=\lim_{X\to\infty}
                               \prod_{p\le X} g_p(u)/m_p .
```
This limit exists for every sufficiently small fixed $`s>0`$. If $`F(u)`$ is nonsquare the answer is zero. Indeed (3) in the split-sign note leaves an absolutely summable logarithmic error away from the finitely many exceptional primes. For the nonprincipal primitive quadratic character $`\chi_u`$ the sum of $`(1-\chi_u(p))/p`$ diverges as in §3 of that note. Each logarithmic loss is at least $`(1-\chi_u(p))(p^s-p^{-s})/p`$. For $`F(u)`$ split, the factors at ordinary unit primes have absolutely summable logarithms and the finitely many remaining factors are strictly positive.

Write $`H=h(u)+h(v)`$, $`h(u)=\log\|u\|_\infty`$ in the ordinary integer maximum norm. Then for distinct split directions, with $`A_s^*(u,v)=\prod_p A_p(u,v)`$,
```math
\left|\log[B_s(u)B_s(v)A_s^*(u,v)]\right|
                   \le o(1)+O_E(s(1+H)^{1/2}).                   \tag{8}
```
In fact the logarithms away from primes of $`F(u)F(v)[u,v]`$ tend to zero with a summable majorant independent of the directions, by (6) and §2 of the split-sign note. Fixed exceptional primes have uniform convergence too. All other log contributions are bounded in absolute value by
```math
O_E\left(s\sum_{p\mid F(u)F(v)[u,v]}
                        \frac{\log p}{p^{1-8s}}\right).
```
Since the sum of $`\log p`$ here is $`O_E(1+H)`$, split at $`1+H`$, using $`p^{-1+8s}\le p^{-3/4}`$. The lower portion is $`O((1+H)^{1/4}\log(2+H))`$ even summing over integers and the upper portion is $`O_E((1+H)^{1/4})`$, proving (8). This also proves absolute convergence of $`A_s^*`$ for each pair, whether split or not.

Now (3)–(6) and the elliptic prime estimate give, on the split pairs,
```math
\mathcal P_s(g)=
      (1+o(1))\frac b{C_E}\,s^{-r}
       e^{-2sH} B_s(u)B_s(v) A_s^*(u,v),                          \tag{9}
```
with uniform relative error. Here the prime product of the eigenvalues is (9) in the reflections note, which is an ordinary product for fixed small $`s>0`$ under that prime estimate. The real maximum and Euclidean norms differ by a bounded ratio. On all other pairs $`\mathcal P_s(g)=0`$. The prime limit thus effects an exact selection at each fixed small $`s`$. This does not justify exchanging the sum over all directions with the prime limit.

By (8)–(9) the sum converges. Indeed $`s(1+H)^{1/2}\le \epsilon s H+O_\epsilon(s)`$ for every fixed $`\epsilon>0`$. Each split direction contributes two rational points differing by negation with the same height up to the bounded comparison of $`h`$ and the canonical logarithmic $`x`$-height. Thus for any fixed $`\alpha>0`$
```math
\sum_{u\ \mathrm{split,\ nonbranch}} e^{-\alpha s h(u)}
               \sim\frac{d}{2\sqrt{R_E}}
                           \left(\frac{\pi}{\alpha s}\right)^{r/2}.
```
The diagonal contributes order $`s^{-r/2}`$ to the square, negligible for positive rank. Squeezing (9) by exponents $`2\pm\epsilon`$ and letting $`\epsilon`$ tend to zero proves (2).

## 5. Comparison with the triple

Under the stated analytic inputs, (2) and (3) in the triple note give
```math
\lim_{s\downarrow0}
        4\left(\frac2\pi\right)^r
        \frac{\displaystyle\sum_{g\in G(\mathbb Q)/T(\mathbb Q)}^*
                                        \mathcal P_s(g)}
             {\displaystyle\left(\prod_v^{\mathrm{reg}}
                                     I_v(s)\right)^{2/3}}
           =\frac{C_E d^2}{b R_E}.                               \tag{10}
```
This time the integrands in the numerator are carried by the rational translates of the split torus, and (1) sums over its different placements. The denominator uses the integral over the ambient group. An independent evaluation of (10) as the order of Sha is missing. In particular (8) of the triple note only applies to a product at one fixed rational argument before integration. It cannot be applied inside (1).

There is a direct obstruction to exchanging the first limit and the sum. For any finite prime cutoff, fixed small $`s>0`$, the local brackets in primitive directions are at most one in norm, and the remaining local weights are positive with positive integral. At the real place the analogous lower bound has the factors $`\|u\|_2^{-2s}\|v\|_2^{-2s}`$. One must also track the determinant in (3) at a finite cutoff. Take $`u`$ any fixed primitive nonbranch vector, $`v=v_0+n u`$ with $`[u,v_0]=1`$. The determinant is one everywhere, all vectors are primitive, and only finitely many branch exceptions occur. Consequently even this one-parameter part of the finite-cutoff sum dominates a positive constant times $`\sum_{n\ge1}n^{-2s}`$. The prime limit is essential for finiteness.
