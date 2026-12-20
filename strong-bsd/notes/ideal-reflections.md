# Local eigenfunctions for the two reflections of a binary quartic

> [Check of the two measures](split-sign-audit.md). Matching cutoffs does not produce a single continuous test for both constants. Their normalization remains open.

Research note. We compute the leading product of eigenvalues of positive local operators. The finite-place factors are attached to the usual quadratic order of each member of the degree-two pencil. There is a rank-one limit at every place, supported on locally split fibers. The relation of the resulting operators to global rational points is the open step.

## 1. Definitions

Use a minimal integral Weierstrass equation of $`E/\mathbb Q`$ with differential $`\omega=dx/(2y+a_1 x+a_3)`$. Its degree-two map to the $`x`$-line has homogeneous discriminant
```math
F(X,Z)=(a_1 X+a_3 Z)^2 Z^2+
           4 Z(X^3+a_2 X^2 Z+a_4 X Z^2+a_6 Z^3).
```
Write $`n_p`$ for the number of smooth points of the special fiber, $`c_p`$ for the component index, $`b=\Omega_E\prod c_p`$ for the full real period times the component indices. Thus $`n_p/p=L_p(E,1)^{-1}`$ at every prime.

Use the probability measure on $`\mathbb P^1(\mathbb Q_p)`$ induced by a uniform primitive vector $`v\in\mathbb Z_p^2`$. Write $`P_j`$ for conditional averaging given the projective direction modulo $`p^j`$, and $`P_0 f=\langle f\rangle`$ for the full mean. We identify constants with constant functions. For $`0<s<1/2`$, put
```math
w=1-s,\quad z=p^{-s},\quad z'=p^{s-1},\quad
   R=p^{2s-1}=z'/z,\qquad \beta=\frac{1-z^2}{1-(z')^2}.
```
For primitive $`v`$ with $`F(v)\ne0`$, take the quadratic order of discriminant $`F(v)`$. Explicitly take the monic quadratic in $`Y`$ with linear coefficient $`(a_1 X+a_3 Z)Z`$ and constant term $`-Z(X^3+a_2X^2Z+a_4XZ^2+a_6Z^3)`$. It is unchanged up to isomorphism by a unit rescaling of $`v`$. Let $`p^k`$ be its index in the maximal order and $`\chi=1,-1,0`$ according as the algebra splits, is unramified quadratic, or is ramified quadratic. In particular $`2k\le v_p(F(v))`$, and the discriminant of the maximal order must be taken into account even at 2.

Use the local ideal series of [`order-ideals.md`](order-ideals.md) normalized by the local factors for $`\zeta(s)`$ and $`\zeta(2s)`$. Its value is
```math
H_s(v)=(1-z^2)\sum_{j<k,\ j\ge0}(p z^2)^j+(p z^2)^k\frac{1-z^2}{1-\chi z}.
```
In particular the following ratio is exact by local reciprocity, or by summing the finite geometric series:
```math
W_s=\frac{H_s}{H_{1-s}}
     =\beta R^{-k}\frac{1-\chi z'}{1-\chi z}.                     \tag{1}
```
The finitely many directions with $`F=0`$ have measure zero. All weight functions may be defined arbitrarily there.

Use the angular transform
```math
D_s=P_0+\beta\sum_{j\ge1} R^j(P_j-P_{j-1}),\qquad
                         K_{p,s}g=D_s(W_s g).                     \tag{2}
```
Thus $`D_s`$ fixes constants. Its coefficients in the expansion by $`P_j`$ are $`1-\beta R`$ for $`j=0`$ and $`\beta(1-R)R^j`$ for $`j\ge1`$, all positive. We will use the eigenvalue $`\nu_p(s)`$ tending to a strictly positive limit at $`s=0`$.

### Why these operators arise

For a locally constant angular $`f`$, extend it by homogeneity as $`\|v\|_p^{-2w}f([v])`$, with the maximum norm. Use the additive Fourier transform with pairing $`\det(v,h)`$, character of conductor $`\mathbb Z_p`$, and self-dual Haar measure giving $`\mathbb Z_p^2`$ volume one. On primitive $`h`$, its angular part equals $`\beta^{-1}D_s f`$. Indeed integrating the character over a fiber of primitive vectors in one direction modulo $`p^j`$, $`j\ge1`$, gives zero at frequencies of denominator $`>p^j`$. At denominator $`p^j`$ the primitive integral on $`P_j-P_{j-1}`$ equals $`p^{-j}(P_j-P_{j-1})f(h)`$, by summing over the primitive scalars. In detail the finite kernel on a primitive representative $`u`$ is
```math
p^{-2j}\big(p^j\mathbf1_{p^j\mid\det(u,h)}
                     -p^{j-1}\mathbf1_{p^{j-1}\mid\det(u,h)}\big).
```
Summing this over the projective directions on a mean-zero depth-$`j`$ function gives the stated factor. Lower denominators have zero integral for this component. The radial shell multiplies this by $`p^{2j(1-w)}`$, giving $`R^j`$. The constant component has angular multiplier $`(1-p^{-2w})/(1-p^{-2+2w})=\beta^{-1}`$ by summing shells. This proves the assertion first for locally constant data, then gives (2) by the convergent extension below.

In the two-variable sum of [`ideal-mean.md`](ideal-mean.md), the order equation sends $`(w,s)`$ to $`(w+2s-1,1-s)`$. A depth-$`j`$ factor $`p^{-js}`$ in an angular increment becomes $`p^{-j(s+2w-1)}`$ under the unnormalized symplectic transform, which sends $`w`$ to $`1-w`$. On $`w+s=1`$ these two parameter changes agree. In particular (2) transforms the input $`H_s g/H_{1-s}`$ with the normalization fixing constants. No simultaneous global functional equation is assumed.

## 2. Fixed places at the endpoint

The operators $`K_{p,s}`$ on continuous functions are compact and tend in operator norm, for each $`p`$, to
```math
K_{p,0}g=\langle W_0 g\rangle,\qquad
      W_0(v)=\frac{2p^k}{1+p^{-1}}\,\mathbf1_{\{\chi=1\}}.         \tag{3}
```
Indeed (1) gives the pointwise limit, and $`0\le W_s\ll_p |F|_p^{-1/2}`$. Since $`F`$ has simple roots over the algebraic closure, in a sufficiently small neighborhood of each local root this majorant is bounded by a constant times inverse square root of distance, and it is bounded elsewhere. It follows by summing annuli that $`\|P_j W_s\|_\infty\ll_p p^{j/2}`$. For sufficiently small $`s`$ this gives a uniformly convergent series of finite-rank operators in (2). Its nonconstant part tends to zero since $`\beta\to0`$, and dominated convergence gives the norm limit of the mean.

The simple nonzero eigenvalue at zero continues for small $`s`$ by a spectral projection around that eigenvalue. Its eigenfunction, normalized to have mean one, tends uniformly to one and is positive for small positive $`s`$. Positivity and the nonzero $`P_0`$ coefficient show that this eigenvalue is the spectral radius, also by comparing the absolute value of any eigenfunction with a multiple of the positive one. We obtain
```math
\boxed{\displaystyle
        \nu_p(0)=\frac{c_p n_p/p}{(1+p^{-1})^2}.}                 \tag{4}
```
To see this, in the affine $`x`$-coordinate the probability measure is
$`dx/((1+p^{-1})\max(1,|x|_p)^2)`$, by pushing forward primitive vectors. On a split fiber $`p^k=|F(v)|_p^{-1/2}=\max(1,|x|_p)^2|F(x,1)|_p^{-1/2}`$. The integral of $`2|F(x,1)|_p^{-1/2}`$ on the split set is exactly $`\int_{E(\mathbb Q_p)}|\omega|_p`$ by the two branches. This is $`c_p n_p/p`$ by smooth disks and translation. This derivation covers bad primes and 2 without imposing any good reduction assumption on the pencil.

## 3. Uniform estimate at good primes

For all sufficiently large good $`p`$ and $`0\le s\le\epsilon=1/32`$,
```math
\boxed{\displaystyle
          \nu_p(s)=1-\frac{a_p z}{p}-\frac{z^2}{p}
                                      +O(p^{-3/2+2\epsilon}).}    \tag{5}
```
The second term of the operator expansion is needed even to obtain the coefficient of $`1/p`$.

For the proof, all implied constants below are uniform. The roots of $`F`$ modulo $`p`$ are simple. At most four residue directions contain a root. In each of these, conditional on $`v_p(F)\ge j\ge1`$, the excess valuation has geometric tail $`p^{-a}`$ for excess at least $`a`$, by the unit derivative. Thus
```math
\|P_j W_s\|_\infty\ll p^{\lfloor j/2\rfloor}\quad(j\ge1),
    \qquad \langle(P_j W_s)^2\rangle\ll j+1.                      \tag{6}
```
Indeed $`W_s\ll p^{\lfloor v_p(F)/2\rfloor}`$ uniformly from (1), and on a root disk modulo $`p^j`$ its mean is bounded by summing that geometric tail. The $`O(p^{-i})`$ probability of valuation $`i<j`$ contributes $`O(1)`$ each to the second bound. These bounds hold for $`H_s`$ too, since $`H_{1-s}=1+O(p^{-1+2\epsilon})`$ uniformly in $`k,\chi`$, by its geometric series with ratio $`R`$.

Write $`M_s=\langle W_s\rangle`$. The $`m=2`$ case of (1) in the ideal mean note gives the exact mean $`\langle H_s\rangle=1-a_p z/(p+1)`$, since $`H_s`$ is the ideal series times $`(1-z)(1-z^2)`$. This extends to $`s=0`$ by domination. On nonroot directions the difference of $`W_s`$ and $`H_s`$ is
```math
-\chi z'(1+\chi z)+O((z')^2).
```
The sum of $`\chi`$ over these projective residues equals $`-a_p`$, by counting the double cover, and all but at most four directions are included. The mean absolute contribution of the root directions to $`W_s-H_s`$ is $`O(p^{-2+2\epsilon})`$, using (6) at $`j=1`$ and the uniform estimate on $`H_{1-s}`$. As $`z z'=1/p`$, this proves
```math
M_s=1-a_p z/p-1/p+O(p^{-3/2+2\epsilon}).             \tag{7}
```

Put $`N_s=D_s-P_0`$ and $`Ag=N_s(W_s g)`$. The operator norm on continuous functions is $`O(p^{-1+4\epsilon})`$ by (6) and summation of $`R^j p^{\lfloor j/2\rfloor}`$. Since $`M_s=1+O(p^{-1/2})`$, the isolated eigenvalue of $`P_0 W_s`$ is uniformly separated from zero with spectral projection of bounded norm. Here $`P_0 W_s`$ as an operator denotes $`g\mapsto\langle W_s g\rangle`$. Thus a simple eigenvalue $`\nu=M_s+O(\|A\|)`$ persists uniformly, with normalized positive eigenfunction $`g=1+O(\|A\|)`$. Equivalently, expand the resolvent by a geometric series on the fixed circle of radius $`1/4`$ around $`M_s`$. By (2) we have $`\nu=\langle W_s g\rangle`$ and $`g=1+\nu^{-1}Ag`$, hence
```math
\nu=M_s+M_s^{-1}\langle W_s N_s W_s\rangle
                                         +O(p^{-2+8\epsilon}).   \tag{8}
```

For the second term,
```math
\langle W_s N_s W_s\rangle
            =\beta\sum_{j\ge1} R^j
                 \langle((P_j-P_{j-1})W_s)^2\rangle .
```
This uses the finite conditional expectations at each depth, so no global $`L^2`$ assumption on $`W_0`$ is needed. Depths at least two contribute $`O(p^{-2+4\epsilon})`$ by (6). At depth one, outside at most four residues we have $`P_1 W_s=1+\chi z+O(p^{-1+\epsilon})`$; on the remaining directions $`P_1 W_s\ll1`$. Therefore its variance is $`z^2+O(p^{-1+2\epsilon})`$, using $`\langle\chi\rangle^2=O(p^{-1})`$ for the residue character extended by zero. Multiplication by $`\beta R`$ gives
```math
\langle W_s N_s W_s\rangle
                        =(1-z^2)/p+O(p^{-2+4\epsilon}).
```
Equations (7) and (8) now prove (5).

## 4. The product at the central point

Since $`L_p(E,1+s)^{-1}=1-a_p z/p+z^2/p`$ at good primes, (5) gives
```math
V(s)=\prod_p\frac{\nu_p(s)L_p(E,1+s)}{(1-p^{-1-2s})^2}
```
converging absolutely and uniformly for sufficiently small $`s\ge0`$. By (4),
```math
V(0)=\zeta(2)^2\prod_p c_p.
```
Let $`r`$ be the analytic rank and $`C_E=L^{(r)}(E,1)/r!`$. The regularized product
```math
\mathcal V_f(s)=\frac{V(s)}{L(E,1+s)\zeta(1+2s)^2}
          \sim 4\zeta(2)^2\,\frac{\prod_p c_p}{C_E}\,s^{2-r}       \tag{9}
```
uses just the ordinary analytic continuation of the elliptic function. If the prime-cutoff Euler product converges to $`L(E,1+s)`$ for fixed small $`s>0`$, as under the analytic inputs of [`lattice.md`](lattice.md) §5, then $`\mathcal V_f(s)`$ is the ordinary product $`\prod_p\nu_p(s)`$ in that order. The regularized definition itself does not require that convergence.

At infinity with the symplectic Fourier convention $`\exp(-2\pi i\det(v,h))`$, the even homogeneous angular kernel at $`w=1-s`$ is
```math
\frac{\Gamma(2s)\cos(\pi s)}{(2\pi)^{2s}}
                    |\det(u,v)|^{-2s}\,d\theta_v .
```
Here $`u,v`$ are unit directions on the full unit circle. This follows by the radial cosine integral. Use $`\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)`$ and $`g_0=\Gamma_{\mathbb R}(1-s)/\Gamma_{\mathbb R}(s)`$. Multiply the input by
```math
|F(v)|^{s-1/2}\left(\mathbf1_{F(v)>0}
                        +\tan(\pi s/2)\mathbf1_{F(v)<0}\right)
```
and divide the output by $`g_0`$. The two relative weights are the real quadratic gamma factors after the quotient by the trivial zeta, using the reflection formula. As $`s\downarrow0`$, the operator times $`s^2`$ converges on continuous even functions in operator norm to
```math
g\mapsto\int_{F(v)>0}|F(v)|^{-1/2} g(v)\,d\theta_v .
```
Indeed the radial coefficient is asymptotic to $`1/(2s)`$, $`g_0\sim s/2`$, and near a zero of $`F`$ the worst singularity from the product of the angular and quartic kernels is integrable uniformly for small $`s`$. More precisely the quartic factors converge in $`L^{3/2}`$ by the simple roots, and the angular factors tend to one in $`L^3`$ uniformly under rotation. Approximation by continuous kernels gives compactness at fixed small positive $`s`$. The limiting mass equals $`\Omega_E`$, by the two signs on the circle and the change to the affine coordinate as in (4). Thus the positive real eigenvalue $`\nu_\infty(s)\sim\Omega_E/s^2`$. In particular
```math
\boxed{\displaystyle
      \lim_{s\downarrow0}\frac{s^r}{4\zeta(2)^2}
              \nu_\infty(s)\mathcal V_f(s)=\frac b{C_E}.}         \tag{10}
```
The normalizations used for the finite and infinite operators are explicit. A global Poisson summation formula matching these normalizations would require further factors from the radial summation. Formula (10) alone is a local calculation.
