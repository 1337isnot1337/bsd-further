# A triple of quadratic gamma factors on a binary quartic orbit

> [Check of the two measures](split-sign-audit.md). Matching cutoffs does not produce a single continuous test for both constants. Their normalization remains open.

Calculation. Here is a regularized orbital integral with leading coefficient $`(b/C_E)^3`$. Its integrand has value **one** on every rational triple off the branch locus, with the regularization specified below. This pointwise assertion supplies no summable global formula. The contrast between the local integrals and the rational values is important for a possible unfolding.

## 1. The integral

Let $`F`$ be a separable binary quartic over $`\mathbb Q`$. Suppose $`Y\colon y^2=F(x,1)`$ gives an everywhere locally soluble genus-one curve with Jacobian $`E`$, with $`dx/y`$ corresponding to a minimal differential $`\omega`$ of $`E`$. The quartic in [`ideal-reflections.md`](ideal-reflections.md) is an example. With a rational degree-two line bundle on an everywhere locally soluble torsor, the system is a double cover of $`\mathbb P^1`$ and one can scale a quartic model by a rational square to arrange this differential. Indeed the trace-zero part of the double-cover algebra is $`\mathcal O(-2)`$ by degree, and a choice of generator in an affine chart gives the equation. Write $`r`$ for the analytic rank, $`C_E=L^{(r)}(E,1)/r!`$ and $`b=\Omega_E\prod_p c_p`$.

Let $`a`$ be a nonzero scalar at a place $`v`$. For a finite place use the local quadratic algebra of squareclass $`a`$, with $`\chi=1,-1,0`$ for split, unramified field and ramified field. Let $`d_a`$ generate the discriminant ideal of its maximal order. Put
```math
\begin{split}
  G_p(a,s)&=|d_a|_p^{1/2-s}
        \frac{1-\chi p^{s-1}}{1-\chi p^{-s}},\\
  G_\infty(a,s)&=\frac{\Gamma_{\mathbb R}(s+\epsilon_a)}
                         {\Gamma_{\mathbb R}(1-s+\epsilon_a)},\qquad
           \epsilon_a=\mathbf1_{a<0},\\
  U_v(a,s)&=|a|_v^{s-1/2}G_v(a,s).
 \end{split}                                                       \tag{1}
```
At the real place $`\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)`$. Use the ordered reference triple $`\infty,0,1`$ with vectors $`(1,0),(0,1),(1,1)`$. For $`g\in\operatorname{PGL}_2(\mathbb Q_v)`$ write
```math
F^g(u)=F(g u)/\det(g)^2
```
using column vectors and any matrix representative. The integral is
```math
I_v(s)=\int_{\operatorname{PGL}_2(\mathbb Q_v)}
                \prod_{i=\infty,0,1} U_v(F^g(i),s)\,dg .          \tag{2}
```
Use the Haar measure in the three affine image coordinates $`x_1,x_2,x_3`$ given by
```math
dg=\frac{dx_1\,dx_2\,dx_3}
                   {|(x_1-x_2)(x_2-x_3)(x_3-x_1)|_v}.
```
The three distinct images determine $`g`$ uniquely. The displayed measure is invariant under a common fractional linear change by its derivative and the difference formula. Use ordinary Lebesgue measure and $`\mathbb Z_p`$ of volume 1. Poles of the coordinates and zeros of the quartic are null sets. No stabilizer quotient or factor of $`3!`$ occurs in (2).

For small $`s>0`$ these integrals are absolutely convergent. With the Euler regularization defined in §3,
```math
\boxed{\displaystyle
            \lim_{s\downarrow0}s^{3r}\prod_v^{\rm reg} I_v(s)
                                 =\left(\frac b{C_E}\right)^3 .}    \tag{3}
```
The calculation uses analytic continuation and the functional equation of the Riemann zeta function and continuation of $`L(E,s)`$. It uses no rank equality or BSD formula.

## 2. Cubes of the angular operators

For three distinct projective directions take representatives $`v_i`$, either unit vectors at infinity or primitive integral vectors at $`p`$. Write $`[v_i,v_j]=\det(v_i,v_j)`$. Since the reference determinants are units of absolute value 1, comparison of the three determinants gives
```math
\prod_i U_v(F^g(i),s)
       =\prod_i U_v(F(v_i),s)
                   \prod_{i<j}|[v_i,v_j]|_v^{1-2s}.               \tag{4}
```
Indeed each scaling in $`F^g(i)/F(v_i)`$ is a square, and their product is $`\prod_{i<j}[v_i,v_j]^{-2}`$. In the affine chart put
$`d\lambda_p=dx/\max(1,|x|_p)^2`$ and $`d\lambda_\infty=dx/(1+x^2)`$. Thus $`d\lambda_p=(1+p^{-1})d\mu_p`$ with $`\mu_p`$ the projective probability, and $`d\lambda_\infty`$ is arc length on the circle modulo sign. The norms from passing to the $`v_i`$ cancel in the Haar measure, so
```math
I_v(s)=\int\prod_i U_v(F(v_i),s)
            \prod_{i<j}|[v_i,v_j]|_v^{-2s}\prod_i d\lambda_v(v_i). \tag{5}
```

Let $`T_v`$ have kernel $`|[v,u]|_v^{-2s}`$ with respect to the measure $`U_v(F(u),s)d\lambda_v(u)`$. It is symmetric on the corresponding $`L^2`$ space. It is Hilbert–Schmidt for sufficiently small $`s>0`$. At each fixed place the weight is bounded up to an $`s`$-dependent constant by $`|F|_v^{-1/2}`$, which belongs to $`L^{3/2}(d\lambda_v)`$ by simple roots. The sixth power of the distance kernel is integrable for $`12s<1`$ by the smooth local coordinates. Hölder gives the claim. Thus (5) is the trace of $`T_v^3`$, absolutely convergent by Cauchy–Schwarz for kernels. Equivalently truncate the nonnegative kernels at finite height, then use monotone convergence for (5) and Hilbert–Schmidt convergence for the trace.

To match the operator in [`ideal-reflections.md`](ideal-reflections.md) put
```math
\beta_p=\frac{1-p^{-2s}}{1-p^{-2+2s}},\qquad
   a_p^*(s)=\frac{1-p^{2s-1}}{1-p^{-2s}},\qquad
   a_\infty^*(s)=\frac{\Gamma_{\mathbb R}(2s)}
                           {\Gamma_{\mathbb R}(1-2s)} .
```
Normalize $`K_p=\beta_p^2 a_p^* T_p`$ and $`K_\infty=a_\infty^* T_\infty`$. For the equation of that note, $`W_s=\beta_p U_p(F,s)`$, since the index $`p^k`$ satisfies $`|F|_p=|d_a|_p p^{-2k}`$. On projective probability $`D_s`$ has kernel
```math
d_s |[v,u]|_p^{-2s},\qquad
    d_s=\frac{(1+p^{-1})(1-p^{2s-1})}{1-p^{2s-2}}.
```
This follows by expanding the distance power as a sum of coincidence indicators of depths $`j`$ and using $`\mu_p\{\text{coincidence to depth }j\}=p^{1-j}/(p+1)`$ for $`j\ge1`$. Thus $`K_p=D_s W_s`$. At infinity the radial cosine integral of §4 there, with the extra factor two for quotient by sign, is $`a_\infty^*`$ by the gamma identities. The real ratio in (1) is exactly the input weight used there. In particular
```math
\operatorname{tr}K_p^3=(\beta_p^2a_p^*)^3 I_p,\qquad
 \operatorname{tr}K_\infty^3=(a_\infty^*)^3 I_\infty .             \tag{6}
```

The same local estimates apply to any $`F`$ of §1. At almost every prime it gives a smooth double cover model, and the degree-two local average and all good prime estimates of the cited note apply to it. At the remaining primes define $`W_s=\beta_p U_p(F,s)`$ directly. Then (3) of that note holds with $`p^k`$ on the split set replaced by $`|F|_p^{-1/2}`$, by (1). Its integral (4) is unchanged by local solubility and the normalization of $`dx/y`$. This also handles any denominators in $`F`$. At the real place the same two-branch integral gives $`\Omega_E`$. The positive continuous eigenfunctions there give $`L^2`$ eigenfunctions. Conversely at fixed small $`s`$, a nonzero $`L^2`$ eigenfunction has a continuous representative by applying the integral operator once, since the kernel rows vary continuously in weighted $`L^2`$ by the same Hölder estimate and translation continuity. Thus the spectral radii agree.

## 3. The convergent ratio and normalization

Let $`\nu_v(s)`$ denote the positive principal eigenvalue of $`K_v`$ for small positive $`s`$. We claim
```math
\prod_v \frac{\operatorname{tr}K_v^3}{\nu_v(s)^3}
                                                 \longrightarrow1
                      \qquad(s\downarrow0) .                       \tag{7}
```
At a fixed place this follows by rank-one convergence in Hilbert–Schmidt norm, multiplying the real operator by $`s^2`$. For instance move the square roots of the weights to the two sides of the kernel on the fixed projective measure. The square of the resulting kernel is dominated by a constant times
```math
|[v,u]|^{-4\epsilon}|F(v)F(u)|^{-1/2},
         \qquad \epsilon=1/32,
```
with the continuous choice of representatives in charts and the local absolute value. This is integrable by Hölder as in §2.

For uniformity at good primes, work on $`L^2(W_s d\mu_p)`$, where the kernel of $`K_p`$ is $`d_s|[v,u]|_p^{-2s}`$. Subtract the rank-one kernel $`d_s`$. The squared Hilbert–Schmidt norm of the difference is
```math
\begin{split}
 &\ll\sum_{j\ge1}p^{4\epsilon j}
   \iint_{|[v,u]|_p\le p^{-j}} W_s(v)W_s(u)\,d\mu_p(v)d\mu_p(u)\\
 &=\sum_{j\ge1}p^{4\epsilon j}\frac{p^{1-j}}{p+1}
                         \langle(P_j W_s)^2\rangle
   \ll p^{-1+4\epsilon},
 \end{split}
```
where the equality refers to the sum in the first line. We used (6) in [`ideal-reflections.md`](ideal-reflections.md). The sum of squares of all eigenvalues except the leading one is therefore $`O(p^{-1+4\epsilon})`$, by optimal rank-one approximation. Indeed the largest eigenvalue has modulus separated from the rest by the same approximation and its asymptotic to one. The absolute sum of their cubes is $`O(p^{-3/2+6\epsilon})`$, summable. This proves (7). Squaring instead of cubing would not give a summable bound by this argument.

We now specify the regularization in (3). In (6) take the absolutely convergent trace ratios in (7), take the product of the $`\nu_p`$ by (9) of the same note, and interpret the scalar products by the Riemann zeta function:
```math
\prod_p^{\rm reg}\beta_p=\frac{\zeta(2-2s)}{\zeta(2s)},
      \qquad
          a_\infty^*\prod_p^{\rm reg}a_p^*
              =\frac{\Gamma_{\mathbb R}(2s)\zeta(2s)}
                      {\Gamma_{\mathbb R}(1-2s)\zeta(1-2s)}
              =1 .
```
Thus
```math
\prod_v^{\rm reg} I_v(s)
    =\left[\left(\frac{\zeta(2s)}{\zeta(2-2s)}\right)^2
                   \nu_\infty(s)\mathcal V_f(s)\right]^3
             \prod_v\frac{\operatorname{tr}K_v^3}{\nu_v(s)^3}.
```
By (10) of the reflections note and $`\zeta(0)=-1/2`$, this proves (3). In particular all factors of $`4\zeta(2)^2`$ have canceled. This definition does not give ordinary convergence of the integral of a restricted tensor product on the adelic group.

## 4. Evaluation on rational triples

For fixed $`a\in\mathbb Q^\times`$, write $`\chi_a`$ for the primitive quadratic character of this squareclass, including the trivial character for a square, and $`D_a`$ for the absolute discriminant, taken as one for the trivial character. Then
```math
\prod_v^{\rm reg} U_v(a,s)
              =D_a^{s-1/2}
              \frac{\Gamma_{\mathbb R}(s+\epsilon_a)L(s,\chi_a)}
                   {\Gamma_{\mathbb R}(1-s+\epsilon_a)L(1-s,\chi_a)}
              =1.                                                 \tag{8}
```
Indeed the powers of $`|a|_v`$ cancel by the product formula. The regularization here is continuation of the two Dirichlet Euler products in the quotient separately. The completed quadratic functional equation has sign one. At a zero or pole take meromorphic cancellation. Applying (8) to each of the three coordinates shows that the regularized product of the integrands in (2) is one at every rational $`g`$ with nonzero evaluations. This works for both real signatures.

In particular summing these values over $`\operatorname{PGL}_2(\mathbb Q)`$ gives a divergent sum, independent of the curve up to omitted branch positions. More explicitly a finite rational triple of nonbranch directions always contributes one per triple. Even its dependence on the squareclasses has disappeared. A pointwise specialization of (2) at those directions followed by a curve-independent height cutoff cannot be justified as an unfolding of (3).

## 5. Split rational triples and the open comparison

For the original pencil on $`E`$, a rational nonbranch direction with split fiber has exactly two rational lifts. Write $`h`$ for the full canonical $`x`$-height, $`r>0`$ for the common rank under rank equality, $`d`$ for the torsion order, and $`R_E`$ for the regulator. Give a split direction the weight $`2\exp(-\pi s h(P))`$, using either lift. Sum the products of the three weights over rational $`g`$ whose three directions split, off the branch locus, to obtain $`Q(s)`$. Since ordered distinct triples parametrize $`g`$, the Gaussian lattice sum gives
```math
\lim_{s\downarrow0}s^{3r/2}Q(s)
                                    =d^3/R_E^{3/2}.
```
The omitted branch and coincident directions have lower growth order. Under finite Sha of order $`h_E`$, strong BSD would give
```math
\lim_{s\downarrow0} s^{3r}
                \left(h_E^3\prod_v^{\rm reg} I_v(s)-Q(s)^2\right)=0.
```
This equality is unproved. The square and the Sha factor in this last display come from the desired comparison. The pointwise identity (8) neither selects split directions nor supplies those multiplicities.
