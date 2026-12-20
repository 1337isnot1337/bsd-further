# Exceptional primes and the normalization of the two residue coefficients

Supplement to [`real-step.md`](real-step.md), [`half-step.md`](half-step.md) and [`global-reflections.md`](global-reflections.md). We construct moving positive weights at each fixed finite prime, including 2 and all bad primes. Combining their endpoint ratios with the good-prime product and the real operator cancels the dependence of the leading constant on the exceptional set. A final section explains why the scalar used for this cancellation also occurs in a candidate pair of global functional equations. No such global continuation at small positive steps is asserted.

## 1. Local statement

Use the minimal Weierstrass discriminant quartic $`F`$ and notation of [`ideal-reflections.md`](ideal-reflections.md). At a fixed prime $`p`$, let $`\langle\cdot\rangle`$ be probability on the projective line induced by Haar probability on primitive integral vectors. Write $`[v,x]`$ for the determinant of two primitive representatives. Use the local operators
```math
\begin{aligned}
   \beta_s&=(1-p^{-2s})/(1-p^{-2+2s}),\\
   D_s f(v)&=\frac{(1+p^{-1})(1-p^{2s-1})}{1-p^{2s-2}}
            \int |[v,x]|_p^{-2s} f(x)\,d\mu_p(x),\\
   W_s(v)&=\beta_s\,|F(v)|_p^{s-1/2}|d_v|_p^{1/2-s}
                       \frac{1-\chi_v p^{s-1}}{1-\chi_v p^{-s}} .
 \end{aligned}
```
The integral is for $`s<1/2`$, $`d\mu_p`$ is the projective probability, and $`d_v,\chi_v`$ are the maximal discriminant and the character of the local quadratic algebra of squareclass $`F(v)`$. We work off the finite branch set. The absolute value $`|F(v)|_p`$ is taken on a primitive representative. The discriminant of the integral order at a primitive vector is $`F(v)`$, which is a square modulo 4 at $`p=2`$. Use the actual local order here, including at the exceptional places.

In the notation of the local reflection note, $`W_s=H_s/H_{1-s}`$. The operator $`D_s`$ fixes constants. The raw angular Fourier operator for exponent $`-2w`$ is $`T_{p,w}=\beta_{1-w}^{-1}D_{1-w}`$ when $`1/2<w<1`$, with the inverse defined by the depth multipliers and $`T_{p,1/2}=1`$. These normalizations use self-dual Haar measure for the determinant pairing and an additive character of conductor $`\mathbb Z_p`$.

Fix a small positive step $`u=w+s-1`$. The local equations for $`L_s`$ are
```math
L_s=W_s L_{1-s},\qquad T_{p,1-s+u}L_s=L_{1-s+2u}.
```
Use the first for $`0<s<1`$ and the second for $`u<s<1+u`$, in the same ranges as the real calculation. Put $`g_s=L_{1-s}`$. The recurrence for $`2u\le s\le1/2`$ is
```math
g_{s-2u}=\beta_{s-u}^{-1} Q_{s,u}g_s,\qquad
                       Q_{s,u}=D_{s-u}W_s.                        \tag{1}
```
Initialize on $`1/2\le s\le1/2+u`$ by $`L_s=1`$, then reflect. This is consistent at the two walls since $`W_{1/2}=1`$ almost everywhere and $`T_{p,1/2}=1`$. More explicitly $`g_s=1`$ for $`1/2-u\le s\le1/2`$, and $`g_s=T_{p,1-s-u}1=\beta_{s+u}^{-1}`$ for $`1/2-2u\le s\le1/2-u`$. Either tends uniformly to one as $`u\to0`$. As in the real note one can instead interpolate smoothly between $`W_s^{1/2}`$ near the first wall and the constant $`\beta_{s-u}^{1/2}`$ near the second. They satisfy the local involutions near their respective walls and tend to one in $`L^2`$ uniformly on the fundamental interval. The reflected seeds have the same $`L^2`$ limit since the intervening convolution is bounded on $`L^2`$ with mass tending to one.

Define the endpoint factors at this prime by
```math
\mathsf H_p(u)=\frac{\langle g_0\rangle}{1+p^{-1}},
     \qquad \mathsf K_p(u)=(1-p^{-2})\langle W_u g_u\rangle .
```
The first denominator is $`H_1(v)`$ at every split direction, irrespective of the local index, by the geometric sum for the quadratic order. The factor $`1-p^{-2}`$ in the second expression is the density of primitive vectors. We prove
```math
\boxed{\displaystyle
          \frac{\mathsf K_p(u)}{\mathsf H_p(u)}
             \sim \left(\frac{4u\log p}{\pi}
                       (1-p^{-2})c_p\,\frac{n_p}{p}\right)^{1/2}.} \tag{2}
```
This is a fixed-prime result. It uses the specified initialization, or any nonnegative seeds with the same $`L^2`$ asymptotic up to a common scalar.

## 2. Uniform estimates at the two ends of the interval

As $`s\downarrow0`$, the weights $`W_s`$ converge in $`L^{3/2}`$ to
```math
W_0(v)=\frac{2}{1+p^{-1}}|F(v)|_p^{-1/2}
                                 \mathbf1_{\chi_v=1}.
```
Indeed the discriminant exponents of maximal quadratic orders are bounded at a fixed prime, and on the split set the denominator $`1-p^{-s}`$ cancels. The bound by a constant times $`|F|_p^{-1/2}`$ suffices by simplicity of the roots. By change of variables to the affine coordinate and counting both sheets, as in the local reflection note,
```math
I_p=\langle W_0\rangle
                          =\frac{c_p n_p/p}{(1+p^{-1})^2}.         \tag{3}
```
This includes the component index, by translation of the smooth residue disks under the minimal differential. The convolution kernel of $`D_{s-u}`$ tends to one in $`L^6`$ in either variable, uniformly in the other, as $`s,u\to0`$, $`s\ge2u`$. Therefore a normalized application of $`Q_{s,u}`$ to any nonnegative integrable input of finite positive weighted mass gives an output tending to one in $`L^6`$, by the mixture of normalized kernel rows. A second step near zero gives an output tending uniformly to $`I_p`$ before division by its own mean. Indeed multiply by $`W_s`$ in $`L^{3/2}`$, giving an $`L^{6/5}`$ estimate, and convolve with the $`L^6`$ kernel. In particular the final normalized functions $`g_0,g_u`$ tend uniformly to one after division by their means.

At the other end put $`\delta=1/2-s`$, $`v=\delta+u`$. The projective distance is the absolute value of the determinant, and we write $`d(x)`$ for distance to the closest rational local root, or one if there are none. The simple roots give $`|F(x)|_p\asymp_p d(x)`$ on primitive representatives. Thus for $`\delta\ge0`$ small
```math
e^{-C_p\delta}d^{-\delta}
                         \le W_s\le e^{C_p\delta}d^{-\delta}.
```
All order and character factors in this assertion have bounded logarithmic derivatives near $`s=1/2`$, apart from the displayed root power. Write $`P_v=D_{1/2-v}`$. This has mass one with kernel $`b_v |[x,y]|_p^{-1+2v}`$, $`b_v\asymp_p v`$. For a ball of radius $`p^{-j}`$ centered at the kernel center, $`j\ge1`$, the kernel mass there is
```math
\frac{1-p^{-1}}{1-p^{-1-2v}}p^{-2vj}\le p^{-2vj}.
```
This follows by summing the depth probabilities $`(1-p^{-1})p^{-j}/(1+p^{-1})`$ at exact depth $`j`$.

For the normalized adjoint densities arriving from the lower end of a long product, we need a bound independent of the step size near this upper end. We claim that for small fixed $`\epsilon=1/100`$, in the region $`0\le\delta\le\epsilon`$, these densities satisfy
```math
h(x)\le B_p d(x)^{-a},\qquad a=1/4.           \tag{4}
```
The densities are initialized at one at the bottom, and each adjoint step is $`h\mapsto W_s P_v h/\langle W_s P_v h\rangle`$. The denominator is at least $`e^{-C_p\delta}`$ for $`\langle h\rangle=1`$ near the upper end. Every finite product used here has finite positive mass. For the forward maps from bounded inputs the sum of the potential exponents of the kernel and the weight is $`2(s-u)+1/2-s<1`$, ensuring uniform integrability in the output direction for fixed $`u,s`$.

First work in $`\epsilon\le\delta\le3\epsilon/2`$. The kernels are bounded in $`L^b`$ for $`1/b=1-2\epsilon+\epsilon/8`$, and the weights are bounded in $`L^c`$ for $`1/c=3\epsilon/2+\epsilon/8`$. Young's convolution inequality applies by lifting functions to the compact group $`{\rm GL}_2(\mathbb Z_p)`$ with Haar probability acting transitively on the projective line, since the distance kernel is invariant under simultaneous action. As long as a density has reciprocal integrability exponent at least $`1-1/b`$, convolution and multiplication lower it by $`\epsilon/4`$ at each step. Once the reciprocal exponent is at most $`1-1/b`$, convolution is bounded in supremum norm, and multiplication gives the pointwise bound $`O_p(d^{-3\epsilon/2})`$. It also gives a bounded $`L^c`$ norm with $`1/c<1-1/b`$, so this repeats. A fixed number of steps suffices starting from $`L^1`$, and the interval contains this many for small $`u`$.

To preserve (4), let $`d_0=d(x)>0`$. On the ball of radius strictly less than $`d_0`$, $`d(y)=d_0`$. Its $`P_v`$ mass is at most $`d_0^{2v}`$. On shells of distance $`r_0\ge d_0`$, the integral of $`d^{-a}`$ is $`O_p(r_0^{1-a})`$ by summing around the finitely many roots. Hence their contribution to $`P_v(d^{-a})`$ is $`O_p(v)d_0^{2v-a}`$ by a geometric series, since $`2v<a`$ here. The ratio of the new density to $`B_p d_0^{-a}`$ is thus at most $`e^{C'_p v}d_0^{2v-\delta}`$, which is at most one below a fixed small threshold $`d_0\le r_*`$. For $`d_0>r_*`$, take a fixed ball of radius $`p^{-j}<r_*`$. Its contribution to this ratio is bounded by $`e^{C''_p v}p^{-2vj}`$, with $`C''_p`$ independent of $`j`$. Take $`j`$ large so this is at most $`1-cv`$ for some $`c>0`$. Outside this ball the kernel is $`O_{p,j}(v)`$, so the remaining contribution to the density is $`O_{p,j,r_*}(v)`$ by the mean-one property. Taking $`B_p`$ sufficiently large proves (4).

In particular the normalized adjoint densities near the middle wall are uniformly bounded in $`L^2`$. The seed can be replaced by one at relative cost $`o(1)`$ in the final mean. Each added upper step with $`s\to1/2`$ changes that mean by a factor $`1+o(1)`$, since $`Q_{s,u}1\to1`$ in $`L^2`$ by the weight estimate and the probability kernel. Both statements follow by pairing with the adjoint density.

## 3. Shift interpolation and the local ratio

As in §5 of [`real-step.md`](real-step.md) put $`s_j(t)=2u(j+t)`$, $`N=\lfloor1/(4u)\rfloor`$. Consider
```math
B_J(t)=\log\left\langle
          Q_{s_{J+1}(t),u}\cdots Q_{s_{N-J}(t),u}1\right\rangle,
                     \qquad -1/2\le t\le1
```
for fixed $`J\ge3`$. By §2 shifting by one omits a bottom step of mass $`I_p+o(1)`$ and adds a top step of mass $`1+o(1)`$. Thus $`B_J(t+1)-B_J(t)=-\log I_p+o(1)`$ for $`t=-1/2,0`$.

The logarithm of each integrand in the product is affine in the parameter apart from the scalar of $`D_{s-u}`$ and the elementary prime factors of $`W_s`$. These have logarithmic second derivatives bounded by $`O_p(1+s^{-2}+(1/2-s+u)^{-2})`$, uniformly in the direction off the null sets. The second derivative in $`t`$ for the full logarithm is therefore $`O_p(1/J)`$ by summing inverse squared step distances. The pointwise midpoint bound followed by Cauchy–Schwarz gives
```math
B_J((x+y)/2)\le \tfrac12(B_J(x)+B_J(y))+O_p(1/J).
```
Apply it at $`x,y=0,1`$ and then $`-1/2,1/2`$. The shift identities yield $`B_J(1/2)-B_J(0)=-\tfrac12\log I_p+O_p(1/J)+o(1)`$. Restoring the $`J`$ bottom steps and the missing top steps through the largest $`s_j(t)\le1/2`$ costs the same $`J\log I_p+o(1)`$ on both grids by §2. The seeds have no effect on the limiting ratio. Sending $`u`$ to zero and then $`J`$ to infinity gives $`I_p^{-1/2}`$ for the ratio of the means of the normalized products.

Restoring the raw factors of (1) multiplies this ratio by
```math
\prod_{j=1}^N\frac{\beta_{(2j-1)u}}{\beta_{2ju}}
             \sim\left(\frac{4u\log p}{\pi(1-p^{-2})}\right)^{1/2}.
```
An unmatched top factor tends to one. For the product write $`\beta_v=v b(v)`$ with $`b(0)=2\log p/(1-p^{-2})`$ and $`b(1/2)=2`$. The smooth ratio product tends to $`\sqrt{b(0)/b(1/2)}`$ by integrating its logarithmic derivative over alternate intervals. The remaining odd-over-even product is asymptotic to $`1/\sqrt{\pi N}`$. By §2,
$`\mathsf K_p/\mathsf H_p\sim(1-p^{-2})(1+p^{-1})I_p\langle g_u\rangle/\langle g_0\rangle`$.
Substitution of (3) proves (2). In particular for a good prime this agrees with the fixed-prime limit of the exact formula (8) in [`half-step.md`](half-step.md).

## 4. Cancellation of the exceptional set

From now on use rank equality and the analytic inputs to the half-step calculation, with $`r>0`$. Take $`S`$ finite containing 2 and the bad primes. Denote the quotient of good-prime products outside $`S`$ by $`\mathcal R^S(u)=K(u)/H(u)`$ as in that note, and define
```math
\mathcal R_{\rm all}(u)=\mathcal R^S(u)
       \frac{K_\infty(u)}{H_\infty(u)}
                     \prod_{p\in S}\frac{\mathsf K_p(u)}{\mathsf H_p(u)}.
```
The real factors are (2) of [`real-step.md`](real-step.md). Introduce the universal scalar
```math
\mathcal B(u)=\prod_{j\ge0}
         \frac{\zeta((4j+4)u)}{\zeta((4j+2)u)}
         \frac{\zeta(2+(4j+4)u)}{\zeta(2+(4j+2)u)} .
```
Take meromorphic cancellation in the good-prime ratio before evaluation. With $`b=\Omega_E\prod_p c_p`$, the result is
```math
\boxed{\displaystyle
       \mathcal A(u)=\frac{\mathcal R_{\rm all}(u)}{\mathcal B(u)}
           \sim \sqrt{\frac b{C_E}}\left(\frac{\pi}{2u}\right)^{r/2}.} \tag{5}
```
Here the elliptic factors in (1) of the half-step note are in **even over odd** order. More explicitly, the product of those factors contributes
```math
(C^S)^{-1/2}\left(\frac{\pi}{2u}\right)^{r/2},\qquad
       C^S=C_E\prod_{p\in S}n_p/p,
```
up to relative $`o(1)`$. Indeed the alternating-product estimate there for $`f(v)=L^S(E,1+v)`$ gives the reciprocal expression in odd-over-even order. At each $`p\in S`$ the local factor of $`\mathcal B`$ is
```math
\prod_{j\ge0}
         \frac{1-p^{-(4j+2)u}}{1-p^{-(4j+4)u}}
         \frac{1-p^{-2-(4j+2)u}}{1-p^{-2-(4j+4)u}}
                  \sim \left(\frac{4u\log p}{\pi}(1-p^{-2})\right)^{1/2}.
```
This is the odd-over-even estimate at spacing $`2u`$, applied to $`1-p^{-v}`$ and $`1-p^{-2-v}`$. Dividing (2) by this last expression leaves $`\sqrt{c_p n_p/p}`$. The real ratio tends to $`\sqrt{\Omega_E}`$. Combining proves (5), with no dependence of the leading coefficient on $`S`$. The unnormalized statement is equivalently
```math
\mathcal R_{\rm all}(u)\tan(\pi/(4u))
             \sim\sqrt{\frac{2b}{\zeta(2)C_E}}
                       \left(\frac{\pi}{2u}\right)^{r/2}
```
with the same cancellation convention, by the zeta calculation of the half-step note.

## 5. A candidate scalar for the global reflections

The following calculation fixes the scalar convention for a possible global identity. Its application to a continued global function is conditional. Write $`s'=1+2u-s`$, $`w=1+u-s`$. On primitive integral vectors modulo sign the candidate summand is
```math
\|v\|^{-2w}L_{s,\infty}([v])\,\frac{Z_{D_v}(s)}{\zeta(2s)}
               \prod_p \frac{G_{p,s}([v])}{H_s([v])}.
```
Here $`Z_{D_v}`$ is the order ideal zeta divided by $`\zeta(s)`$, now using the discriminant $`F(v)`$ at every prime, and $`G_{p,s}`$ denotes the joint good-prime weight normalized at the split value outside $`S`$ and $`L_s`$ of §1 at the fixed exceptional primes. The finite quotient is unchanged by the section reflection by design. The finite-order discriminant contributes $`|F(v)|_\infty^{1/2-s}`$ in that reflection, and the actual real gamma ratio is $`\Gamma_{\mathbb R}(1-s+j)/\Gamma_{\mathbb R}(s+j)`$, with $`j=0,1`$ on the two signs. It cancels against the real reflection, including the power of $`F`$ in the unit direction. The radial power changes to $`-2(w+2s-1)`$. Thus a joint sum $`\mathcal F_u(s)`$ would have the section equation
```math
\mathcal F_u(s)=\frac{\zeta(2-2s)}{\zeta(2s)}\mathcal F_u(1-s).
```
The Poisson equation with the raw angular transforms would be $`\mathcal F_u(s)=\mathcal F_u(s')`$. For example with only finitely many nonconstant finite angular factors the primitive Poisson prefactor with normalized transforms is $`\zeta(2-2w)/\zeta(2w)`$, by removing the common divisors. The product of $`\beta_{1-w}`$ converting those transforms to raw outputs at every prime has reciprocal value by zeta regularization. Neither this formal scalar calculation nor (1) proves an infinite-prime Poisson equation.

The natural symmetric multiplier is
```math
M_u(s)=\prod_{j\ge0}\zeta(2s+4ju)\zeta(2s'+4ju).
```
It is symmetric in $`s,s'`$ and $`M_u(s+2u)/M_u(s)=\zeta(2-2s)/\zeta(2s)`$. Consequently the two equations, if available, would make $`M_u(s)\mathcal F_u(s)`$ invariant under both reflections and $`2u`$-periodic. At the two endpoints
```math
M_u(u)/M_u(0)=-2/\mathcal B(u),
```
by cancellation and $`\zeta(0)=-1/2`$. This gives the same scalar removal as (5) including the radial residue factor below.

For clarity, on a split rational direction $`v`$, $`Z_{D_v}(0)=-\sqrt{F(v)}/2`$ and $`H_1([v])=1+p^{-1}`$ at every $`p`$. Thus the termwise residue at $`s=0`$ would sum to
```math
2H_\infty(u)\prod_{p\in S}\mathsf H_p(u)\,\mathcal D_*(u),
\quad
 \mathcal D_*(u)=\sum_{\rm split}\|v\|^{-2u}
     \frac{g_{0,\infty}([v])}{H_\infty(u)}
           \prod_{p\in S}\frac{g_{0,p}([v])}{\langle g_{0,p}\rangle}.
```
Use only nonbranch primitive directions modulo sign. The real split gamma quotient in $`L_s`$ contributes $`2/s`$. Nonsplit real directions have zero $`Z_{D_v}(0)`$, and complex directions have no real gamma pole. These are statements about the section factors. Control of any other singularities of a continued series is separate. By the uniform endpoint shapes, $`\log\|v\|=H_E(P)+O_E(1)`$ for either rational lift, and the point lattice Gaussian sum,
```math
\mathcal D_*(u)\sim\frac{d}{2\sqrt{R_E}}
                                          \left(\frac{\pi}{2u}\right)^{r/2}.
```
The candidate horizontal residue in the $`s`$ coordinate, at $`s=u`$, is $`-K_\infty(u)\mathcal R^S(u)\prod_{p\in S}\mathsf K_p(u)/2`$. The factor $`1/2`$ here is division by the two signs, since $`K_\infty`$ already contains the radial $`1/2`$. The minus sign comes from $`dw=-ds`$ at fixed $`u`$.

The ratio of these two candidate residues after multiplying by $`M_u`$, horizontal over split, is therefore
```math
\frac{\mathcal A(u)}{2\mathcal D_*(u)}
                      \longrightarrow \frac1d\sqrt{\frac{b R_E}{C_E}} .
```
Under finiteness of Sha, the missing evaluation is $`1/\sqrt{\#\mathrm{Ш}(E)}`$. The ratio on the left is defined by the separate calculations above. Its interpretation by joint residues requires additional global results, including compatible analytic initializations and continuation with the given residues. Even periodicity and reflection symmetry of a meromorphic scalar alone would not determine the ratio. For generic $`u`$, the two periodic cotangent differences with pole pairs $`0,1`$ and $`u,1+u`$ can be independently multiplied by arbitrary constants while retaining both symmetries.
