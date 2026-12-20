# Continuing the simultaneous series and comparing two polar families

Use the simultaneous weights and $`\mathcal F_\Psi(w,s)`$ of [`global-reflections.md`](global-reflections.md). Write
```math
u=w+s-1,\quad w=1+u-s,\quad s'=1+2u-s,\quad
   U=\Re u,\quad \sigma=\min(\Re s,\Re s').
```
In §§1–3 we obtain meromorphic continuation to
```math
\boxed{U>1/2,\qquad \sigma>\max(0,1-U).}                 \tag{1}
```
Here we assume the extended Riemann hypothesis for Dedekind zeta functions of the pinned release, as in [`prime-mean.md`](prime-mean.md). The split polar coefficients in §4 continue separately to $`U>0`$ without that input. Sections 5–6 describe reflected copies for a restricted class of pencils. The coincidence of the continued polar locations does not prove that the full series reaches them.

## 1. The Dirichlet series on a vector

Use even real Schwartz functions and finite unit-invariant Schwartz functions at the exceptional places $`S`$, with the additive measures and determinant pairing of [`pencil-reflection.md`](pencil-reflection.md). In the notation below, evenness at the real place refers to $`v\mapsto-v`$, and values may be complex. We also allow holomorphic test families with locally bounded Schwartz seminorms and locally fixed finite support and level. Put $`\mathcal U=\mathbb Z[1/p:p\in S]`$. For a nonzero vector $`v\in\mathcal U^2`$ define
```math
M_\Psi(v,\xi)=\prod_{p\in S}\Psi_p(v)
       \int_0^\infty\Psi_\infty(\sqrt t\,v)t^\xi\,\frac{dt}t
                       \qquad(\Re\xi>0).
```
The variable $`z`$ in the next series is **independent** of $`s,u`$. At every good place in the products write $`h_p=h_p^*(p^{1/2-s})`$, $`J_p=J_p^*(p^{1/2-s})`$, $`q=p^{-2u}`$ and
```math
\Phi_z(v)=\Phi_{p,p^{-z}}(v),\qquad
       \mu_z=1-\frac{a_p}{p+1}p^{-z}.
```
The first two quantities are held fixed when varying $`z`$. Put
```math
\begin{aligned}
  B_v(z)&=\sum_{(n,S)=1}n^{-z}d_n(v)
                    \prod_{p\mid n}h_p\prod_{p\notin S,\,p\nmid n}J_p,\\
  B_{v,p}(z)&=
      \begin{cases}
        J_p+h_p(\Phi_z(v)-\mu_z),&p\nmid v,\\
        J_p,&p\mid v.
      \end{cases}                                                   \tag{2}
 \end{aligned}
```
The first line and the product of the local factors agree initially with all three real parts $`\Re s,\Re s',\Re z`$ sufficiently large. The second line will be used to continue the product.

### Bounds at a good place

For $`U>1/2,\ \sigma>0`$ one has locally uniformly
```math
h_p=1+O(p^{-2U}),\qquad
     J_p=\mu_{\tilde s}+O(p^{-2U}+p^{-1-U}),                        \tag{3}
```
where $`\tilde s`$ denotes either $`s`$ or $`s'`$ of smaller real part. Indeed both scalars are invariant under interchange, so take $`x=p^{1/2-\tilde s}`$. Thus $`|q/x|\le|x|`$ and $`|\sqrt\lambda x|<1`$, with $`\lambda=1/p`$. For large $`p`$ the Newton coefficients of (1) in [`q-hahn.md`](q-hahn.md) satisfy $`|t_n|\le(10\sqrt\lambda |q|)^n`$ by induction, since $`|a|\le2`$ and the factors in $`qw_{n+1}/\sqrt\lambda`$ are uniformly close to one. Both arguments of $`P_n(x)`$ have modulus at most one. Thus $`g(x)=1+O(\sqrt\lambda |q|)`$, and both $`D(\sqrt p)`$ and $`D(x)`$ are $`1+O(|q|)`$.

To handle $`J_p`$ set $`t=\lambda q/x^2`$, with $`|t|\le1/p`$. In $`g(1/x)`$ only the first factor of $`(\sqrt\lambda/x;q)_n`$ can be large. Removing the first factor of $`D(1/x)`$ therefore gives
```math
(1-t)h_p^*(1/x)=1+O(|q|+\lambda |q/x|).
```
For $`|x|\le1/2`$ use
```math
J_p=(1-t)(\mu_{\tilde s}-C(x))h_p
                             +C(x)(1-t)h_p^*(1/x).
```
The extra term $`t(\mu_{\tilde s}-C(x))`$ is $`O(\lambda|q|+\lambda^2|q/x|)`$. Also $`\lambda|q/x|\le p^{-1-U}`$. For $`|x|\ge1/2`$ one has $`h_p^*(1/x)=1+O(|q|)`$, and the divided difference defining $`J_p`$ is bounded by Cauchy's inequality near $`x=\pm1`$ and directly elsewhere. No poles arise in these domains from the explicit products, since the first possibly vanishing factor of $`D(1/x)`$ is removed. In particular (3) gives $`J_p=1+O(p^{-1-\epsilon})`$ on compacta with $`\sigma>1/2`$.

Throughout (1) the product $`\mathcal J=\prod_{p\notin S}J_p`$ continues meromorphically. When $`\sigma\le1/2`$, extract $`L^S(E,1+\tilde s)^{-1}`$. Its local factor $`1-a_p p^{-1-\tilde s}+p^{-1-2\tilde s}`$ differs from $`\mu_{\tilde s}`$ by $`O(p^{-3/2-\sigma}+p^{-1-2\sigma})`$. One can work on overlapping open sets using a fixed choice of $`\tilde s`$, since where the real parts tie they are both $`1/2+U>1/2`$. The continuation agrees with the ordinary product on the overlap. All factors omitted at finitely many primes can be kept in the undivided form (2).

## 2. Uniform bounds on the Mellin line

Choose a real line $`\Re z=\eta`$ locally so that
```math
\frac12<\eta<\min(U,1),\qquad \sigma+2\eta>3/2 .             \tag{4}
```
This is possible by (1). If $`\sigma>1/2`$ one may also take $`\eta<\sigma`$. Uniformly on this line, after clearing the common meromorphic factors on a compact parameter set, we claim
```math
B_v(z)\ll_\epsilon (1+\|v\|)^\epsilon(1+|\Im z|)^C       \tag{5}
```
on the finite support of the tests. In this and subsequent estimates the exponent $`C`$ may depend on the line and compact set.

Write $`v=h\prod_{p\in S}p^{j_p}v_0`$, with $`h`$ a positive integer prime to $`S`$ and $`v_0`$ primitive integral. An overall sign is included in $`v_0`$. For $`F(v_0)\ne0`$ let $`\chi`$ be the primitive quadratic character of its square class, including the trivial character for squares. At $`p\nmid h`$, outside $`S`$, write $`k=\lfloor v_p(F(v_0))/2\rfloor`$. The pencil calculation gives
```math
\Phi_z=\frac{1-p^{-2z}}{1-\chi(p)p^{-z}}
       \left((1-\chi(p)p^{-z})\sum_{i=0}^{k-1}p^{i(1-2z)}
                                          +p^{k(1-2z)}\right).
```
Extract $`\mathcal J L^S(z,\chi)/\zeta^S(2z)`$ in (2). For $`k=0,\ p\nmid h`$, the remaining factor is
```math
1+\frac{1-\mu_z+(h_p/J_p-1)(\Phi_z-\mu_z)}{\Phi_z}.
```
Its difference from one is $`O(p^{-1/2-\eta}+(p^{-1/2-\sigma}+p^{-2U}+p^{-1-U})p^{-\eta})`$, summable. At $`k>0`$ or $`p\mid h`$ the remaining factor is $`O(k+1)`$ or $`O(1)`$, respectively. Their product is $`O_\epsilon((1+\|v\|)^\epsilon)`$ by the divisor bound, since $`h\|v_0\|\ll\|v\|`$ and $`|F(v_0)|\ll\|v_0\|^4`$. Omit the finitely many primes where $`J_p`$ could vanish from $`\mathcal J`$ and keep (2) at those places. Under Dedekind ERH the Dirichlet Lindelöf bound on $`\Re z=\eta>1/2`$ is $`L(z,\chi)\ll_{\epsilon,\eta}(\operatorname{cond}(\chi)(2+|\Im z|))^\epsilon`$, with ordinary polynomial growth sufficient in the height variable. Here the conductor is at most $`4|F(v_0)|`$. This proves (5) on nonbranch rays.

For a branch direction $`F(v_0)=0`$, replace the primitive factor by $`(1-p^{-2z})/(1-p^{1-2z})`$, extracting $`\mathcal J\zeta^S(2z-1)/\zeta^S(2z)`$. The term $`\Phi_z-\mu_z`$ is now $`O(p^{1-2\eta}+p^{-1/2-\eta})`$, so (4) proves summability of the correction. The exceptional factors for $`p\mid h`$ are bounded. The same estimates justify shifting from a right-hand line to $`\eta`$ for each fixed $`v`$, with the only pole crossed at $`z=1`$. The zeta quotient for branch rays needs just polynomial bounds on vertical strips.

For clarity, the conductor estimate used above follows from zero-freeness by the usual logarithm argument. For nonprincipal quadratic characters the factorization of the quadratic field zeta function puts every nontrivial zero on the critical line. In a disk about $`2+i\tau`$ of radius $`3/2-\delta`$, the real part of $`\log L`$ is $`O_\delta(\log(\operatorname{cond}(\chi)(2+|\tau|)))`$ by the polynomial conductor bound. Borel–Carathéodory bounds the logarithm itself on radius $`3/2-2\delta`$, using the Euler branch at the center. On radius $`1/2`$ it is uniformly bounded. Three circles at radius $`2-\eta<3/2-2\delta`$ give a strictly smaller power than one of that logarithm. Exponentiation gives the stated estimate.

## 3. Cauchy continuation

Define
```math
\begin{aligned}
 \mathcal K_\Psi(z)&=\sum_{v\in\mathcal U^2\setminus\{0\}}
                     B_v(z)M_\Psi(v,1+u-z),\\
 I_\Psi(b)&=\frac1{2\pi i}\int_{(\eta)}
                                 \frac{\mathcal K_\Psi(z)}{b-z}\,dz,\\
 P_\Psi&=\sum_{v\in\mathcal U^2\setminus\{0\}}
              \operatorname{Res}_{z=1} B_v(z)\, M_\Psi(v,u).
 \end{aligned}
```
Their dependence on the fixed $`u,s`$ is understood. With $`b`$ off the line, put
```math
I_\Psi^+(b)=I_\Psi(b)+
             \begin{cases}0,&\Re b>\eta,\\
                           \mathcal K_\Psi(b),&\Re b<\eta .
              \end{cases}
```
Only the values $`b=s,s'`$ occur, in each case with those very same $`h_p,J_p`$ in (2). Then
```math
\boxed{\begin{aligned}
   2\mathcal F_\Psi(w,s)
       ={}&\mathcal J\left(\frac{\widehat\Psi(0)}{w-1}
                                    -\frac{\Psi(0)}{w}\right)\\
          &+\frac{P_\Psi}{s-1}+\frac{P_{\widehat\Psi}}{s'-1}
                             +I_\Psi^+(s)+I_{\widehat\Psi}^+(s').
 \end{aligned}}                                                     \tag{6}
```
All terms in (6) have meromorphic meaning in (1), taking the lines locally off the Cauchy poles. In particular the Poisson reflection holds there.

To prove this, start with the split Mellin formula (4) in the pencil-reflection note for the centered coefficients. The $`n=1`$ term alone supplies the two zero-vector terms. For the first incomplete Mellin integral invert the cutoff $`t\ge1/n`$ using the kernel $`n^\xi/\xi`$, initially at $`\Re z=2`$ with $`z=s-\xi`$. Its Mellin argument is $`w+\xi=1+u-z`$. In the other integral replace $`s,w,\Psi`$ by $`s',1-w,\widehat\Psi`$. Absolute convergence starts with both $`\Re s,\Re s'`$ large, using $`\|d_n\|_\infty\ll_\epsilon n^{1/2+\epsilon}`$. Shifting to (4) gives the two $`P`$ terms, since only $`z=1`$ is crossed. This is the same Mellin inversion as §4 of [`pencil-continuation.md`](pencil-continuation.md). On the new line (5) suffices for absolute convergence because $`1+U-\eta>1`$, the lattice has bounded denominators on the finite support, and the real Mellin transform decays rapidly with the imaginary part by integration by parts. The residue sums converge because only square and branch directions contribute, with $`O_\epsilon(V^{1+\epsilon})`$ such vectors up to norm $`V`$. Indeed the primitive directions number $`O_\epsilon(V^\epsilon)`$ by the point lattice bound on the genus-one double cover, and their rational scalars on the finite support cost $`O(V)`$. This gives (6) first when $`U,\sigma>1/2`$ and $`\eta<\sigma`$.

Here is the justification for crossing the Cauchy line. Suppose $`b=s`$ or $`s'`$ and $`\beta=\Re b<\eta`$. The shifted term can be defined by the normally convergent sum for $`\mathcal K_\Psi(b)`$ after extracting the appropriate meromorphic factors. We give the details for $`b=s`$, since the other case uses the reflected variables. On primitive vectors the local correction to $`h_p\Phi_s`$ in (2) is
```math
J_p-h_p\mu_s=-p^{-2w}\mu_s h_p+
          (1-p^{-2w})C(x)\big(h_p^*(1/x)-h_p^*(x)\big).           \tag{7}
```
Here $`\Re w>1`$, $`x=p^{1/2-s}`$, and $`0<\beta<\eta<\min(1,U)`$. The two scalar values are $`1+O(|q|+p^{-2\Re w}+p^{-1}|q/x|)`$ by the product argument of §1. In particular their errors are prime summable, locally uniformly. The product with $`C(x)`$ in (7) stays bounded by the same order near $`x=\pm1`$ by Cauchy's inequality. Thus for nonbranch directions one can extract $`L^S(s,\chi)/\zeta^S(2s)`$, with no $`\mathcal J`$ needed. At $`k=0,\ p\nmid h`$ the remaining factors differ from one by a summable amount. For branch directions extract $`\zeta^S(2s-1)/\zeta^S(2s)`$. The extra factor $`1-p^{1-2s}`$ in the local correction cancels the denominator of $`C(x)`$, and $`p^{-2w}p^{1-2s}=p^{-1-2u}`$ is harmless.

On a shell of norm $`V`$ write $`f_0=\prod_{p\notin S}p^{\lfloor v_p(F(v_0))/2\rfloor}`$ for a nonbranch vector. The remaining corrections cost $`O_\epsilon(V^\epsilon f_0^{\max(1-2\beta,0)})`$. The bound for the Dirichlet function from §2, the functional equation and interpolation in a small central strip give a conductor cost at most $`\operatorname{cond}(\chi)^{\max(1/2-\beta,0)+\epsilon}`$ on compact sets. Use $`\operatorname{cond}(\chi) f_0^2\le4|F(v_0)|`$ to bound the combined cost by
```math
O_\epsilon(V^{\max(2-4\beta,0)+\epsilon}).
```
On a branch ray the factors for $`p\mid h`$ cost at most $`O_\epsilon(V^\epsilon h^{\max(1-2\beta,0)})`$, which also suffices. Thus summing the vectors with the weight $`V^{-2(1+U-\beta)}`$ is justified whenever $`U>\max(\beta,1-\beta)`$, precisely what we have in the shifted region. Zeros of the common zeta denominator are handled by locally clearing it. These products agree with (2) where $`\beta>1/2`$ and the original product estimates apply. In moving the Cauchy line right across $`b`$ the pole of $`\mathcal K_\Psi(z)/(b-z)`$ has residue $`-\mathcal K_\Psi(b)`$, giving the plus sign in (6). This proves the claimed continuation by agreement on overlaps.

## 4. Exact polar coefficients

Use projective directions represented by a unit vector $`\theta`$ at infinity and by a primitive vector $`b_p`$ at $`p\in S`$. For a test $`\Psi`$ write $`\phi=\phi_\infty\prod_{p\in S}\phi_p`$ at the parameter $`w`$, where
```math
\phi_\infty(\theta)=\int_0^\infty\Psi_\infty(\sqrt t\,\theta)t^w\frac{dt}t,
  \qquad
  \phi_p(b_p)=\sum_{j\in\mathbb Z}p^{-2jw}\Psi_p(p^j b_p).
```
The sums and integrals are first used for $`\Re w>0`$, with their usual meromorphic continuations elsewhere. Take one primitive integral $`v_0`$ per projective direction and write
```math
\begin{aligned}
    \kappa(v_0)&=\mathbf1_{\{F(v_0)\text{ a nonzero square}\}}
                           +\tfrac12\mathbf1_{\{F(v_0)=0\}},\\
    B_*&=\frac{\prod_{p\in S}(1-p^{-1})}{\zeta^S(2)},\\
    \mathcal R_\phi(u)&=B_*\sum_{v_0/\pm}\kappa(v_0)\,
       \|v_0\|^{-2u}\phi_\infty(v_0/\|v_0\|)\prod_{p\in S}\phi_p(v_0),\\
    \mathcal V_\phi&=\frac14\int_{S^1}\phi_\infty\,d\theta
          \prod_{p\in S}\left((1-p^{-2})\int\phi_p\,d\nu_p\right).
    \end{aligned}                                                    \tag{8}
```
The last product takes both factors at each $`p`$, with $`\nu_p`$ the probability angular measure on primitive vectors. Let $`R(u)=K(u)/H(u)`$ be the continued product of [`half-step.md`](half-step.md). In the coordinate $`s`$ at **fixed** $`u`$, the two residues are
```math
\boxed{\displaystyle
 \operatorname{Res}_{s=1}\mathcal F_\Psi(1+u-s,s)=\mathcal R_{\phi|_{w=u}}(u),
 \qquad
 \operatorname{Res}_{s=u}\mathcal F_\Psi(1+u-s,s)=-\mathcal V_{\phi|_{w=1}}R(u).}
                                                                    \tag{9}
```
Take the residues on the generic divisors before any intersections. The same formulas with the transformed test give residues in $`s'`$ at $`s'=1,u`$. Changing back to $`s`$ reverses their signs.

The second assertion is the zero-vector term in (6), with $`\widehat\Psi(0)/2=\mathcal V_\phi`$ at $`w=1`$. For the first, work initially with large $`U`$. In $`P_\Psi`$ only the square and branch directions contribute. Their primitive $`\Phi_1`$ is $`C=1+1/p`$, independently of the order index, as follows by substituting $`z=1`$ in the primitive series in §2. For a branch this uses the quotient $`(1-p^{-2})/(1-p^{-1})`$. The primitive products have residues $`B_*\kappa(v_0)`$, including the $`1/2`$ from the pole in $`2z-1`$. At $`s=1`$ put $`\alpha=h_p^*(1/\sqrt p)`$. Since $`h_p^*(\sqrt p)=1`$, the local relation of [`joint-reflections.md`](joint-reflections.md) gives
```math
J_p=(1-q)\big(C+(\mu_1-C)\alpha\big).
```
In the ray sum, the good-prime scalar $`h`$ multiplying a primitive vector has valuation $`j`$ with Mellin weight $`q^j`$. Thus the exact correction relative to the old primitive value is
```math
\frac{J_p+\alpha(C-\mu_1)+\sum_{j\ge1}q^jJ_p}{C}
                  =\frac{J_p/(1-q)+\alpha(C-\mu_1)}{C}=1.           \tag{10}
```
This cancellation removes the entire scalar Euler product. The remaining $`S`$-scalars give the angular factors in (8), and the two signs cancel the half in (6). This proves (9). By sparsity of the primitive directions the first series in (9) converges normally for $`U>0`$ for bounded holomorphic angular tests, and the second residue continues there by the half-step result. These are separate continuations of polar coefficients.

## 5. Allowing all local square classes on pencils with no local branch

For the rest of the note suppose $`F`$ has **no** projective zero over $`\mathbb R`$ or $`\mathbb Q_p`$ for $`p\in S`$. Include all local square classes, with the actual quadratic character and archimedean parity in the order equation. The space of smooth angular tests (locally constant at finite places) is then preserved meromorphically by both reflections. This is an extra hypothesis, in particular excluding the pencil $`|2O|`$ with its rational branch points.

There are examples with rational split directions. For $`E:y^2=x^3-d^2x`$, $`d>0`$ squarefree, take the pencil with trace $`(-d,0)`$. A line through this point with slope $`t`$ gives the residual quadratic $`x^2-(d+t^2)x-dt^2`$, with discriminant $`t^4+6dt^2+d^2`$. Take $`S`$ to consist of the prime divisors of $`2d`$. The quartic is positive on real projective directions. At 2 a zero would require $`\sqrt2`$ in $`\mathbb Q_2`$, and at an odd prime dividing $`d`$ the equation $`t^2=d(-3\pm2\sqrt2)`$ is impossible since the parenthetical factor is a unit whenever defined. The quartic has simple reduction elsewhere. Pairs of rational points with the specified trace supply split directions.

Write $`\mathcal F_\phi(u;s)`$ for the angular version of the series. Every smooth angular test is obtained with radial cutoffs on annuli, normalized to have the specified Mellin transforms locally in $`w`$. At infinity a nonzero compactly supported radial Mellin transform may be divided out on a neighborhood, and the finite places can use just the primitive shell. Independence of the choice follows first in the initial region by grouping the scalar multiples of $`v_0`$. There the sum is
```math
\sum_{v_0/\pm}\|v_0\|^{-2w}\phi_\infty(v_0/\|v_0\|)
                \prod_{p\in S}\phi_p(v_0)\prod_{p\notin S}G^*_{x_p}(v_0).
```
Here $`G^*`$ is exactly the primitive weight in (5) of the global note. Independence then follows by continuation, or by cross-multiplying the radial transforms for two cutoffs. The argument also applies to a general original test by first comparing it with the annular test with the same angular Mellin transform. Thus the formulas act on angular functions, with their actual parameter dependence retained.

The Poisson operation $`\mathscr P`$ replaces $`s`$ by $`1+2u-s`$ and $`\phi`$ by the product of local homogeneous determinant Fourier transforms $`T_{v,w}\phi_v`$ of degree $`-2w`$. It has scalar one. This follows by changing variables in the radial Mellin transforms of $`\widehat\Psi`$, first in $`0<\Re w<1`$, or by homogeneous Fourier transform of the angular Mellin integral on the vector space. These operations are meromorphic on smooth tests. For example at infinity one subtracts the Taylor series at zero to any needed order in the radial integral of the transformed Schwartz function. At a finite place the tail at zero is geometric. In particular, for real $`1/2<w<1`$, each $`T_{v,w}`$ is positive and takes any nonzero nonnegative angular test to a strictly positive one. At infinity this follows from the positive kernel in (4) of [`real-quartic.md`](real-quartic.md). At $`p`$ the kernel relative to $`\nu_p`$ is
```math
(1+p^{-1})\frac{1-p^{1-2w}}{1-p^{-2+2w}}\,
                      |\det(b_p,b'_p)|_p^{2w-2}.
```
Indeed integrate first along the scalar line using the Fourier transform of $`|t|_p^{1-2w}`$, obtained by summing the shells. The factor $`1+p^{-1}`$ is the ratio of the primitive vector mass to the unit scalar mass.

The order operation $`\mathscr O`$ replaces $`s`$ by $`1-s`$ and multiplies the test at each exceptional place by
```math
\begin{aligned}
   O_{\infty,s}(\theta)
     &=|F(\theta)|^{1/2-s}
            \frac{\Gamma_{\mathbb R}(1-s+\epsilon)}
                 {\Gamma_{\mathbb R}(s+\epsilon)},\\
   O_{p,s}(b_p)
     &=(|F(b_p)|_p p^{d_p})^{1/2-s}
            \frac{1-\chi(p)p^{-s}}{1-\chi(p)p^{s-1}},
 \end{aligned}
```
where $`\epsilon=\mathbf1_{\{F<0\}}`$, $`d_p`$ is the discriminant exponent of the local quadratic algebra and $`\chi(p)`$ is $`1,-1,0`$ for split, unramified field, ramified field. There is also a global scalar,
```math
\mathcal F_\phi(u;s)=
        \frac{\zeta^S(2-2s)}{\zeta^S(2s)}
                       \mathcal F_{O_s\phi}(u;1-s).                \tag{11}
```
Indeed the good correction $`G^*/\Phi`$ is order invariant. In the primitive $`\Phi`$ product the factor after removal of the order polynomials is $`L^S(s,\chi)/\zeta^S(2s)`$. The individual order polynomials transform with ratios $`p^{k(1-2s)}`$ by reversing the finite sum. If $`\Delta`$ is the primitive discriminant of the square class, then
```math
\sqrt{|\Delta|}\prod_{p\notin S}p^k=
       |F(v_0)|_\infty^{1/2}\prod_{p\in S}(|F(v_0)|_p p^{d_p})^{1/2}
```
by the product formula. The norm of $`v_0`$ in the right side passes into the change $`w\mapsto w+2s-1`$. The primitive quadratic functional equation now gives (11). Its termwise use for large $`U`$ on fixed $`s`$-strips is justified by exactly the cancellation of denominators and polynomial conductor bound of §3 in the global note. The absence of local branch points keeps the exceptional angular factors bounded on each compact set away from poles, and $`F(v_0)\ne0`$ for every primitive direction. Thus (11) holds on an overlap across $`\Re s=1/2`$, and then on the overlap with (1) by continuation. For $`1/2<s<1`$ all the local multipliers here are strictly positive, and the global scalar is strictly negative.

The domain (1) contains a neighborhood of the entire closed strip $`1/2\le\Re s\le1/2+U`$ for every $`U>1/2`$. The two walls are respectively the order and Poisson walls. Repeated reflections therefore continue the angular family meromorphically to $`U>1/2`$ with arbitrary $`s`$. To see the gluing directly, use the indicated strip as fundamental domain for the parallel reflections, transporting the solution to each successive adjacent strip. Across a common wall the two formulas agree on a neighborhood by the corresponding functional equation. The two local operations square to the identity with their new parameter, by Fourier inversion on even tests and the reciprocal order multipliers. No other group relation is required.

## 6. Two continued residues on the diagonal

Let $`n\ge1`$. In coordinates $`u,s`$ consider
```math
s_A(u)=(2n+1)u,\qquad s_B(u)=1-2nu,\qquad
    s_{\rm diag}(u)=\frac{1+u}{2}.
```
On $`s=s_{\rm diag}(u)`$ one has $`w=s`$. All three meet at $`u_n=1/(4n+1)`$. For generic large $`U`$, $`n`$ steps of $`\mathscr P`$ followed each time by $`\mathscr O`$ take $`s_A`$ to $`s=u`$. The reverse order, $`\mathscr O`$ followed by $`\mathscr P`$ each time, takes $`s_B`$ to $`s=1`$. Each pair acts with derivative one in the transverse $`s`$ coordinate. Use these sequences at their indicated locations, and denote the resulting angular tests by $`\phi_A,\phi_B`$ and the respective products of global scalars from (11) by $`c_A,c_B`$. Then the residues with respect to $`s`$ at fixed $`u`$ are
```math
R_A=-c_A\,\mathcal V_{\phi_A}R(u),\qquad
                R_B= c_B\,\mathcal R_{\phi_B}(u).                  \tag{12}
```
These are actual generic residues of the continued function on $`U>1/2`$. They have individual meromorphic continuations to $`U>0`$ by the finite angular operations and §4. We next evaluate their signs at $`u_n`$ for a fixed nonnegative nonzero product test, assuming that there is at least one rational split direction. The same conclusions hold for test families with those properties at the intersection.

For the $`A`$ sequence the successive Poisson inputs have $`w=1-2j u_n`$ and the corresponding order inputs have $`s=1-(2j-1)u_n`$, with $`j=n,\ldots,1`$. For $`B`$ these two numbers exchange roles. All lie strictly between $`1/2`$ and one. Thus both transported tests are strictly positive, all their factors are regular there, and both $`c_A,c_B`$ have sign $`(-1)^n`$. In the product (1) of the half-step note the two zeta arguments $`(4j+2)u_n,(4j+4)u_n`$ are on the same side of one for every $`j\ge0`$. The other zeta arguments exceed two. Assuming the elliptic zero input of that note, the real shifted $`L^S`$ factors are positive. Hence $`R(u_n)>0`$, with no zero or pole. This proves
```math
\operatorname{sgn} R_A(u_n)=(-1)^{n+1},
          \qquad \operatorname{sgn} R_B(u_n)=(-1)^n.               \tag{13}
```
In the sum of the two continued principal parts the residue along the diagonal is therefore
```math
\boxed{\displaystyle
                     \frac{2}{4n+1}\big(R_B(u_n)-R_A(u_n)\big)
                             \ne0.}                                \tag{14}
```
In fact the two summands reinforce one another, since the slopes of $`s_{\rm diag}-s_A`$ and $`s_{\rm diag}-s_B`$ are opposite.

Equation (14) concerns the two principal parts. It would give a pole of the diagonal function if the full two-variable continuation existed near this point with at most these simple polar divisors and with the continued residues (12). In that case subtracting the two principal parts leaves a holomorphic function, since the residues are regular at the intersection and the two divisors are transverse. Neither existence there nor the exclusion of additional poles follows from (1). All $`u_n`$ here are less than $`1/2`$. The calculation therefore rules out cancellation **between these two contributions** but leaves open the extension to their intersections.
