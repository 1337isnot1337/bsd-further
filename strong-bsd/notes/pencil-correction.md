# An imprimitive correction for the quadratic pencil

Supplement to [`pencil-reflection.md`](pencil-reflection.md). Use its notation and the normalized local angular transform of [`ideal-reflections.md`](ideal-reflections.md). We keep the primitive coefficients unchanged. The extension to imprimitive vectors affects both the Fourier identity and continuation in the ideal variable.

## 1. A choice that cancels the two local denominators

At $`p\notin S`$ put $`z=p^{-s}`$, $`x=p^{-2w}`$. The primitive generating series $`\Phi_z`$ is the ideal zeta of the local quadratic order multiplied by $`(1-z)(1-z^2)`$. Equivalently it is $`H_s`$ in the local reflection note. For an order of index $`p^k`$ in its normalization and character $`\chi=1,-1,0`$ in the split, unramified nonsplit and ramified cases, write
```math
\Phi_z=\frac{1-z^2}{1-\chi z}P_k(z),\qquad
       P_k(z)=\sum_{j=0}^k(pz^2)^j
                      -\chi z\sum_{j=0}^{k-1}(pz^2)^j .          \tag{1}
```
This follows from the root recurrence in the pencil note. The terminal factor at $`k=0`$ in the ramified case is $`1-z^2`$.

Write $`b_{p^n}`$ for the coefficient at depth $`n`$ as in that note. On primitive vectors use its original definition. On imprimitive vectors take
```math
\begin{aligned}
      b_p(v)&=-a_p,\qquad b_{p^2}(v)=-1,\\
      b_{p^{2j+3}}(v)&=a_p(-1)^j
        \left(p^j\mathbf1_{p^{j+1}\mid v}
                     +p^{j+1}\mathbf1_{p^{j+2}\mid v}\right)
                                                   &&(j\ge0),\\
      b_{p^{2j+4}}(v)&=0                           &&(j\ge0).
 \end{aligned}                                                     \tag{2}
```
Divisibility of a vector means divisibility of both coordinates. Multiply the local coefficients over distinct primes. The normalized finite symplectic Fourier transform at depth $`n`$, with normalization $`p^{-n}`$ in dimension two, sends
```math
\mathbf1_{p^h\mid v}\quad\longmapsto\quad
                         p^{n-2h}\mathbf1_{p^{n-h}\mid v}.
```
Thus the extra pair in (2) is fixed, as is the depth-two indicator. The original depth-one calculation still applies, and at higher depths the primitive part extended by zero is fixed by cancellation over projective lifts. This proves exactly the same Fourier identity as (2) of [`pencil-reflection.md`](pencil-reflection.md). The new coefficients satisfy the same bound $`O_\epsilon(n^{1/2+\epsilon})`$ at modulus $`n`$, since $`|a_p|\le2\sqrt p`$. In particular the theta functional equation and the resulting reflection
```math
(w,s)\longmapsto(1-w,s+2w-1)                        \tag{3}
```
hold in their original region, for the series with (2).

For a primitive vector $`v`$, sum over common powers $`p^\ell v`$ with factor $`x^\ell`$. The local result is
```math
\begin{aligned}
    \Phi_z(v)+\frac{x}{1-x}C(x,z),\qquad
    C(x,z)&=1-a_p z-z^2+\frac{a_p z^3(1+px)}{1+pxz^2}\\
          &=(1-z^2)\left(1-\frac{a_p z}{1+pxz^2}\right).           \tag{4}
 \end{aligned}
```
Indeed the two indicator tails in (2) start at $`\ell=j+1,j+2`$, giving the geometric series. This derivation starts in absolute convergence and yields the indicated rational function. The origin generating function itself is $`C(1,z)`$. The local residue factor in the horizontal reflection at $`w=1`$ is therefore
```math
C(1,z/p)=(1-z^2/p)(1-a_p z/p+z^2/p).                    \tag{5}
```
In particular the product over good primes outside $`S`$ is exactly
$`1/(\zeta^S(1+2s)L^S(E,1+s))`$, where the superscript deletes the Euler factors at $`S`$. The leading limit (7) of the pencil note is unchanged.

## 2. A genuine section specialization far to the right

Keep fixed smooth real and locally constant exceptional cutoffs $`\rho`$ supported on compact subsets of the reduced split directions, and a nonnegative smooth radial function $`\psi`$ of compact support in $`(0,\infty)`$ and integral one. The analogue of (8) there is
```math
\mathcal Z^{\rm new}_\Psi(w,s)=
   \widetilde\psi(w)M_S(s)\sum_D \rho(D) H(D)^{-w} Z_D(s)
                                 \prod_{p\notin S}U_p(w,s;D),
 \quad M_S(s)=\frac{1}{\zeta(2s)\prod_{p\in S}(1+p^{-s})},          \tag{6}
```
where $`\widetilde\psi`$ is the Mellin transform,
```math
U_p=1+\frac{x}{1-x}\frac{C(x,z)}{\Phi_z}
       =1+\frac{x}{1-x}
          \frac{(1-\chi z)(1-a_p z/(1+pxz^2))}{P_k(z)} .           \tag{7}
```
The quotient in (7) cancels the factors at both $`z=1`$ and $`z=-1`$ of the original expression. The orders here use the maximal split order at each $`p\in S`$.

For $`\Re w`$ sufficiently large, (6) continues meromorphically in $`s`$ from the defining half-plane through $`s=0`$, holomorphically near zero. Here are details avoiding any implicit lower bound on $`P_k`$. Write $`Z_D(s)=L(\chi_D,s)\prod_{p\mid f_D}P_k(p^{-s})`$, where $`f_D`$ is the conductor of the quadratic order and $`L(\chi_D,s)=\zeta(s)`$ for the globally split algebra. At each conductor prime combine $`P_k U_p`$ into a sum by (7), cancelling the denominator. The other factors, with $`P_0=1`$, converge normally on $`\Re s\ge-1/10`$ for $`\Re w`$ sufficiently large, since $`|z|\le p^{1/10}`$ and $`1+pxz^2`$ is then uniformly separated from zero. The finitely many modified factors at conductor primes are bounded in product by $`H(D)^{O(1)}`$, by the finite sums (1) and $`f_D\le H(D)`$. The Dirichlet functions on compact subsets of this strip have polynomial conductor bounds away from the trivial-character pole, for example by their functional equation and the convexity bound. On the fixed support $`H(D)\asymp_\rho\|v_D\|^2`$ with $`v_D`$ a primitive representative. These bounds give normal convergence after removal of the common meromorphic scalars and the possible pole at $`s=1`$, for $`\Re w`$ large. All exponents in the conductor bounds can be taken uniform in any fixed bounded real strip containing zero and the initial region.

At $`s=0`$ the nonsplit terms vanish by total reality and the zero at zero of the nontrivial even Dirichlet function. The combined conductor factors remain finite. In the split case $`P_k(1)=p^k`$, every $`U_p(w,0;D)=1`$, and $`Z_D(0)=-H(D)/2`$. Therefore for $`\Re w`$ large the **continued** specialization is
```math
\mathcal Z^{\rm new}_\Psi(w,0)=2^{-|S|}\widetilde\psi(w)
             \sum_{D\ {\rm globally\ split}}\rho(D)H(D)^{1-w}.     \tag{8}
```
In particular this is more than a substitution in each summand. The right side is then a continuation in the one variable $`w`$ to $`\Re w>1`$ by the point lattice estimate.

## 3. Why the shorter correction fails at the complex boundary

Consider instead the extension with $`b_{p^2}(v)=a_p-1`$ and all higher coefficients zero on imprimitive vectors. Its correction is $`C_{\rm old}(z)=(1-z)(1+(1-a_p)z)`$. It preserves Fourier symmetry and the real one-sided termwise specialization of the pencil note. However, even far to the right in $`w`$, it can prevent meromorphic continuation through $`s=0`$.

On the trivial torsor choose a rational split reduced direction $`D_0`$. Take nonnegative cutoffs supported in compact subsets of reduced split directions, positive at $`D_0`$, and excluding every other direction with $`H(D)\le H(D_0)`$. This is possible by first taking a compact support and using $`H(D)\asymp_\rho\|v_D\|^2`$ there. For infinitely many primes $`p\notin S`$ we have $`a_p\ne0`$. For example primes splitting completely in the field of the 3-torsion have $`a_p\equiv2\bmod3`$ outside a finite set, by the Weil pairing and the rationality of the torsion on reduction. Infinitude here follows already from a primitive integral generator of this Galois field and the infinitely many prime divisors of values of its minimal polynomial, since a degree-one prime outside the discriminant and index implies complete splitting.

Discard primes dividing the conductor for $`D_0`$, and put $`s_p=i\pi/\log p`$. Take only $`p`$ large enough that the fixed meromorphic scalars of (6) are finite and nonzero at $`s_p`$, as is $`Z_{D_0}(s_p)`$. For $`\sigma>0`$ the old series has continuation to $`s=s_p+\sigma`$ near this point when $`\Re w`$ is large. In fact the argument of §2 applies on compact subsets of $`\Re s>0`$, with
```math
P_k U_p^{\rm old}
            =P_k+\frac{x}{1-x}\frac{(1-\chi z)(1+(1-a_p)z)}{1+z}
```
at the conductor primes and the same formula with $`P_0=1`$ elsewhere. On approaching $`s_p`$ the denominator $`1+p^{-s}`$ vanishes simply, while $`C_{\rm old}(-1)=2a_p\ne0`$.

For $`q\ne p`$ one has $`|1+q^{-\sigma-s_p}|\gg_p 1/q`$ uniformly for $`\sigma\ge0`$. Indeed the distance of $`\log q/\log p`$ to an odd integer is $`\gg_p 1/q`$ by comparing $`q`$ with the distinct integral odd powers of $`p`$. Decreasing the radius from one can reduce the distance to $`-1`$ by at most a fixed factor. Thus at all these primes the corrections without $`P_k`$ are bounded by $`O_p(q^{3/2-2\Re w})`$ beyond the constant term. The same summable bound applies to the additive corrections to $`P_k`$ at conductor primes. With the same polynomial height bounds as above, after multiplying the $`p`$-factor by $`\sigma`$ one can take the limit inside (6). This gives a holomorphic function
```math
L_p(w)=\lim_{\sigma\downarrow0}\sigma
                           \mathcal Z^{\rm old}_\Psi(w,s_p+\sigma)
```
in a fixed far right half-plane, independent of $`p`$ in its lower bound on $`\Re w`$.

This function is not identically zero. On the $`D_0`$ term $`P_0=1`$ at $`p`$, $`\chi=1`$, and the residue of the correction there is $`2a_p p^{-2w}/((1-p^{-2w})\log p)`$. As $`w`$ tends to positive real infinity, divide $`L_p(w)`$ by $`\widetilde\psi(w)H(D_0)^{-w}p^{-2w}`$. All other directions tend to zero in the sum by the strict height gap and the polynomial bounds. Indeed every residue at $`p`$ contains $`p^{-2w}/(1-p^{-2w})`$. All other corrections on $`D_0`$ tend to their uncorrected values. The limit is nonzero. The union of the zero sets of these $`L_p`$ in the real half-line is countable. For every other sufficiently large real $`w`$, the old series thus has radial blowups at infinitely many distinct $`s_p\to0`$. A meromorphic function on a neighborhood of zero could not have this property. Formula (7) removes this obstruction.

## 4. The two reflections on $`w+s=1`$

The section equation for a real split quadratic order, with $`H(D)=\sqrt{|\operatorname{disc}\mathcal O_D|}`$, is
```math
Z_D(s)=H(D)^{1-2s}
             \frac{\Gamma_{\mathbb R}(1-s)}{\Gamma_{\mathbb R}(s)}
                      Z_D(1-s),\qquad
                 \Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2).
```
For a complex quadratic order the gamma ratio has arguments $`2-s`$ and $`s+1`$, since $`\Gamma_{\mathbb C}(s)/\Gamma_{\mathbb R}(s)=\Gamma_{\mathbb R}(s+1)`$. These are the ratios in [`real-quartic.md`](real-quartic.md). In (6) the real split equation sends $`(w,s)`$ to $`(w',s')=(w+2s-1,1-s)`$. Relative to the transformed term the scalar from the radial and archimedean factors is
```math
\frac{\widetilde\psi(w)M_S(s)}
            {\widetilde\psi(w')M_S(s')}
                      \frac{\Gamma_{\mathbb R}(1-s)}
                           {\Gamma_{\mathbb R}(s)} ,                \tag{9}
```
where division by a zero is avoided by cross multiplication. Additionally each factor $`U_p(w,s;D)`$ has to be compared with $`U_p(w',s';D)`$. This is an identity of individual factors and does not imply convergence of the transformed product.

On $`w+s=1`$, with $`0<s<1/2`$, the two parameter changes both give $`(s,w)`$. Write $`z'=p^{s-1}`$, $`x=(z')^2`$ and $`c=a_p/(1+p^{-1})`$. The normalized primitive angular factor is
```math
A(w,s)=(1-x)\Phi_z+x C(x,z),\qquad
        R(w,s)=A(w,s)/\Phi_z=(1-x)U_p(w,s).
```
Then the normalized angular Fourier transform fixing constants satisfies
```math
D_s A(w,s)=A(s,w).                    \tag{10}
```
To verify this, put $`r_j(v)=\#\{y\bmod p^j:y^2=F(v)\}`$ for $`j\ge1`$, and put $`r_0=\mu=n_p/(p+1)`$ for this calculation only. Conditional averaging over projective lifts to the previous depth sends $`r_j`$ to $`r_{j-1}`$, by the simple-root and branch-lift arguments of the pencil note. Thus
```math
\Phi_z=1+z(\mu-1)+\sum_{j\ge1}z^j(r_j-r_{j-1}).
```
The series converges in $`L^1`$ since all $`r_j\ge0`$ have the same mean. The transform $`D_s`$ fixes constants and multiplies the $`j`$-th difference by $`\beta(z'/z)^j`$ with $`\beta=(1-z^2)/(1-(z')^2)`$. It follows immediately that the nonconstant components in (10) agree. The means agree as well, since
```math
\begin{aligned}
  \langle A(w,s)\rangle
     &=(1-(z')^2)(1-a_p z/(p+1))
                         +(z')^2(1-z^2)(1-c z)\\
     &=1-p^{-2}-\frac{a_p(1-p^{-1})}{p+1}(z+z').
 \end{aligned}
```
Here $`zz'=1/p`$. In the second line the coefficient of $`z+z'`$ follows by expanding the first line.

The section transformation has an additional direction dependence. Even at $`k=0`$ equation (1) gives
```math
R(w,s)=1-(\chi+c)z'/p+c\chi/p^2,\qquad
   R(s,w)=1-(\chi+c)z/p+c\chi/p^2.                                \tag{11}
```
Their ratio depends on $`\chi`$ when $`z\ne z'`$ because $`c^2<p^2`$ by Hasse. The factor $`U_p(w,s)/U_p(s,w)`$ also contains the scalar $`(1-z^2)/(1-(z')^2)`$. Its product over $`p\notin S`$ would be $`\zeta^S(2w)/\zeta^S(2s)`$ under zeta regularization, outside ordinary product convergence here. Hence (10) does not give a scalar joint equation.

## 5. A regularized ratio on split sections

For every fixed globally split direction and $`s\downarrow0`$, define the regularization of the product of $`R(w,s)/R(s,w)`$ over $`p\notin S`$ by extracting
```math
L^S(E,1+s)\zeta^S(1+s)\zeta^S(1+2s).
```
Indeed at primes outside the conductor, $`\chi=1`$ and (11) gives
```math
\frac{R(w,s)}{R(s,w)}
     (1-a_p z/p+z^2/p)(1-z/p)(1-z^2/p)
                           =1+O(p^{-3/2+4\eta})
```
on $`|s|\le\eta`$ for $`\eta>0`$ sufficiently small, at all large primes. This follows by comparing $`1-a_p z/p+z^2/p`$ directly with the second expression in (11). The residual Euler product converges normally near zero. At every prime in the product including the conductor primes, $`R(1,0)=1-p^{-2}`$ by (7), and
```math
R(0,1)=\frac{(1-p^{-1})(1-a_p/(p+1))}{P_k(1/p)}
                        =(1-p^{-1})\,n_p/(p+1)
```
since $`P_k(1/p)=1`$ for split orders. Thus the local residual value is $`(1-p^{-2})^2`$. With $`r_{\rm an}`$ the analytic rank, the regularized product has asymptotic
```math
\frac{C_E}{2\zeta(2)^2}\,
               s^{r_{\rm an}-2}
               \prod_{p\in S}\frac{L_p(E,1)^{-1}}{(1+p^{-1})^2}.
```
This only evaluates a corrected Euler ratio for a fixed split section. In particular it is not an exchange of this limit with the global sum.

## 6. A remaining obstruction in odd positive rank

In (8) take the trivial torsor and fixed nonnegative cutoffs positive at a split direction from a nontorsion point. On their compact supports,
$`\log H(D_P)=2H_E(P)+O_\rho(1)`$, since $`\log\|v_D\|=H_E(P)+O(1)`$ for the $`x`$-map with the canonical logarithmic $`x`$-height $`H_E`$, and the quartic is bounded away from zero in normalized coordinates. Let $`\overline\rho`$ be the Haar average of the pullback of the angular cutoffs on the closure of the diagonal $`E(\mathbb Q)`$ in $`\prod_{v\in S\cup\{\infty\}}E(\mathbb Q_v)`$. It is positive by continuity and the chosen point. Then
```math
\mathcal Z^{\rm new}_\Psi(1+u,0)\sim
          2^{-1-|S|}\,\widetilde\psi(1)\,\overline\rho
            \frac d{\sqrt{R_E}}\left(\frac{\pi}{2u}\right)^{r/2}
                          \qquad(u\downarrow0)
```
for positive algebraic rank $`r`$. Indeed the weighted Gaussian measures on the point lattice, including uniform torsion, become invariant under every fixed rational translation, since the ratio of the total variation of the translated Gaussian difference to the total mass tends to zero by scaling and lattice integration. Every weak limit on the compact closure is therefore invariant under a dense subgroup and equals Haar probability. The total mass follows by ordinary Gaussian lattice counting. The finitely many branch points are negligible and the two signs of $`P`$ give the extra factor $`1/2`$.

For odd $`r`$ the displayed exponent rules out a meromorphic continuation of this one-variable specialization across $`w=1`$. In particular a joint meromorphic continuation compatible with (8) along the line $`s=0`$ up to that point cannot suffice. A two-variable meromorphic germ whose restriction is defined generically along that line has a meromorphic restriction there, with integral Laurent exponents. This observation leaves open more general singular behavior or continuation on a cover. Neither the Fourier identity nor the repair of the poles in §3 proves the missing comparison of leading constants.
