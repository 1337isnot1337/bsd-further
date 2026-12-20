# A global tube for the three incidence reflections

> The [local check](incidence-audit.md) covers only its first three sections. It gives no global comparison of residues.

Supplement to [`incidence-recursion.md`](incidence-recursion.md) and [`incidence-braid.md`](incidence-braid.md). Use the regular solution with the simultaneous pencil normalization (17) of the recurrence note. We use the uniform estimate
```math
\|H_{ijk}\|_\infty\le K(1+i+j+k)^M D^{\min(i,j,k)}
                      \quad(K,M,D\ge1).                            \tag{B}
```
For the solution of zero angular mean at the positive diagonal ties this is (11) of [`incidence-symmetrizer.md`](incidence-symmetrizer.md). Section 11 of the recurrence note proves an absolute exponential bound for the scalar coefficients giving the normalization (17). In the convolution the $`n`$-th term shifts the indices by $`(n,n,2n)`$, so $`n\le\min(i,j,k)`$. Enlarging the constants gives (B) also for the normalized solution. Sections 1–4 apply with either choice. Sections 5–6 use (17).

## 1. Statement

Take the integral smooth bidegree $`(2,2)`$ incidence curve $`X`$ and its two projections as in the recurrence. Enlarge the finite exceptional set $`S`$ to include $`2`$, the bad primes of the data and the primes $`p\le D`$. At a good prime put
```math
\lambda=p^{-1},\quad A=p^{1-2a},\quad B=p^{1-2b},\quad C=p^{1-s}.
```
For the real parts use
```math
\alpha=2\Re a-1,\quad \beta=2\Re b-1,\quad \sigma=\Re s-1,\qquad
 U=\Re u=\sigma+(\alpha+\beta)/2,\qquad u=a+b+s-2 .
```
The parameter reflections are
```math
\begin{aligned}
 X_1(a,b,s)&=(1-a,b,s+2a-1),\\
 X_2(a,b,s)&=(a,1-b,s+2b-1),\\
 D_0(a,b,s)&=(a+s-1,b+s-1,2-s).
\end{aligned}
```
They fix $`u`$. On $`(\alpha,\beta)`$ the first two change the respective signs and the third sends the pair to $`(2U-\beta,2U-\alpha)`$.

Let $`\Psi`$ be a Schwartz test in two vector arguments at the real and exceptional places, even separately over the reals and invariant under independent scalar units in each argument at each finite place. Write $`\mathscr F_i`$ for the partial determinant Fourier transform with the self-dual measures and characters of [`pencil-reflection.md`](pencil-reflection.md). For primitive integral columns $`v,w`$ define
```math
\begin{split}
 W_\Psi(v,w;a,b)
 &=\sum_{\mathbf l,\mathbf m\in\mathbb Z^S}
     \prod_{p\in S}p^{-2al_p-2bm_p}
       \int_0^\infty\!\!\int_0^\infty t^a y^b\\
 &\qquad\cdot\Psi\big((\sqrt t\,v,\sqrt y\,w)_\infty,
                   (p^{l_p}v,p^{m_p}w)_{p\in S}\big)
                              \frac{dt}t\frac{dy}y .
\end{split}                                                         \tag{1}
```
Only the weight following the product is inside the integral. For $`\Re a,\Re b>0`$ this is $`\|v\|^{-2a}\|w\|^{-2b}`$ times a bounded angular function, locally uniformly in the parameters. In fact finite supports bound the negative valuation indices, geometric series handle the positive indices, and the real test has rapid decay. Use Euclidean norms at infinity.

The starting sum, over pairs of primitive columns modulo separate signs, includes all incidence pairs,
```math
\mathcal H_\Psi(a,b,s)=\sum_{v,w} W_\Psi(v,w;a,b)
                  \prod_{p\notin S}H(A,B,C;v,w).                   \tag{2}
```
It converges absolutely for $`\Re a,\Re b>1,\ \Re s>2`$.

**Theorem.** The sum (2) continues meromorphically to the tube
```math
\boxed{U>1,\qquad 1-U<\Re a,\Re b<U.}                           \tag{3}
```
The following entire polynomial multiplier clears its poles in that tube,
```math
P(a,b,s)=a(a-1)b(b-1)
        \prod_{\varepsilon,\eta\in\{0,1\}}
           \big(s-2+\varepsilon(2a-1)+\eta(2b-1)\big).             \tag{4}
```
The two Fourier equations hold throughout (3),
```math
\mathcal H_\Psi=\mathcal H_{\mathscr F_1\Psi}\circ X_1
                     =\mathcal H_{\mathscr F_2\Psi}\circ X_2 .     \tag{5}
```
There is a direct divisor equation on the common box
```math
1<\Re a,\Re b<U .                         \tag{6}
```
For this equation one removes an explicit incidence term, as in §3 below. On tests supported away from incidence at the real and exceptional places the third equation also continues the sum past (3).

## 2. Fourier summation

At a good prime use the angular probability measures of the recurrence. For depths $`r,h\ge0`$ use the local coefficients
```math
L_{rh}=(1-\lambda A)^{[r=0]}(1-\lambda B)^{[h=0]}
                         \Delta_r^v\Delta_h^w H .
```
Here $`\Delta_0`$ denotes averaging. At each $`C`$-degree $`k`$, equations (2) of the recurrence show that the coefficient is a polynomial supported on
```math
0\le i\le k-r,\qquad 0\le j\le k-h .
```
Indeed the two factors at zero depth clear precisely the two geometric tails. Each coefficient satisfies (B) with an absolute multiple of $`K`$, by the triangle inequality and monotonicity of $`\min(i,j,k)`$ in each index. The degree-zero term in $`C`$ is one for $`r=h=0`$ and zero otherwise. Polynomial reversal gives
```math
L_{rh}\circ X_1=A^r L_{rh},\qquad
      L_{rh}\circ X_2=B^h L_{rh}.                                 \tag{7}
```

Let $`M(a)=\max(0,1-\Re a,1-2\Re a)`$. Work in the Fourier tube
```math
\sigma>1+M(a)+M(b)
 \quad\Longleftrightarrow\quad
 U>1+\tfrac12\big(\max(1,|\alpha|)+\max(1,|\beta|)\big).            \tag{8}
```
For each $`k\ge1`$, sum the supremum norms of its monomials over all depths, including the weights $`p^{r M(a)+h M(b)}`$. The result is
```math
\ll (1+k)^{M+4} D^k
                 p^{-k(\sigma-M(a)-M(b))}.
```
This follows from $`i+r,j+h\le k`$ and $`M(a)\ge\max(0,-\alpha)`$, with the same bound for $`b`$. There is local uniform summability over $`k,p`$, even with an extra $`p^{\epsilon(r+h)}`$ for sufficiently small $`\epsilon>0`$ on each compact subset. Indeed $`p>D`$ and the exponent of decay can be kept strictly greater than one. In particular the series in (7) converge throughout their common invariant tube. For $`\Re a,\Re b>1`$ and $`\Re s>2`$ the two zero-depth factors can also be removed with absolutely convergent products, proving the initial convergence claim including incidence.

On vectors extend $`L_{rh}`$ by zero at imprimitive first vectors when $`r>0`$, and independently in the second variable when $`h>0`$. At depth zero in either variable the coefficient is independent of that vector. Define, for $`n,m\ge1`$ prime to $`S`$,
```math
L_{n,m}(v,w)=\prod_{p\notin S}
                         L_{v_p(n),v_p(m)}(v,w).
```
The unused-prime factors are included, without division. The notation $`L_{n,m}`$ denotes a global periodic function. The local factors $`L_{rh}`$ in its definition are taken at the indicated prime. Set $`\mathcal U_S=\mathbb Z[1/p:p\in S]`$ and define initially
```math
E_{n,m;\Psi}=\frac14\int_0^\infty\!\!\int_0^\infty
   \sum_{v,w\in\mathcal U_S^2\setminus\{0\}}
         L_{n,m}(v,w)\Psi(\sqrt t\,v,\sqrt y\,w)
                         t^a y^b\frac{dt}t\frac{dy}y .             \tag{9}
```
Here only the real vectors are rescaled. The signs give the factor $`1/4`$.

In the initial tube $`\sum_{n,m}E_{n,m;\Psi}=\mathcal H_\Psi`$. To check this, write the first nonzero vector uniquely as a primitive integral vector times a positive scalar in $`\mathcal U_S`$, which is a product of a positive integer prime to $`S`$ and prescribed powers $`p^{l_p}`$ at $`S`$. Do the same for the second. Mellin changes of variables and unit invariance give (1) for the powers at $`S`$. At a good prime the first common divisor has valuation zero at positive depth, while at depth zero summing over that valuation gives $`1/(1-\lambda A)`$, canceling the inserted factor. Likewise in the second coordinate. Summing the angular components reconstructs $`H`$, which follows by summing at each $`C`$-degree and using the absolute bound in (8). These estimates also justify all rearrangements of the starting sums.

For completeness the finite Fourier equation in the first coordinate is
```math
\sum_{v\bmod n} L_{n,m}(v,w)e^{2\pi i\det(v,z)/n}
                   =n L_{n,m}(z,w).
```
At positive depth $`r`$, summing over the units on a primitive line gives the difference $`p^r{\bf1}_{p^r\mid\det(v,z)}-p^{r-1}{\bf1}_{p^{r-1}\mid\det(v,z)}`$. The second term vanishes after summing with the exact-depth function. The first selects the direction of $`z`$ when primitive and vanishes after summation otherwise. The Chinese remainder theorem introduces only scalar units. The same identity holds for $`m`$.

Apply the double Mellin–Poisson computation in §2 of [`incidence-conductors.md`](incidence-conductors.md) with this fixed periodic function at each parameter. In the first variable theta inversion including the origin has multiplier $`1/(nt)`$ at the new scale $`1/(n^2t)`$. Excluding the origin gives a correction only for $`n=1`$, with simple poles at $`a=0,1`$. Splitting at $`t=1/n`$ bounds the two nonzero-vector integrals by $`O_\epsilon(n^{M(a)+\epsilon})`$ after removing the coefficient norm. This uses the $`O(t^{-1})`$ small-scale lattice bound, rapid decay at large scale and the reflection multiplier $`n^{1-2a}`$. Applying the same reasoning in the second variable gives a bound for (9) after clearing the height poles,
```math
\ll_\epsilon \|L_{n,m}\|_\infty
                       n^{M(a)+\epsilon}m^{M(b)+\epsilon}.
```
The estimates for (8) sum this normally on compact sets. Under $`X_1`$ the change of $`L_{n,m}`$ itself is exactly $`n^{1-2a}`$ by (7), so it absorbs the Mellin–Poisson multiplier, and similarly for $`X_2`$. This proves (5) throughout (8).

## 3. Direct continuation in the divisor box

Put $`d_p=v_p(F(v,w))`$ and
```math
\alpha_*=\min(\alpha,\alpha+2\sigma),\qquad
   \beta_*=\min(\beta,\beta+2\sigma),\qquad
   \sigma^-=\max(0,-\sigma).
```
Then (6) says exactly $`\alpha_*,\beta_*>1`$, since $`\alpha+2\sigma=2U-\beta`$ and $`\beta+2\sigma=2U-\alpha`$. This box is invariant under $`D_0`$.

**Off incidence.** At finite $`d=d_p`$, (3) of the recurrence restricts $`k`$ to $`0\le k\le2i+2j+d`$. For fixed $`i,j`$, the absolute sum over $`k`$ is therefore at most
```math
\ll(1+i+j+d)^{M+1} D^{\min(i,j)}
                p^{-i\alpha_*-j\beta_*}p^{d\sigma^-}.
```
At $`d=0`$ the term with $`i=j=0`$ is exactly one. The remaining sum there is $`O(p^{-\min(\alpha_*,\beta_*)})`$, using $`D<p`$. To see this directly, allocate $`D^{\min(i,j)}`$ to at most $`i+j-1`$ of the exponent units when $`i+j>0`$, leaving the first full decay power and a convergent geometric majorant with polynomial factors. The same sum at $`d>0`$, including its constant term, is $`O((1+d)^{M+1}p^{d\sigma^-})`$. All bounds are locally uniform. Consequently with $`N=\prod_{p\notin S}p^{d_p}`$ the absolute product costs $`O_\epsilon(N^{\sigma^-+\epsilon})`$. Indeed factors of the form $`c(1+d)^m`$ over primes dividing $`N`$ cost $`O_\epsilon(N^\epsilon)`$, by treating finitely many small primes separately.

As $`N\le|F(v,w)|_\infty\ll\|v\|^2\|w\|^2`$, the off-incidence sum converges normally throughout (6). Here $`\Re a,\Re b>1+\sigma^-`$, exactly the margin needed to absorb the above loss. At finite valuation the local polynomials reverse as
```math
H(A,B,C;v,w)=C^{d_p}H(AC^2,BC^2,C^{-1};v,w).
```
Therefore the factor in (2) under the divisor equation is $`N^{1-s}`$.

**On incidence.** By smooth lifting, for each fixed $`i,j`$ the coefficients on the curve stabilize at $`m=2i+2j`$, as in §10 of [`incidence-recursion.md`](incidence-recursion.md). At $`k\ge m,\ k>0`$ replace the pair by one agreeing modulo $`p^k`$ with valuation exactly $`k`$. The depth bounds and the reversal at this valuation give the value of the $`m`$-th coefficient at the original point. Thus the local expression
```math
J_p(P)=\sum_{i,j\ge0} A^iB^j
     \sum_{k=0}^{2i+2j} C^k\big(H_{ijk}(P)-H_{ij,k-1}(P)\big),
                \qquad H_{ij,-1}=0,                              \tag{10}
```
equals $`(1-C)H`$ on the curve initially. The same estimate as at $`d=0`$ above gives $`J_p=1+O(p^{-\min(\alpha_*,\beta_*)})`$ uniformly on the curve throughout (6). Since the two projections together embed the curve, the exact contribution is
```math
\mathcal I_\Psi=\zeta^S(s-1)
      \sum_{P\in X(\mathbb Q)} W_\Psi(x(P),y(P);a,b)
                      \prod_{p\notin S} J_p(P),                   \tag{11}
```
where $`x(P),y(P)`$ use primitive integral representatives. The sum after removing the zeta factor converges normally by comparison with all pairs in (6). This proves the continuation of (2) to (6), with $`(s-2)\mathcal H_\Psi`$ holomorphic there.

**Angular statement of the divisor equation.** Use a smooth real and locally constant exceptional angular function $`f`$ on the product of the projective pairs, with weight $`f\|v\|^{-2a}\|w\|^{-2b}`$. Write $`\mathcal H[f]`$ and $`\mathcal I[f]`$ for the resulting series. These are instances of (1) with exceptional tests supported on primitive columns. For instance take the real radial test in the first argument to be $`\|v\|^{-2a}\varphi(\|v\|^2)`$ with smooth compact support in $`(0,\infty)`$ and $`\int\varphi(t)\,dt/t=1`$, and use the analogous second factor. Include $`f`$ in the angular variables. Such parameter-dependent tests are entire in Schwartz space. More generally the proofs for the two boxes work for holomorphic families with common finite levels and supports locally, by the same locally uniform seminorm estimates.

For $`F\ne0`$, put
```math
\delta(v,w)
  =|F(v/\|v\|,w/\|w\|)|_\infty
          \prod_{p\in S}|F(v,w)|_p
  =\frac{N}{\|v\|^2\|w\|^2}.
```
Then in (6) there is the identity
```math
(\mathcal H-\mathcal I)[f](a,b,s)
    =(\mathcal H-\mathcal I)[f\delta^{1-s}](a+s-1,b+s-1,2-s).     \tag{12}
```
Here the right side means the weighted off-incidence sum whenever the altered test is singular. Its absolute convergence follows term by term from the left side. If $`f`$ vanishes near the local incidence set at each indicated place, the altered test belongs to the same class, holomorphically in the parameters, and both incidence terms vanish.

## 4. Convex continuation

For each subset $`I\subset\{1,2\}`$, let $`X_I,\mathscr F_I`$ be the products of the corresponding commuting reflections and transforms, including the identity for the empty set. On the image of (6) by $`X_I`$ define the continuation by $`\mathcal H_{\mathscr F_I\Psi}(X_I(a,b,s))`$ from (6). In the case of a family, the test being transformed is always the original test evaluated at $`(a,b,s)`$. These four open boxes have disjoint real bases, specified by the two signs of $`\alpha,\beta`$ and $`1<|\alpha|,|\beta|<2U-1`$. Each meets the Fourier tube (8). The definitions agree on these intersections because $`X_I`$ preserves (8) and the original boxes intersect there exactly in the initial region before reflection. Hence this procedure defines a single meromorphic function on a connected tube. By §§2–3 multiplying by (4) makes it holomorphic there.

By Bochner's tube theorem a holomorphic function on a connected tube in $`\mathbb C^3`$ extends to the tube over the convex hull of its real base. Work in the invertible real affine coordinates $`U,\alpha,\beta`$. The base in question is contained in
```math
U>1,\qquad |\alpha|,|\beta|<2U-1 .
```
Conversely at every fixed $`U>1`$ the four open corner boxes alone have this entire square as their convex hull. Indeed any interior point lies in a rectangle with vertices $`(\pm c,\pm d)`$ for $`1<c,d<2U-1`$. This proves (3) after dividing by (4). Equation (5) follows throughout by meromorphic uniqueness, since the domain is invariant under both reflections.

For an angular test $`f`$ supported away from incidence at every indicated place, (12) gives a further continuation of $`\mathcal H[f]`$. Apply the just-proved theorem to the holomorphic family of angular tests $`f\delta^{1-s}`$ at the parameters $`D_0(a,b,s)`$. The new tube is
```math
U>1,\qquad 1<\alpha,\beta<4U-1 .                \tag{13}
```
Its intersection with (3) is (6), where equality was established directly. Thus for these tests the function extends meromorphically to the tube over the convex hull of (3) and (13), clearing $`P\cdot(P\circ D_0)`$ before applying Bochner again. A partial Fourier transform need not preserve this support condition. In particular iteration with no additional information about the transformed angular distributions would require further justification.

## 5. Global incidence residue at $`s=2`$

Write $`Z(t)=\zeta^S(t)`$ and $`\kappa_S=\prod_{p\in S}(1-p^{-1})`$. Put $`v_0=a+b`$, using this subscript to distinguish the parameter from a vector. Define
```math
\begin{split}
 \mathcal Z(a,b)&=
 \prod_{n\ge1}\frac{Z(4nv_0)Z(4nv_0+2)}
                         {Z(2nv_0)Z(2nv_0+1)}\\
 &\quad\cdot\prod_{n\ge0}
   Z(2a+2nv_0)Z(1+2a+2nv_0)Z(2b+2nv_0)Z(1+2b+2nv_0).
\end{split}                                                        \tag{14}
```
For a fixed angular test $`f`$ as in §3 write
```math
\Theta_f(a,b)=\sum_{P\in X(\mathbb Q)}
      f(x(P),y(P))\,\|x(P)\|^{-2a}\|y(P)\|^{-2b}.
```
Here the norms of the directions are the Euclidean lengths of primitive representatives. The residue in the original coordinate $`s`$, with $`a,b`$ held fixed, is
```math
\boxed{\displaystyle
   R_f(a,b)=\operatorname{Res}_{s=2}\mathcal H[f]
          =\kappa_S\mathcal Z(a,b)\Theta_f(a,b).}                  \tag{15}
```
It continues separately as a meromorphic function on $`\Re(a+b)>0`$.

Indeed at $`s=2`$, $`C=\lambda`$ and (10) is the local value $`(1-\lambda)H(A,B,\lambda;P)`$. In (19) of the recurrence note this means using the two parameters $`p^{-2a},p^{-2b}`$, with $`q=p^{-2v_0}`$. Formula (18) there gives this value independently of $`P`$. Convergence in (6) justifies evaluating the formal identity, by (B) and the geometric bounds in §3. The factors $`D_0(t)^{-1}`$ of that formula, with $`D_0(t)=(1-t)(1-\lambda t)`$ in its notation, give the second line of (14). For the first line use $`1/(1+y)=(1-y)/(1-y^2)`$ for both $`y=q^n,\lambda q^n`$. All products converge absolutely at $`\Re a,\Re b>1`$. The residue of $`Z(s-1)`$ is $`\kappa_S`$. The off-incidence sum is regular there. This proves (15) first on (6) at $`s=2`$.

On compact sets in $`\Re v_0>0`$ the tails in (14) converge normally to nonzero holomorphic factors, since $`Z(t)=1+O(2^{-\Re t})`$ for $`\Re t\ge2`$. The remaining finitely many factors are meromorphic. If the torsor has a rational origin, write $`h=2\widehat h`$ for the canonical logarithmic $`x`$-height on the rational group. Both logarithmic projective heights are $`h(P)+O(1+\sqrt{h(P)})`$, by the degree-two height comparison of §5 of the braid note. Hence the theta sum is normally convergent for $`\Re v_0>0`$, including when the real parts of the individual exponents have different signs. If the torsor has no rational point it is identically zero. Meromorphic uniqueness now proves the stated continuation of the residue and identifies it with the residue wherever (3) meets $`s=2`$. On that intersection, $`\Re a,\Re b>0`$ and $`\Re v_0>1`$, so the only possible poles in (15) are $`2a=1`$ and $`2b=1`$. These are exactly the single reflected incidence factors of (4) on this face. The factor from reflecting both variables is $`2v_0-2`$, outside the open intersection.

## 6. Comparison with the two height residues

Use probability averages $`P_1,P_2`$ on the respective angular coordinates at infinity and $`S`$. On the real projective line this is $`d\theta/\pi`$ over a half-circle, and at finite places it is uniform projective probability. Write
```math
\begin{split}
 e_S&=\frac{\pi}{2}\prod_{p\in S}(1-p^{-2}),\\
 \mathcal A(s,u)&=Z(s)Z(2s)
    \prod_{n\ge1}Z(2nu+s)Z(2nu+1-s)\\
 &\hspace{40mm}\cdot Z(4nu+2s)Z(4nu+2-2s).
\end{split}                                                         \tag{16}
```
In (16) all four $`n`$-dependent factors are inside the product. For the second pencil let $`\mathcal F_2[g](b,s)`$ be (2) of [`global-reflections.md`](global-reflections.md) with the one-coordinate radial convention of §3 and angular test $`g`$. Thus its starting primitive expansion is the sum of $`\|w\|^{-2b}g(w)\prod_{p\notin S}G^*_{x_p}(w)`$, $`x_p=p^{1/2-s}`$. Define $`\mathcal F_1`$ symmetrically.

At $`a=1`$ the exact residue is
```math
\operatorname{Res}_{a=1}\mathcal H[f]
  =e_S \mathcal A(s,b+s-1)\mathcal F_2[P_1 f](b,s).                \tag{17}
```
At $`b=1`$ interchange the coordinates. For the double residue one obtains
```math
\boxed{\displaystyle
  T_f(s)=\operatorname{Res}_{b=1}\operatorname{Res}_{a=1}\mathcal H[f]
      =e_S^2(P_1P_2 f)\,\mathcal A(s,s)\,\frac{K(s)}{H(s)} .}       \tag{18}
```
Here $`K/H`$ is the normalized scalar of [`half-step.md`](half-step.md) (1). In particular
```math
\frac{K(s)}{H(s)}=
    \prod_{j\ge0}
       \frac{Z((4j+4)s)Z(2+(4j+4)s)}
            {Z((4j+2)s)Z(2+(4j+2)s)}
       \frac{L^S(E,1+(2j+2)s)}{L^S(E,1+(2j+1)s)}.                 \tag{19}
```

To see this, work first at large $`\Re s,\Re b`$. The first pole in (9) comes only from $`n=1`$. The zero-frequency integral at the real place is $`\pi`$ times the angular probability average by polar coordinates and radial normalization. At $`p\in S`$ the mass of the primitive vectors is $`1-p^{-2}`$. Removing the first sign gives $`e_S`$. At each remaining prime the first zero-depth multiplier at $`a=1`$ is $`1-\lambda^2`$. By (17) of the recurrence note it cancels the same factor on the other side of the mean formula. The good product now contributes the reciprocal of $`(1-z)(1-z^2)L(x,q)`$ at each prime, with $`z=p^{-s},\ z'=p^{s-1}`$ and $`q=p^{-2(b+s-1)}`$. This gives exactly (16). What remains is the one-coordinate Mellin sum, proving (17). Taking its second residue gives $`e_S P_1P_2 f`$ times (19), by (4) of the global reflections note. Alternatively both zero depths can be taken first in (9), giving the same answer in either order.

The height face $`a=1`$ of (3) is connected, with $`\Re(b+s-1)>1,\ 1-\Re(b+s-1)<\Re b<\Re(b+s-1)`$. Formula (17) gives a meromorphic continuation of the indicated marginal there, by division by the explicit scalar. This agrees with the original pencil series by uniqueness. The double height face in (3) is $`\Re s>1`$, where the products in (18)–(19) are normally convergent. At $`b=1,s=2`$ the factor $`\mathcal A(s,b+s-1)`$ is finite and nonzero. Formula (15) is regular at $`a=1`$ for generic $`b`$ on its intersection with (3), and symmetrically at $`b=1`$. Consequently the mixed height and $`s=2`$ residues vanish there. For instance the face restriction
```math
R_f(1,b)=\kappa_S\mathcal Z(1,b)\Theta_f(1,b)
```
is a value at $`a=1`$. In a neighborhood of $`b=1,s=2`$ the height residue (17) has at most the remaining pole $`b=1`$, with no $`s=2`$ pole. This follows also from (4) by taking the two Laurent coefficients in either order and using regularity of (15) at $`a=1`$.

**Slopes at $`u=2`$.** Put $`x=a-1,\ y=b-1,\ z=s-2`$, so $`u-2=x+y+z`$. In a full neighborhood of the origin only the three factors $`x,y,z`$ in (4) can vanish. Define the holomorphic finite parts
```math
\begin{aligned}
 A_f(b,s)&=e_S\mathcal A(s,b+s-1)\mathcal F_2[P_1 f](b,s)
                                         -T_f(s)/(b-1),\\
 B_f(a,s)&=e_S\mathcal A(s,a+s-1)\mathcal F_1[P_2 f](a,s)
                                         -T_f(s)/(a-1).
\end{aligned}
```
Then the local expansion is
```math
\mathcal H[f]=\frac{T_f(s)}{xy}
   +\frac{A_f(b,s)}x+\frac{B_f(a,s)}y+\frac{R_f(a,b)}z
   +\text{holomorphic}.                                            \tag{20}
```
Indeed subtract the four displayed polar terms. After multiplication by $`xyz`$ the remainder is holomorphic and vanishes on each coordinate plane, hence is divisible by $`xyz`$. On $`u=2`$ one has $`z=-x-y`$. Along $`x=ct,\ y=dt`$, with $`cd(c+d)\ne0`$,
```math
\begin{split}
 \mathcal H[f]\big|_{u=2}
   &=\frac{T_f(2)}{cd\,t^2}\\
   &\quad+\frac1t\left(
           \frac{A_f(1,2)}c+\frac{B_f(1,2)}d
           -\frac{(c+d)T_f'(2)}{cd}
           -\frac{R_f(1,1)}{c+d}\right)+O(1).
\end{split}                                                         \tag{21}
```
In particular the incidence residue has slope factor $`-1/2`$ on the equal-speed path $`c=d=1`$. At the double-height point its arithmetic coefficient is
```math
R_f(1,1)=\kappa_S\Theta_f(1,1)
    \prod_{n\ge1}\frac{Z(8n)Z(8n+2)}{Z(4n)Z(4n+1)}
    \prod_{n\ge0} Z(4n+2)^2 Z(4n+3)^2.
```
The double pole instead uses $`T_f(2)`$ from the angular mean. Formula (20) shows why equality of these constants does not follow from the intersections of the divisors.

## 7. All off-incidence tests

Give the off-incidence sum in §3 the extra angular factor $`\delta^z`$, writing $`\mathcal B_f(a,b,s,z)`$ for the result. In (6) this converges for $`\Re z>0`$. We claim that $`P\mathcal B_f`$ continues holomorphically to
```math
U>1,\quad |\alpha|,|\beta|<2U-1,\qquad
                   \Re z>M(a)+M(b).                               \tag{22}
```
Partition $`\delta^z`$ into smooth dyadic annuli at infinity and exact valuations at the exceptional places. Each term vanishes near incidence everywhere. Denote by $`R_v=2^l`$ or $`p^l`$ the reciprocal scale of the local absolute value in $`\delta`$. After factoring out $`\prod R_v^{-\Re z}`$, angular amplitudes are bounded on compact parameter sets, real angular derivatives of order $`j`$ cost $`O_j(R_\infty^j)`$, and exceptional levels are at most $`l+O_f(1)`$. Use the real radial bumps and primitive finite tests from §3.

In a signed box with $`\alpha<-1`$ take the first partial Fourier transform as in §4. Evaluating the radial Mellin weight at $`a'=1-a`$ costs at most $`\prod_v R_v^{-\alpha}`$ in addition to the factored power.

* The finite transform is supported at frequencies of norm $`p^j\ll R_p`$. For $`j\ge1`$ it is $`O_p(p^{-j})`$, since integration on the scalar unit vanishes unless the angular determinant vanishes modulo $`p^{j-1}`$, of probability $`O_p(p^{-j})`$. Lower frequencies are bounded. Sum with weight $`p^{2j\Re a'}`$ as in (1).
* At real frequency of length $`\rho`$ the transform is $`O_N((1+\rho)^{-1}(1+\rho/R_\infty)^{-N})`$. Indeed radial integration on the compact input annulus gives arbitrary decay in $`\rho`$ times the absolute angular determinant, hence $`O((1+\rho)^{-1})`$ after angular integration. For $`\rho>R_\infty`$ first integrate by parts $`N`$ times in the Cartesian direction of oscillation. The differentiated inputs are finite sums of smooth radial factors times angular factors bounded by $`O_N(R_\infty^N)`$, so the same radial argument applies. Integrating with $`\rho^{2\Re a'}\,d\rho/\rho`$ costs $`O(R_\infty^{2\Re a'-1})=O(R_\infty^{-\alpha})`$.

For both transforms the two scalar-unit and radial integrations are independent. Mixed real derivatives satisfy the product bounds. Thus on each signed box §3 gives normal convergence of the annular sum after clearing (4) for $`\Re z>\max(0,-\alpha)+\max(0,-\beta)`$.

Join these domains through a bounded open convex part of (8) meeting all four boxes, say $`5<U<6,\ |\alpha|,|\beta|<2`$, taking $`\Re z`$ sufficiently large there. Indeed (9) uses only finitely many real Schwartz seminorms on bounded real strips, giving a fixed polynomial loss in $`R_\infty`$. The transformed finite tests have uniformly bounded amplitudes and supports of norm $`O_p(R_p)`$, giving real lattices contained in $`d^{-1}\mathbb Z^2`$ with $`d\ll\prod R_p`$. Both small-scale lattice bounds and large-scale inverse powers of any fixed order cost only fixed powers of $`d`$. This proves normal summability on the connecting piece. Individual terms agree on overlaps by (5).

Bochner's theorem in four variables now gives (22). Indeed at fixed $`U>1`$ the limiting convex interpolation cost from the two signed first-coordinate intervals across $`[-1,1]`$ is $`(1-\alpha)/2`$, giving $`M(a)`$ overall. Taking the product of convex combinations gives the sum of the two costs. The strict inequality permits approximation of interval endpoints from within. Holomorphic test families may also be substituted locally on (22). On a fixed exceptional level the test space is a finite sum of Fréchet spaces of smooth functions on a compact manifold. The map $`f\mapsto P\mathcal B_f`$ into the Fréchet space of holomorphic functions on (22) has closed graph by continuity on the initial region and uniqueness. Hence it is continuous.

Consequently $`\mathcal B_f(D_0(a,b,s),1-s)`$ continues the unweighted off-incidence sum to
```math
U>\tfrac12\big(\max(1,|2U-\alpha|)
                       +\max(1,|2U-\beta|)\big).                 \tag{23}
```
This is exactly the condition on $`\Re z`$ and implies the signed box inequalities at the transformed arguments. Its intersection with (6) is the part with $`\sigma<0`$, where (12) applies. The multiplier is $`P\circ D_0`$.

## 8. A larger tube for the full series

The full series for arbitrary Schwartz tests, including all rational incidence points, continues to
```math
\boxed{U>1,\qquad |\alpha|,|\beta|<3U-1.}                \tag{24}
```
To prove the necessary extension of (11), first consider a rational incidence point where both fibers have distinct roots. Let $`h_v`$ be the valuation of the bracket of the two primitive roots of $`F(\cdot,w)`$, and $`h_w`$ the corresponding valuation in the second variable. These are finite and at most one is positive at a good prime. Write $`J_{ij}=[A^iB^j]J_p(P)`$. Then
```math
\deg_C J_{ij}\le
             \min(2i+2j,\ i+2j+h_v,\ 2i+j+h_w).                  \tag{25}
```
The first bound is (10). Fix $`j,w`$ and decompose in the first coordinate by (11) of the recurrence note using the seeds (7) and (9) there. For a primitive split quadratic of root separation $`h`$, at one root the seed satisfies
```math
(1-C)[A^l]G_Q=\lambda^l
               \sum_{m=0}^l p^{\min(m,h)} C^{m+\min(m,h)}.         \tag{26}
```
Indeed complete the primitive root $`v`$ to a basis $`v,e`$. After subtracting its first eigenvalue the endomorphism representing $`Q`$ has columns $`0,(c,d)`$, with $`v_p(d)=h`$ and $`c`$ a unit if $`h>0`$. A lattice containing $`p^l v`$ has basis $`p^m v,\ x v+p^n e`$ with $`m\le l`$, $`x\bmod p^m`$. Stability is $`p^n c\equiv dx\bmod p^m`$, giving $`p^{\min(m,h)}`$ solutions when $`n\ge\min(m,h)`$ and none otherwise. Summing proves (26).

For a seed starting at $`i_0,k_0=2i_0+R`$, put $`M_0=2i_0+2R-2j`$. The transformed form $`p^{-M_0}Q(g\cdot)`$ has content $`p^m`$, and after removing this its root separation is $`h'=h_v+R-M_0-m`$ by the discriminant. With displacement $`\delta`$ the prefactor is $`A^{i_0+\delta}C^{k_0}\lambda^\delta`$. The content factors $`(1+C)^m(1+AC)^m`$ and (26) give degree at most
```math
k_0+m+(i-i_0-\delta)+h'=i+2j+h_v-i_0-\delta
```
in the $`i`$-th coefficient after multiplying by $`1-C`$. Each coefficient involves finitely many seeds. This proves the second bound in (25), and the third follows by symmetry.

Write $`t=-\sigma>0`$ and assume
```math
\alpha-t>1,\qquad\beta-t>1,\qquad\alpha+\beta-3t>1.             \tag{27}
```
For $`i\ge j`$ put $`l=i-j`$. As $`h_v>0`$ forces $`h_w=0`$, (25) gives degree at most $`3j+l+\min(l,h_v)`$. By (B) the absolute contribution is bounded by a fixed polynomial in $`1+j+l`$ times
```math
D^j p^{-(\alpha+\beta-3t)j}
                  p^{-(\alpha-t)l+t\min(l,h_v)} .                 \tag{28}
```
Use the symmetric bound for the other order. On compact subsets of (27) the primes with $`h_v=h_w=0`$ therefore contribute $`1+O(p^{-1-\epsilon})`$ for some $`\epsilon>0`$. Otherwise split at $`l=h_v`$ and use a geometric tail, giving the total local bound
```math
O\!\left((1+h_v+h_w)^{M'}
          p^{h_v(2t-\alpha)_++h_w(2t-\beta)_+}\right).
```
The discriminant gives $`\prod p^{h_v}\le |F_2(w)|_\infty^{1/2}\ll\|w\|^2`$, and similarly for $`h_w`$ and $`v`$. The exceptional polynomials and constants cost at most $`(\|v\|\|w\|)^\epsilon`$ times a fixed constant. Thus this part of (11) converges normally after removing its zeta factor. Indeed $`\Re a,\Re b>1`$ and positivity of the total decay by the degree-two height estimate amounts to
```math
\alpha+\beta+2>
                 2(\beta-2U)_++2(\alpha-2U)_+ .
```
This follows from $`\alpha+\beta<6U-2`$ and $`|\alpha-\beta|<2U-2`$ in (27), considering whether zero, one or both positive parts are nonzero.

**The finitely many rational ramification points.** Suppose the second fiber $`F(v,\cdot)`$ has a repeated root. At every good prime the first fiber then has distinct reductions, so the first-coordinate argument of (25) still gives $`\deg_C J_{il}\le i+2l`$. Put
```math
K_p=(1-\lambda B)(1-BC^2)J_p(P).
```
The same degree bound holds for $`[A^i B^l]K_p`$, since the added factors respect it. By (9)–(10) of [`incidence-double.md`](incidence-double.md) the coefficient of $`A^i`$ in $`K_p`$ is a finite sum of scalar multiples of
```math
B^{j+\delta} C^{R+2j}
                     \sum_{d=0}^{2i-2j-2\delta}(BC)^d ,
```
where $`\delta=R-h`$ in that note and $`j+\delta\le i`$. At fixed difference of $`C`$-degree and $`B`$-degree this polynomial is reciprocal in $`B`$-degree about $`i`$. Thus a nonzero monomial at $`l,k`$ also occurs at $`2i-l,k+2i-2l`$, with the same coefficient. Applying the first degree bound to this partner gives $`k\le3i`$. In particular
```math
0\le l\le2i,\qquad k\le\min(i+2l,3i).
```
For $`l\le i`$ use (28) with $`h_v=0`$ and $`j=l`$ as the smaller index. For $`l>i`$ the bound is a polynomial in $`1+i`$ times $`D^i p^{-(\alpha+\beta-3t)i-\beta(l-i)}`$ by (B). The constant at $`i=0`$ is one. The product of $`K_p`$ thus converges normally on (27). Restoring the denominators yields $`Z(2b)Z(2b+2s-3)`$ by continuation from (6), and the only additional pole in this region is $`b+s=2`$. This factor is present in $`P\circ D_0`$. A repeated first fiber is handled by interchanging the variables. Smoothness rules out both repetitions at one point.

Add (11) to (23) on its intersection with (27) and $`t>0`$. This convex intersection agrees with the previous answer on the overlap with (6), and contains all $`\alpha=\beta=c`$ with $`U<c<3U-1`$. Arbitrary Schwartz tests are allowed by taking the homogeneous angular weights (1), since both real height exponents exceed one. The intersection with (3) is contained in (6). Reflect the new region by all four sign changes as in §4. The signed regions are disjoint from each other, each meeting (3). A common multiplier is $`P\prod_{I\subset\{1,2\}} (P\circ D_0\circ X_I)`$, accounting for (23) and the zeta pole of (11). Bochner's theorem gives (24) since the four points $`(\pm c,\pm c)`$ span every smaller square as $`c`$ increases to $`3U-1`$. The two Fourier equations continue by uniqueness. The invariant $`U`$ still exceeds one.
