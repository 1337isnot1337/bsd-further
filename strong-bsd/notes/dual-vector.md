# Torsor characters at the pole and in the regular part

Working note. The geometric series and analytic hypotheses are those of [`dual-series.md`](dual-series.md). The finite group used here is the group of locally marked torsors in [`lattice-dual.md`](lattice-dual.md). The group law keeps track of the actual extension, including a possible failure to split. We prove a bound for the whole vector of series in §3. For every fixed degree $`m\ge5`$ the error is smaller by a power of the modulus than the square root of the scalar residue. Section 5 gives a comparison of two vectors on the same finite group. Their normalized directions converge to one another. Their lengths still require an independent comparison.

## 1. The finite group and the vectors

Fix $`m\ge3`$ and use the curves $`X_a`$, line bundles $`L_a`$, coordinates and embeddings $`Y_a`$ of §1 of the scalar series note for $`a\in A_m=\mathrm{Ш}(E)[m]`$. Let $`h_m=|A_m|`$. Write
```math
\mathcal P=\{p\le e^t:p\ \text{good}\},\qquad M=\prod_{p\in\mathcal P}p,
 \qquad B=\prod_{p\in\mathcal P} E(\mathbb F_p),\qquad
 I=|\operatorname{im}(E(\mathbb Q)\to B)|.
```
Here $`I`$ is a cardinality. For each $`a`$ take tuples of points in $`\prod_{p\in\mathcal P}X_a(\mathbb F_p)`$ modulo simultaneous translation by $`E(\mathbb Q)`$. The disjoint union of these sets is a finite abelian group $`\mathcal Y`$, with
```math
0\to B/\operatorname{im} E(\mathbb Q)\longrightarrow\mathcal Y
      \longrightarrow A_m\to0,\qquad N=|\mathcal Y|=h_m |B|/I .
```
Indeed add the torsors by contracted sum, adding the tuples of points at the same time. Two rational equivariant identifications of the sum with the chosen representative differ by a rational translation. Locally the maps extend to good models by choosing local origins, after which they are addition and translation by an integral local point. Equivalently the definition uses local points modulo the reduction kernels by smoothness. This realizes $`\mathcal Y`$ as the inverse image of $`A_m`$ in $`\mathcal T_B`$ of the marked-torsor duality note. All these constructions use only the finite group $`A_m`$.

Write $`\delta_c`$ for a point mass on $`\mathcal Y`$. For a permitted primitive vector $`y`$ in (2) of the scalar series note, let $`c(a,y)`$ be the class of its projective reductions on the curve $`X_a`$. This is well-defined since the reductions are embeddings. Let
```math
\mathbf D_t(z)=\frac12\sum_{a\in A_m}
     \sum_{\substack{y\in\mathbb Z^m\ {\rm primitive}\\
                  [y\bmod p]\in Y_a(\mathbb F_p),\ p\mid M}}
               \|y\|^{-z}\delta_{c(a,y)}
                    \qquad(\Re z>m).
```
Use counting measure in every $`\ell^p`$ norm. Summation over $`\mathcal Y`$ gives $`D_t(z)`$. If the projective point itself is rational on one of the curves then $`a=0`$ and the simultaneous tuple has class zero. The contribution of these vectors is exactly $`D_{\rm rat}(z)\delta_0`$ with the notation of the scalar series note.

The residue vector is uniform. Each element of $`\mathcal Y`$ belongs to exactly one fiber over $`A_m`$, and represents $`I`$ tuples of projective points. Each tuple gives $`\prod_{p\mid M}(p-1)`$ residue vectors. Thus, with $`v_m`$ the unit ball volume,
```math
\boldsymbol\rho_t=\frac{\rho_t}{N}{\bf1},\qquad
 \rho_t=\frac{m v_m h_m}{2\zeta(m)}
                  \prod_{p\mid M}\frac{(p-1)n_p}{p^m-1}
             =M^{2-m+o(1)},\qquad n_p=|E(\mathbb F_p)|.           \tag{1}
```
The continuation and errors for these residues are justified below.

**Characters.** Assuming finite Sha, let $`J_B`$ be the global torsor classes whose local Tate characters factor through $`B`$, trivial off the given primes. The perfect pairing (4) of [`lattice-dual.md`](lattice-dual.md) restricts to
```math
\mathcal Y^\vee
       =J_B/\{\eta\in\mathrm{Ш}(E):
                 \operatorname{CT}(a,\eta)=0\text{ for every }a\in A_m\}.
                                                                    \tag{2}
```
Indeed an element annihilating the kernel over $`A_m`$ has trivial local characters, by local duality, hence lies in Sha. On Sha the restriction is the Cassels–Tate pairing with $`A_m`$. Every character of the subgroup extends because $`\mathbb Q/\mathbb Z`$ is divisible. In particular if $`m`$ kills Sha the dual is the whole $`J_B`$. Using this pairing requires no splitting of either extension. The estimates on vectors and their abstract finite Fourier transforms hold without finiteness of the full Sha.

## 2. Integer points in a fiber of the quadrics

Suppose $`m\ge5`$. On one curve $`X=X_a`$ write $`L=L_a`$, $`V=H^0(X,L)`$. The following geometric arguments can be made over an algebraic closure of $`\mathbb Q`$. Choose a basis $`Q_1,\ldots,Q_k`$ over $`\mathbb Q`$ of the quadrics containing the embedded curve, clearing denominators to obtain integer coefficients. Here $`k=m(m-3)/2`$. Write $`Q(y)=(Q_1(y),\ldots,Q_k(y))`$.

**A multiplication argument.** For any basepoint-free subspace $`W\subset V`$ of dimension at least three, the multiplication map $`W\otimes V\to H^0(L^2)`$ is surjective. Indeed choose a basepoint-free pencil $`U\subset W`$, by avoiding the finitely many zeros of a first nonzero section when choosing the second. After fixing a basis of the pencil we have
```math
0\to L^{-1}\to U\otimes\mathcal O_X\to L\to0.
```
After tensoring with $`L`$ the cokernel on sections is $`H^1(\mathcal O_X)`$, of dimension one. For $`w\in W\setminus U`$ the boundary of $`wv`$, $`v\in V`$, is the product of $`v`$ with the nonzero boundary class of $`w`$ in $`H^1(L^{-1})`$. Some $`v`$ gives a nonzero product by Serre duality, proving the assertion.

Taking $`W=V`$ gives the dimension $`k`$ by Riemann–Roch. For a projective point $`[y]`$ outside the curve, $`\ker y\subset V`$ is basepoint free. Applying the same assertion to $`\ker y`$, one can express the section $`v^2`$, $`y(v)=1`$, as a sum of products from $`(\ker y)\otimes V`$. Subtracting in the symmetric square gives a quadric nonzero at $`y`$. Thus these quadrics cut out the curve set-theoretically.

**Common secant.** If $`Q(y)=Q(y')\ne0`$ for two independent vectors, the symmetric form $`y\otimes y-y'\otimes y'`$ annihilates all the quadrics. It is therefore of the form $`(u,v)\mapsto\ell(uv)`$ for some linear functional on $`H^0(L^2)`$. Its radical $`W=\ker y\cap\ker y'`$ has dimension $`m-2`$. By the preceding argument $`W`$ has a nonempty fixed divisor $`D`$, since otherwise $`\ell=0`$. Its degree $`d`$ is at most two by Riemann–Roch applied to $`L(-D)`$, whose section dimension is at least $`m-2\ge3`$.

In $`H^0(L(-D))`$ the subspace $`W`$ has no basepoints. Choose a pencil there and tensor the pencil sequence by $`L`$. Now $`H^1(\mathcal O_X(D))=0`$, so the products $`W\cdot V`$ span $`H^0(L^2(-D))`$. It follows that $`\ell`$ factors through restriction to $`D`$, so the original form has rank at most $`d`$. Thus $`d=2`$, and $`y,y'`$ lie on the vector plane spanning that length-two divisor. This includes the tangent case.

There is at most one such projective secant through a given point off the curve. Two distinct length-two divisors have union of length at most four. Restriction to that union is surjective since $`m\ge5`$, so their spans can intersect only in the span of their common subscheme, either empty or a point on the curve. Consequently all primitive integral solutions in any **one nonzero fiber** of $`Q`$ lie on one rational projective line if there are at least two different directions. Rationality of the line follows by spanning it with the two integral vectors.

**Reduction on the line.** For a fixed rational projective line take the saturated rank-two lattice of its vector plane. Its reduction is a vector plane at every prime, since it is a direct summand of $`\mathbb Z^m`$. The projective line meets each good embedded curve in at most two distinct rational points. Indeed any three distinct points impose independent conditions on $`L`$ in the special fiber, by the degree and Riemann–Roch. Thus the admissible primitive vectors on this line separate into at most $`2^{\omega(M)}=M^{o(1)}`$ groups according to their projective reductions, where $`\omega(M)`$ is the number of prime divisors. In one group all coordinates of the wedge of two vectors are divisible by $`M`$. For two distinct directions of norm at most $`R`$ the sine of their separation angle is at least $`M/R^2`$. Packing on the real projective line of length $`\pi`$ bounds the number of directions per group by $`O(1+R^2/M)`$. This bound includes the case of a single direction. Uniformly in the nonzero fiber, its contribution is therefore at most
```math
M^{o(1)}(1+R^2/M).                     \tag{3}
```

For every admissible vector the entries of $`Q(y)`$ are divisible by $`M`$ away from a fixed finite list of primes where the chosen equations may need denominators. Put $`M'=M/\gcd(M,M_0)`$ with $`M_0`$ the product of those fixed primes. The number of possible tuples $`Q(y)`$ is $`O((1+R^2/M')^k)`$. All nonrational terms have $`Q(y)\ne0`$, hence $`R\gg\sqrt M`$. Here and below “nonrational” in this counting argument means the projective point is not on the curve over $`\mathbb Q`$, even though it is in the ambient rational projective space. Writing $`N_t(R)`$ and $`N_{\rm rat}(R)`$ for the scalar counting functions of the series note, (3) yields
```math
0\le N_t(R)-N_{\rm rat}(R)
                  \ll M^{o(1)}(1+R^2/M)^{k+1}.                  \tag{4}
```
The constants throughout may depend on the fixed curves and bases.

## 3. Uniform estimates in the whole group algebra

For each fixed $`m\ge5`$ set
```math
\eta=\frac1{8(k+1)},\qquad k=m(m-3)/2 .
```
We have
```math
\boxed{\displaystyle
 \sup_{|z-m|\le\eta}
 \left\|\mathbf D_t(z)-\frac{\boldsymbol\rho_t}{z-m}
                        -D_{\rm rat}(z)\delta_0\right\|_1
             \ll M^{-(m-2)/2-2\eta}.}                            \tag{5}
```
For $`m=3,4`$ the analogous estimate with a small disk and $`O(M^{-c_m})`$ instead follows from the scalar proof.

Write $`\mathbf N_t(R)`$ for the count up to radius $`R`$ with its group labels. For $`R\ge M`$ the cube and Möbius argument of (5) of the scalar note gives
```math
\left\|\mathbf N_t(R)-\frac{\boldsymbol\rho_t}m R^m\right\|_1
         \ll M^{2+o(1)}\big((R/M)^{m-1}+R\big).                  \tag{6}
```
Indeed the errors there are already summed over all admissible residue vectors, of which there are $`h_m\prod_{p\mid M}(p-1)n_p`$. Division by a common divisor coprime to $`M`$ permutes the vectors without changing their labels. This proves (1), and continuation to $`\Re z>m-1`$ with these residues. We have the identity
```math
\begin{split}
 \mathbf D_t(z)-\frac{\boldsymbol\rho_t}{z-m}
                           -D_{\rm rat}(z)\delta_0
   =\frac{\boldsymbol\rho_t}m+
     z\int_1^\infty\left(\mathbf N_t(R)-N_{\rm rat}(R)\delta_0
                -\frac{\boldsymbol\rho_t}mR^m\right)
                          R^{-z}\frac{dR}{R}.
 \end{split}
```
Here the Laurent singularity is removed by continuity.

Up to $`M^2`$, the residue term in the integral costs $`M^{2-m+2\eta+o(1)}`$. The remaining counting vector is nonnegative, so its norm is exactly $`N_t(R)-N_{\rm rat}(R)`$.

* Below $`c\sqrt M`$ for sufficiently small fixed $`c`$ the difference is zero. Up to $`M^{1/2+\eta}`$ its bound from (4) is $`M^{1/4+o(1)}`$. The integral over this range costs $`M^{-m/2+\eta/2+1/4+o(1)}`$.
* For $`M^{1/2+\eta}\le R\le M`$, choose a maximal initial prime subproduct $`L\mid M`$ with $`L\le R`$. Then $`L\ge R e^{-t}=R^{1-o(1)}`$ since $`\log M\sim e^t`$. Using the $`L^{2+o(1)}`$ permitted residue vectors and the box bound $`O((R/L)^m)`$ per vector gives $`N_t(R)\ll R^{2+o(1)}`$. This part costs $`M^{-(m-2-\eta)(1/2+\eta)+o(1)}`$.
* For $`M\le R\le M^2`$, all the residue vectors give $`N_t(R)\ll M^{2-m+o(1)}R^m`$, costing $`M^{2-m+2\eta+o(1)}`$.

Above $`M^2`$ use (6), whose bound there is $`O(M^{3-m+o(1)}R^{m-1})`$, and $`N_{\rm rat}(R)\ll (1+\log R)^{r/2}`$ for $`r=\operatorname{rank}E(\mathbb Q)`$. This costs $`M^{1-m+2\eta+o(1)}`$ plus a smaller term. All the displayed bounds give (5). For the smaller degrees the argument from (6)–(8) of the scalar note passes to the $`\ell^1`$ norm by the same positivity and the summed error (6).

For $`u_t=2\pi/(m e^\gamma t)`$ and $`J_t=\lfloor t^2\rfloor`$, let $`\mathbf w_t`$ be the vector given by the Taylor prescription of §3 of the scalar note, applied to $`\mathbf D_t-\boldsymbol\rho_t/(z-m)`$. Its sum is $`W_t`$. Cauchy's formula applied to (5) in the vector norm gives
```math
\|\mathbf w_t-W_t\delta_0\|_1\ll M^{-\beta_m},
   \qquad \beta_m=(m-2)/2+\eta\quad (m\ge5).                       \tag{7}
```
Indeed the total Taylor cost is $`O((J_t+1)(m/\eta)^{J_t})=M^{o(1)}`$. First subtract the same **truncated** Taylor expression for $`D_{\rm rat}`$ in the zero coordinate. Substituting $`W_t`$ for that expression at most doubles the error. Replacing the truncation by the complete small-argument value at this precision would need a separate bound. For $`m=3,4`$ use a positive $`\beta_m`$ from the weaker disk estimates.

## 4. Poisson summation with the torsor characters

For $`\chi\in\mathcal Y^\vee`$ write $`\chi(c)`$ for the corresponding complex unit, using $`x\mapsto e^{2\pi i x}`$ on $`\mathbb Q/\mathbb Z`$. The unnormalized transform of the vector series is $`\sum_c\chi(c)\mathbf D_t(z)_c`$. By (7) the transformed regular Taylor expressions all equal $`W_t+O(M^{-\beta_m})`$, uniformly in the character. The only pole occurs at the trivial character.

There is a local formula for the transformed functional equation. At each $`a`$ choose residual origins $`O_{a,p}\in X_a(\mathbb F_p)`$. Let $`c_a`$ be their marked class, and let $`\chi_p`$ be the restriction of $`\chi`$ to $`E(\mathbb F_p)`$ through the kernel in §1. Under (2) these restrictions are the local Tate characters. The phase on a tuple of points is
```math
\chi(c_a)\prod_{p\mid M}\chi_p(P_p-O_{a,p}).
```
For each $`p\mid M`$ replace the scalar local functions by
```math
\begin{split}
 g^\chi_{a,p}(y)&=\sum_{P\in X_a(\mathbb F_p)}
     \chi_p(P-O_{a,p})({\bf1}_{\ell_P}(y)-{\bf1}_{\{0\}}(y)),\\
 f^\chi_{a,p}(s)&=\sum_{P\in X_a(\mathbb F_p)}
     \chi_p(P-O_{a,p})({\bf1}_{\ell_P^\perp}(s)-1/p).
 \end{split}
```
Here $`\ell_P`$ is the coordinate line of the embedded point. The unitary additive Fourier transform of $`g^\chi_{a,p}`$ is $`p^{1-m/2}f^\chi_{a,p}`$. Both local functions are invariant under scalar units. Changing origins cancels exactly against the global phase. Let $`G^\chi_t,F^\chi_t`$ be the all-vector series of §4 of the scalar note using these products with outer factors $`\chi(c_a)`$. Finite Fourier orthogonality, the Chinese remainder theorem and real Poisson summation give
```math
\begin{split}
 G^\chi_t(z)&=\zeta(z)\prod_{p\mid M}(1-p^{-z})
                     \sum_{c\in\mathcal Y}\chi(c)\mathbf D_t(z)_c,\\
 (G^\chi_t)^*(z)&=M^{1-m/2}(F^\chi_t)^*(m-z),\\
 F^\chi_t(0)&=-\tfrac12{\bf1}_{\chi=1}\,h_m
                                  \prod_{p\mid M} n_p(1-p^{-1}),
 \qquad H^*(z)=(M/\pi)^{z/2}\Gamma(z/2)H(z).
 \end{split}                                                       \tag{8}
```
Indeed the first identity just separates the content, which must be prime to $`M`$. For the second, the product Fourier transform applied to the Gaussian gives the same factor $`M^{1-m/2}x^{-m/2}`$ at the reciprocal scale as in the scalar note. Mellin integration retains the zero terms, giving the last identity. A nontrivial $`\chi_p`$ annihilates the zero coefficient on the $`f`$ side. When every local character is trivial, $`\chi`$ factors through $`A_m`$, so the sum of the phases over $`a`$ vanishes unless $`\chi=1`$. This computation uses one copy of every torsor in $`A_m`$.

## 5. The two normalized vectors

Set $`b_0=\Omega_E\prod_{p\mid N_E}c_p(E)(1-a_p/p)`$, using the full real period and conductor $`N_E`$. Normalize $`\boldsymbol\rho_t`$ by the scalar factor in (11) of the scalar series note, obtaining
```math
\mathbf r_t=\frac{2\zeta(m)b_0}{m v_m}
               \left(\prod_{p\mid M}\frac{p^m-1}{p(p-1)}\right)
                                \boldsymbol\rho_t .
```
Its sum is $`U_t=h_m b_0 |B|/M`$. The exact identities are
```math
\mathbf r_t=\frac{b_0 I}{M}{\bf1},\qquad
   \|\mathbf r_t\|_2^2=\frac{h_m b_0^2|B|I}{M^2},\qquad
   U_t=\frac{M}{b_0 I}\|\mathbf r_t\|_2^2 .                        \tag{9}
```
Use the unitary Fourier transform
$`\mathcal F f(\chi)=N^{-1/2}\sum_c \chi(c)f(c)`$.
The transform of $`\mathbf r_t`$ is supported at the trivial character alone. Identify that single coordinate line isometrically with the line of $`\delta_0`$ in $`\ell^2(\mathcal Y)`$, sending the unit point mass to the unit point mass. This uses no choice of an identification of the whole group with its dual. Put
```math
\mathbf u_t=
     \sqrt{\frac{M}{\sqrt2\, b_0 I}}\,
         (\mathcal F\mathbf r_t)(1)\delta_0
     =\sqrt{U_t/\sqrt2}\ \delta_0 .
```
Thus $`\|\mathbf u_t\|_2^2=U_t/\sqrt2`$. By (7) and the scalar estimate
$`W_t=d(e^\gamma t)^{r/2}R_E^{-1/2}(1+O(t^{-1}))`$,
```math
\left\|\frac{\mathbf w_t}{\|\mathbf w_t\|_2}
             -\frac{\mathbf u_t}{\|\mathbf u_t\|_2}\right\|_2
      \ll M^{-\beta_m}/W_t,\qquad
 \frac{\|\mathbf u_t\|_2^2}{\|\mathbf w_t\|_2^2}
      =\frac{U_t}{\sqrt2\,W_t^2}
                        \big(1+O(M^{-\beta_m}/W_t)\big).           \tag{10}
```
Here $`d=|E(\mathbb Q)_{\rm tors}|`$ and $`R_E`$ uses the canonical logarithmic $`x`$-height. In particular even a sharp Cauchy–Schwarz estimate on the two vectors, after the specified transformation, controls no missing normalization. Their angle is already small without a leading coefficient formula.

## 6. A mean-square criterion on short intervals

Assume the elliptic RH and rank-equality hypotheses in §5 of [`torsor-duality.md`](torsor-duality.md). Define
```math
D_m=\frac{h_m\Omega_E R_E\prod_{p\mid N_E}c_p(E)}
                               {d^2 C_E},\qquad
              C_E=L^{(r)}(E,1)/r!.
```
Write $`J=[T,T+\ell_T]`$ with $`0<\ell_T\le1`$ and $`\log(1/\ell_T)=o(\sqrt T)`$. Use normalized Lebesgue measure on $`J`$, denoting the average by $`\mathbb E_J`$. The group may vary with $`t`$ in all norms below. For each fixed $`m\ge3`$ we have
```math
\boxed{\displaystyle
     \lim_{T\to\infty}\mathbb E_J
         \frac{\|\mathbf u_t-\mathbf w_t\|_2^2}{\|\mathbf w_t\|_2^2}
                    =(\sqrt{D_m}-1)^2 .}                        \tag{11}
```
The following stronger approximation also holds:
```math
\left\|\left(
       \frac{\|\mathbf u_t\|_2^2}{D_m\|\mathbf w_t\|_2^2}
                   \right)^{\pm1}-1\right\|_{L^q(J,dt/\ell_T)}
             =o(1)\qquad(1\le q<2\pi).                         \tag{12}
```

**Proof of the short-interval bound.** Use the notation in §5 of the torsor duality note,
```math
Y(t)=\frac{\sqrt2(e^\gamma t)^r}{C_E}
              \prod_{p\le e^t} L_p(E,1),\quad
  G(t)=2\sum_{\nu>0}(1-\cos(\nu t))/\nu^2,\quad g(t)=G'(t).
```
Use the distributional derivative, represented by a locally square-integrable function. That note proves
```math
\log Y(t)=-g(t)/t+o_E(1),\qquad
  |g(t)|\le (1/(4\pi)+o_E(1))t^2.
```
The deterministic error tends to zero uniformly on the tail. For the first formula the extra prime squares give the factor $`\sqrt2`$. The pointwise bound comes from taking a forward difference of length $`e^{-t/2}`$ in the explicit formula. We also use the two estimates there
```math
2\sum_{0<\nu\le Z}\nu^{-1}\le(1/\pi+o_E(1))\log^2 Z,\qquad
 \int_T^{T+1}|g_{>Z}(t)|^2dt\ll_E \log^2(2Z)/Z
```
for the tail of $`2\sum_{\nu>0}\sin(\nu t)/\nu`$, counting multiplicities. The second estimate uses unit bins of frequencies and a smooth majorant on the full unit interval. It requires no spacing assumption.

For fixed $`q<2\pi`$ as in (12) choose $`\kappa<\sqrt\pi`$ and $`b>1/(4\pi)`$ so that $`q\sqrt b<\kappa`$. Put $`z(t)=|g(t)|/t`$. On $`[T,T+1]`$, $`z(t)\le b T`$ for large $`T`$. For any fixed $`\epsilon>0`$ and $`\epsilon\le u\le bT`$, take $`Z=\exp(\kappa\sqrt{uT})`$. The low frequencies are bounded by $`(\kappa^2/\pi+o(1))uT`$, a fixed fraction below $`uT`$. It follows from the tail estimate that
```math
|\{t\in[T,T+1]:z(t)\ge u\}|
        \ll_{E,\kappa} (uT)^{-1}\exp(-\kappa\sqrt{uT}).
```
The error bounds are uniform in this range for large $`T`$ depending on $`\epsilon`$. By integrating the tail with weight $`q e^{qu}`$, and including the lower boundary term, we get
```math
\mathbb E_J\left[e^{qz(t)}{\bf1}_{z(t)\ge\epsilon}\right]
         \ll_{E,\kappa,q,\epsilon}
                \ell_T^{-1}(1+T)
                       e^{-(\kappa-q\sqrt b)\sqrt{\epsilon T}}
          =o(1).
```
Here $`qu\le q\sqrt b\,\sqrt{uT}`$ on the full range. On the complementary event the exponential difference from one is bounded by $`e^\epsilon-1`$. Taking $`\epsilon\downarrow0`$ and using the deterministic error proves
$`\|Y^{\pm1}-1\|_{L^q(J,dt/\ell_T)}=o(1)`$.

Including all bad primes for large $`T`$, the second identity in (10) gives
```math
\frac{\|\mathbf u_t\|_2^2}{D_m\|\mathbf w_t\|_2^2}
                    =Y(t)^{-1}(1+O(t^{-1})).
```
This proves (12). It implies that $`\|\mathbf u_t\|_2/\|\mathbf w_t\|_2`$ tends to $`\sqrt{D_m}`$ in normalized $`L^2`$, by $`|\sqrt{x}-1|^2\le |x-1|`$ for $`x\ge0`$. The direction estimate of (10) then proves (11) by the triangle inequality in the mean-square norm.

Assuming finite Sha and taking $`m`$ through factorials after the limit in (11), the strong BSD comparison is equivalent to the vanishing of this mean-square discrepancy. The two character transformations use the actual group law, and (7) bounds all nonidentity regular coordinates in aggregate. However the torsor character identities give the same regular leading term in every transformed coordinate while the transformed pole has just the one nonzero coordinate. Establishing equality of the two **lengths** by arithmetic means remains open.

**Checks.** As a test of §2 I computed the quadrics by taking the kernel of multiplication on the basis of functions of pole orders $`0,2,\ldots,m`$ for $`y^2=x^3-x`$ and enumerated all vectors over the indicated finite fields. For $`(m,p)=(5,5),(5,7),(6,5)`$ the nonzero fibers numbered $`1274,7395,7524`$ respectively. Every such fiber spanned a vector space of dimension at most two. This finite calculation checks the fiber argument on examples. It does not verify the analytic inputs. The deductions here are self-checked and have no independent or formal verification.
