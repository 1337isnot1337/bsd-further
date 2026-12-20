# Split quadratic fibers, the two rational roots and their contour

Supplement to [`incidence-fibers.md`](incidence-fibers.md) and [`incidence-tube.md`](incidence-tube.md). Put $`c=b+s-1`$, so $`c`$ is $`b'`$ of the fibers note. We work with a fixed first rational direction and a split quadratic in the other direction with **two distinct** roots. The open orbit and the full projective line have different polar hyperplanes. Their difference determines the sign and the multiplicity at $`s=2`$.

## 1. The sum

Choose primitive integral representatives $`P,P'`$ of the two root directions of $`Q`$, and put
```math
w(t)=tP+P',\qquad Q(w(t))=\kappa t,\qquad
                 t\in\mathbb Q^\times,\quad\kappa\in\mathbb Q^\times.
```
In a local expression write $`\widehat w`$ for a unit representative, using the Euclidean norm at infinity and the maximum norm at a finite place. All functions of this representative are unchanged by scalar units. Take a smooth real angular test $`f_\infty`$ and locally constant angular tests $`f_p`$ at $`p\in S`$. Dependence on the fixed first direction is allowed. A joint test is a finite sum of such products because the exceptional levels are fixed. Write $`f=\prod_{v\in S\cup\{\infty\}}f_v`$.

At the other primes take $`H_p`$ equal to the split quadratic seed (9) of [`incidence-symmetrizer.md`](incidence-symmetrizer.md) with argument $`B=p^{1-2b}, C=p^{b-c}`$. At finitely many good primes allow a lifted seed
```math
H_p(w)=d_p B^j C^k\,\|g^{-1}\widehat w\|_p^{-2b}
              H_{Q'}(B,C;[g^{-1}w]),\qquad Q'=p^{-M}Q(g\cdot),      \tag{1}
```
with the data of (14) of the symmetrizer note. Linear combinations are understood by linearity. One can include the scalar monomials in $`q`$ of the changed normalization this way. We assume that $`Q`$ is integral and primitive outside $`S`$, as holds for the good fibers of the incidence curve.

For primitive integral $`w`$ modulo sign set
```math
F(w)=\|w\|_\infty^{-2b} f(w)\prod_{p\notin S}H_p(w),\qquad
  I^\circ=\sum_{[w]\ne[P],[P']}F(w),\qquad
  I=I^\circ+F(P)+F(P').
```
Begin with $`\Re b,\Re(c-b)`$ sufficiently large, where the Taylor series and the sums converge absolutely. This follows from the polynomial seed bounds of §7 of the symmetrizer note, its constant term one, and the finite number of lifts. Alternatively use the local transforms in §2 below.

**Result.** The sums continue meromorphically to all $`(b,c)\in\mathbb C^2`$. The following polynomials clear their poles,
```math
\boxed{\begin{aligned}
  \Pi^\circ(b,c)&=b(b-1)(2b-1)(c-1)(b+c-2)(b+c-1),\\
  \Pi(b,c)&=b(b-1)(c-1)(b+c-2)(c-b-1).
 \end{aligned}}                                                    \tag{2}
```
These are upper bounds on the polar divisors. In particular for the full fiber the extra factor $`c-b-1=s-2`$ replaces the two apparent factors $`2b-1,b+c-1`$. The possible poles in a sum of lifted seeds are controlled by the same polynomial.

## 2. Multiplicative Fourier expansion on the open orbit

Let
```math
\phi_v(t)=|Q(\widehat w(t))|_v^b
     \begin{cases}
       f_v([w(t)]),&v=\infty\text{ or }v\in S,\\
       H_v([w(t)]),&v\notin S,\ v<\infty .
     \end{cases}
```
Then $`I^\circ=\sum_{t\in\mathbb Q^\times}\prod_v\phi_v(t)`$ by the product formula on the nonzero value of $`Q`$ at a primitive rational representative. Use $`d^\times t=dt/|t|`$ over the reals and give the units at each prime mass one. For a finite-order idele class character $`\chi`$, write $`\chi_\infty(t)=\operatorname{sgn}(t)^\epsilon`$, with $`\epsilon\in\{0,1\}`$. For the split ratio coordinate define
```math
M_{v,\chi}(z)=\int_{\mathbb Q_v^\times}\phi_v(t)
                       \chi_v(t)|t|_v^z\,d^\times t .
```
The expansion is
```math
I^\circ=\sum_\chi\frac{1}{2\pi i}
                     \int_{(0)} \mathcal M_\chi(z)\,dz,\qquad
                     \mathcal M_\chi(z)=\prod_v M_{v,\chi}(z).      \tag{3}
```
The line runs upwards. One direct derivation uses the quotient of the ideles by $`\mathbb Q^\times`$, with representatives $`(r,(u_p))`$ where $`r>0`$ and all $`u_p`$ are units. Every idele has exactly one such representative by removing its finite valuations and the sign. The measure on this quotient is $`dr/r`$ times compact probability, by decomposing the original product measure over the translates. Periodize $`\prod\phi_v`$, expand in the finite unit characters and use Mellin inversion on $`r`$. One obtains (3) at the identity. This also explains why the real transform uses both signs without a factor $`1/2`$. The character expansion is finite by the unit invariances described below. Periodization and integration are absolutely convergent in the starting region. For example on a compact interval of $`r`$, changing $`t`$ to $`rt`$ at the real place preserves a uniform bound by a constant times the height weight for primitive representatives, since the coordinate change is an invertible real linear map with uniformly bounded inverse. The same holds for radial derivatives. Absolute integrability over the whole quotient follows by unfolding the absolute values and summing the finite geometric tails at all large primes.

Write $`L_p(d,\chi)=(1-\chi_p(p)p^{-d})^{-1}`$ for an unramified character, and one otherwise. Use the associated primitive Dirichlet function $`L(d,\chi)`$ with this Euler convention. For each finite place remove
```math
L_p(b+z,\chi)L_p(b-z,\chi^{-1})
       L_p(c+z,\chi)L_p(c-z,\chi^{-1})                             \tag{4}
```
from the transform by division. The remainder is an entire finite Laurent polynomial in the exponential variables, identically one at almost all primes for a contributing character.

Here are details allowing nonmaximal split fibers and lifts. For the ordinary seed identify the split torus with the ratio of the two algebra coordinates, ordered so that the ratio is a constant multiple of $`t`$. In the order $`\mathcal R_h`$ of §1 of the fibers note the two primitive root vectors are unit multiples of $`(p^h,0),(0,p^h)`$. This follows immediately from the congruence of the two components modulo $`p^h`$. Thus this change of parameter is a unit multiple. The order exponent $`h=v_p([P,P'])`$ may be positive. Formula (2) of the fibers note with the character twisted by $`|t|^z`$ gives (4) times its polynomial and the character of a unit. First take purely imaginary $`z`$, then continue meromorphically. The character conductor must be at most $`h`$. At $`h=0`$ with primitive form the remaining factor is one.

For (1) one has exactly
```math
|Q(\widehat w)|_p^b\,\|g^{-1}\widehat w\|_p^{-2b}
             =p^{-Mb}|Q'(\widehat{g^{-1}w})|_p^b .
```
In the root chart of $`Q'`$ the ratio coordinate is $`\eta t`$ for some $`\eta\in\mathbb Q_p^\times`$, since both ordered roots are transported. The scalar in front of its Mellin transform is
```math
d_p B^j C^k p^{-Mb}\chi_p(\eta)^{-1}|\eta|_p^{-z}.
```
The new conductor bound is the order exponent $`h'`$ of $`Q'`$ after removing the content $`p^{m'}`$, with $`m'+h'=h+v_p(\det g)-M`$ by the discriminant. This proves the claim at all lifted places, including $`m'>0`$. At $`S`$ use the two tails $`t\to0,\infty`$. For $`v_p(t)=n>0`$ the vector $`w(t)`$ is primitive, and on sufficiently deep shells the test is $`f_p(P')`$. Thus the corresponding integrand before character and measure is exactly $`|\kappa|_p^b p^{-bn} f_p(P')`$. At $`n<0`$ deep enough use $`f_p(P)`$ and $`p^{bn}`$. These two geometric tails have only the first two denominators of (4), and only for characters trivial on units. The remaining finitely many shells have a common finite unit level. In fact on the shell of valuation zero $`\|tP+P'\|_p\ge p^{-h}`$ by the bracket, so angular level $`l`$ can cost at most $`h+l+1`$ in the ratio coordinate. This proves finiteness of the set of characters in (3).

## 3. Poles before moving the contour

Over the reals
```math
M_{\infty,\chi}(z)=|\kappa|_\infty^b
    \int_{\mathbb R^\times}|t|^{b+z}\operatorname{sgn}(t)^\epsilon
       \|tP+P'\|^{-2b}f_\infty([tP+P'])\,\frac{dt}{|t|}.
```
Near zero expand the smooth factor in real Taylor series to any finite order. At infinity substitute $`t\mapsto1/t`$ and interchange $`P,P'`$ and $`z,-z`$. Summation over the two signs leaves only the powers of parity $`\epsilon`$. Consequently division by
$`\Gamma_{\mathbb R}(b+z+\epsilon)\Gamma_{\mathbb R}(b-z+\epsilon)`$, where $`\Gamma_{\mathbb R}(u)=\pi^{-u/2}\Gamma(u/2)`$, gives an entire function. The original Mellin transform, continued off its poles, decreases rapidly in $`|\Im z|`$ in bounded real strips for parameters in compact sets. Indeed subtract the required Taylor monomials with smooth cutoffs. The remainder permits arbitrary integrations by parts with $`t\partial_t`$, and the Mellin integral of each cutoff monomial is the transform of a smooth compactly supported logarithmic derivative divided by its shifted exponent.

Let $`\Lambda(d,\chi)=\Gamma_{\mathbb R}(d+\epsilon)L(d,\chi)`$. By (4) the integrand in (3) is an entire factor times
```math
\Lambda(b+z,\chi)\Lambda(b-z,\chi^{-1})
          L(c+z,\chi)L(c-z,\chi^{-1}).                            \tag{5}
```
Use the classical analytic continuation of primitive Dirichlet functions. For the trivial character the completed factors have simple poles at one and zero and the uncompleted factors only at one. Otherwise all four functions are entire. To bound the integrand on far vertical tails, return to the uncompleted functions and the original real Mellin transform. Polynomial growth of the Dirichlet functions in vertical strips and the preceding rapid decay justify finite contour movements.

For the trivial character, the initial assignments of poles to the left and right of the line are
```math
\mathcal L=\{1-b,-b,1-c\},\qquad
           \mathcal R=\{b-1,b,c-1\}.                             \tag{6}
```
Throughout, an assignment means a vertical line missing all poles together with residue corrections. Add the residue of a left label lying to the right of the line, and subtract that of a right label lying to the left. This agrees with a contour keeping the indicated poles on their assigned sides in the sense of winding numbers. Cauchy's theorem shows independence of the line. At colliding labels on the same side use a single small circle enclosing the cluster, whose integral is holomorphic. At distinct generic parameters the residue corrections are meromorphic, and their only possible singularities are collisions between labels. The local formulas continue meromorphically also through multiple collisions by taking a fixed avoiding line and using the finite sum of the separated simple-residue formulas. The germ is independent of the line by meromorphic uniqueness.

Opposite-side collisions in (6) give exactly the first list of possible polar factors in (2). At generic points on each listed divisor only simple poles occur. When two pairs collide along the same divisor, the collision locations are distinct at a generic point, so their two contributions add. Higher-codimension intersections add no divisorial orders. Equivalently, clear the individual linear factors and use holomorphic extension across codimension at least two.

## 4. The two rational root terms

At generic parameters in the initial region the following exact residue identities hold for the trivial character,
```math
\boxed{\displaystyle
     \operatorname{Res}_{z=-b}\mathcal M_1(z)=-F(P'),\qquad
     \operatorname{Res}_{z=b}\mathcal M_1(z)=F(P).}                \tag{7}
```
Here the residues are in the variable $`z`$, with $`b,c`$ fixed. The real residues at the two ends are
```math
2|\kappa|_\infty^b\|P'\|^{-2b} f_\infty(P'),\qquad
 -2|\kappa|_\infty^b\|P\|^{-2b} f_\infty(P).
```
At each finite prime let $`f_p^*=f_p`$ at $`S`$ and $`f_p^*=H_p`$ elsewhere. For the first root,
```math
\left.(1-p^{-b-z})M_{p,1}(z)\right|_{z=-b}
                          =|\kappa|_p^b f_p^*(P').                \tag{8}
```
Indeed on $`v_p(t)=n>0`$ the local integral is a geometric sum with coefficients tending to $`|\kappa|_p^b f_p^*(P')`$ after removal of $`p^{-n(b+z)}`$. This follows at good primes, including the lifts, by uniform convergence of the locally constant Taylor coefficients to a continuous function in the initial region. The negative end is then convergent near $`z=-b`$. Taking the one-sided geometric limit proves (8) since §2 gives the meromorphic local expression. At $`z=b`$ the corresponding factor is $`1-p^{-b+z}`$ and the root is $`P`$.

Globally the removed factors in (8) represent the one Riemann zeta function $`\zeta(b+z)`$. Its value at $`z=-b`$ is $`-1/2`$ by continuation. After its removal the other three unramified Euler factors have arguments $`2b,c-b,c+b`$, all in their absolute convergence region here. Thus one can multiply the remaining local values in (8) directly. The constants $`|\kappa|_v^b`$ cancel by the product formula. This proves the first identity of (7). The change of sign of the real residue proves the other. In particular the factor two at each end and the negative half from the finite Euler series are both necessary.

By the contour convention in §3, changing $`-b`$ from a left label to a right label subtracts its residue, adding $`F(P')`$. Changing $`b`$ from right to left adds its residue, adding $`F(P)`$. Thus $`I`$ has the same integral representation with new assignments
```math
\mathcal L'=\{1-b,1-c,b\},\qquad
          \mathcal R'=\{b-1,c-1,-b\}.                             \tag{9}
```
The opposite-side collisions of (9) give the second polynomial of (2), with at most simple order on every component by the same argument as before. In particular the two collisions at $`c=b+1`$ occur at $`z=\pm b`$, generically distinct. No principal-value convention is needed.

**A removable factor.** In fact $`b`$ can be dropped from both products in (2). At $`b=0`$ and generic $`c`$ the only collision is at $`z=0`$ for the trivial character. The real transform there is a sum of a holomorphic term and two terms with simple denominators $`b+z`$ and $`b-z`$, by the separate Taylor expansions at the two ends. It has no term with both denominators. Since the finite Riemann zeta functions of $`b\pm z`$ are regular at zero, the residues of the individual simple poles extend holomorphically through this collision. Thus $`b=0`$ is removable even before combining with other types of fiber. After the uniform bounds of §5 the same conclusion holds for each corresponding summed expression, by division of the holomorphic numerator vanishing on this hyperplane.

## 5. Uniformity and summing lifted rows

Here is the uniformity needed to sum over first rational directions $`v`$ and over the coefficient of $`A^i`$ at the good primes. Fix $`M_1>5`$ and take compact subsets of $`|\Re b|,|\Re c|<M_1`$. The contribution of a single choice of lifted seeds at finitely many places, after clearing the appropriate polynomial (2), is bounded by
```math
O\left((2+\|v\|)^K
                              \prod_{p:\ i_p>0}p^{K i_p}\right),   \tag{10}
```
with $`K`$ depending on $`M_1`$, the fixed form and tests. The implicit constant may depend on the compact subset. We use the levels and the coefficient bounds of §7 of the symmetrizer note. The same bound, with enlarged $`K`$, includes summing all seed choices at the indicated rows.

* The coefficients of $`Q(w)=F(v,w)`$ are $`O((1+\|v\|)^2)`$. Factor the primitive part into two primitive integral linear forms by Gauss's lemma. Their norms and the content are polynomially bounded in $`1+\|v\|`$. Indeed on the product of the two real unit circles the coefficient norm of the product of the linear forms has positive minimum. This bounds $`\|P\|,\|P'\|,|\kappa|`$ polynomially, with $`\kappa`$ a nonzero integer. The root bracket is also a nonzero integer of polynomial size, bounding $`\prod p^{h_p}`$. On a real bounded chart $`\|tP+P'\|\ge |[P,P']|/\|P\|`$, with the analogous bound after inversion. Thus each fixed finite number of real seminorms used in §3 is polynomially bounded in $`1+\|v\|`$.
* In row $`i_p`$ the symmetrizer construction has $`j\le i_p,\ R\le2i_p,\ k=2j+R`$, $`|M|\ll i_p`$, with scalar coefficients $`O(D^{i_p})`$ up to fixed polynomial factors. The number of balls and starting indices is at most $`p^{O(i_p)}`$ for $`i_p>0`$. The subsequent normalization is convolution by $`q^l`$, $`l\le i_p`$, with scalar coefficients of at most absolute exponential growth by §11 of the recurrence note. It preserves these bounds with enlarged constants. At row zero one has only the ordinary seed, since $`j=R=0`$ and the leading term is one.
* For a lift, both displacements of the two primitive roots under $`g^{-1}`$ lie in $`[0,R]`$. The change in their ratio therefore has $`|v_p(\eta)|\le R`$ and $`m'+h'\le h_p+O(i_p)`$. By (2) of the fibers note the correction polynomial costs at most $`p^{O(h_p+i_p)}`$ on bounded real strips for $`b,c,z`$, with factor one if $`h_p=i_p=0`$. In fact the local coefficients in the polynomial there depend on the ratio character only through bounded powers of its value on a uniformizer, of degree $`O(m'+h'+1)`$. Twisting by $`|t|^z`$ on such a strip obeys the same bound. The finitely many exceptional factors have polynomial cost by the level bound in §2 and the bracket bound. The number of characters and their conductors are bounded by a fixed multiple of $`\prod p^{h_p+O(i_p)}`$, with fixed extra levels at $`S`$.
* The Dirichlet functions on fixed vertical strips away from their poles cost a polynomial in $`1+|\Im z|`$ and the conductor. This follows from absolute convergence on a right line, the Dirichlet functional equation and Stirling on a left line, and the strip bound by Phragmén–Lindelöf after clearing the residual pole. The same estimates apply to fixed derivatives on smaller pole-free sets by Cauchy's formula. The real Mellin bound absorbs the vertical powers. For uniformity at collisions multiply first by (2). The resulting holomorphic function on each compact set can be bounded by Cauchy's formula on a finite cover by small bidisks with distinguished boundaries avoiding all collision hyperplanes. Such bidisks exist by choosing unequal generic radii for the linear equations through each center and shrinking to avoid the others. On these boundaries finitely many choices of contour, with bounded residue corrections away from collisions, give (10).

To see that $`K`$ depends only on the real strip and fixed data, all pole locations have $`|\Re z|\le M_1+1`$. Use lines with $`|\Re z|\le M_1+2`$, and enlarge the real strips by two for the small contours. Both the number of Taylor derivatives needed and the exponent in the Dirichlet function bound depend only on these enlarged real strips. Large imaginary parts of the centers or small distances to other poles affect the implicit constant on a compact set.

Thus for some $`A_{M_1}`$ the products $`\Pi\,\mathcal H_{\rm split}`$ and $`\Pi^\circ\,\mathcal H_{\rm split}^\circ`$ are holomorphic on
```math
|\Re b|,|\Re c|<M_1,\qquad \Re a>A_{M_1}.
```
Indeed inserting $`A^{i_p}`$ costs $`p^{-(2\Re a-1)i_p}`$. After (10) these sums have a convergent product majorant for $`2\Re a-1>K+1`$. The first directions are summable when $`2\Re a>K+2`$ because they carry $`\|v\|^{-2a}`$. The strip contains an open part of the original domain, for instance near $`b=3/2,c=4`$ with $`\Re a`$ sufficiently large. Fixed smooth angular tests on both directions have uniformly bounded seminorms after fixing the first argument. The same estimates hold locally for holomorphic families with common finite levels.

## 6. The pole at $`s=2`$

For $`\Re b`$ large and $`\Re a`$ sufficiently large the split open-orbit contribution has no pole on $`c-b=1`$ by (2). Hence after summing the rows the whole residue there is the sum of the two rational root contributions, each counted once by (7). With the normalization (17) of [`incidence-recursion.md`](incidence-recursion.md) it is
```math
\boxed{\displaystyle
    \operatorname{Res}_{s=2}\mathcal H_{\rm split}[f]
      =\kappa_S\mathcal Z(a,b)
       \sum_{\substack{P_0\in X(\mathbb Q)\\
               F(x(P_0),\cdot)\ \mathrm{has\ distinct\ roots}}}
       \frac{f(x(P_0),y(P_0))}
            {\|x(P_0)\|^{2a}\|y(P_0)\|^{2b}} .}                   \tag{11}
```
Here $`\kappa_S,\mathcal Z`$ are those of (14)–(15) of [`incidence-tube.md`](incidence-tube.md). This follows from (10)–(11) there and the one-to-one correspondence between a point of the displayed set and a root direction in a split fiber. The residue has no extra multiplicity since $`dc/ds=1`$ at fixed $`b`$. A repeated rational root, if present, must be accounted for separately. The contour calculation on the nonsingular split torus does not include it. The separate residue (11) continues to $`\Re(a+b)>0`$ by the same height argument as the full incidence residue. The present large-$`\Re a`$ estimates do not give continuation of the whole split family to that half-space.
