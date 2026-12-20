# Check of secant lines and large-ball density

**Verdict (b).** The counting assertions for the fixed data of the note hold by classical arguments. The comparison of their constants is **OPEN**. Given the December inputs, it is equivalent to strong BSD. The radius suggested by a volume of order one is too small for a relative density law. In fact a single rational secant already gives an obstruction.

I audited [`secants.md`](secants.md) (SHA-256 beginning aa58a6ab7652fd24). Numbers (1)–(10) in this audit refer to that version. PROVED means re-derived here, allowing classical theorems identified in the argument. CONDITIONAL identifies use of unrefereed inputs. The extra results and computations below are checks.

## 1. Fixed data and recovery of the endpoints

**PROVED, §1 setup and (1)–(2).** Write $`r>0,d,R`$ for rational rank, torsion order and the regulator for the Gram form $`H(P)=\lim 4^{-i}h_x(2^iP)`$. Fix $`l\ge4,\ m=3l,\ h_l=\#\mathrm{Ш}(E)[l]`$. Work in each component separately. Ordinary finite descent gives $`h_l<\infty`$. For a torsor killed by $`l`$ its degree-$`l`$ Picard torsor is trivial. A rational class lifts to a line bundle since local points kill its Brauer obstruction locally, hence globally by Brauer reciprocity. Use $`B,C=B^2,L=B^3`$ in the note, of degrees $`l,2l,m`$. On the trivial component take $`L=\mathcal O(mO)`$. All are very ample and remain so on every good fibre. For the models one can use the classical minimal regular model theorem for curves of positive genus and compatibility with completion. At each good prime the torsor over $`\mathbb Q_p`$ is isomorphic to $`E`$ by a local point, so its minimal regular model there is smooth with geometrically integral special fibre. The line bundles can be extended on the smooth proper good models by divisor closure, using compatible powers. Their section lattices are free over the integers localized away from the bad places by base change and principality. Use the resulting fixed bases. Write
```math
X=e^t,\qquad e_p=\lfloor t/\log p\rfloor,\qquad
 M=\prod_{p\le X,\ p\nmid N_E}p^{e_p},\qquad R_2=\sqrt M e^w,\quad
 w\to\infty,\quad w=o(t).
```
The prime number theorem gives $`\log M\sim X`$ and $`\log\operatorname{rad}M\sim X`$. Projective acceptance means that the reduction of a primitive vector belongs to the curve over each local ring in (1), with multiplication by a unit allowed. External means that the characteristic-zero point is off the curve. Opposite primitive vectors represent the same projective point.

**PROVED, §2.** Regard $`y`$ as a functional and put $`A_y(b,c)=y(bc)`$. Multiplication onto $`H^0(L)`$ is surjective over an algebraic closure and on the good fibres. Choose two sections of $`B`$ with no common zero there. The pencil sequence tensored with $`C`$ has kernel $`CB^{-1}`$ of positive degree, so $`H^1`$ of that kernel vanishes. In particular $`A_y\ne0`$ for $`y\ne0`$. At a prime power of acceptance, $`A_y`$ modulo $`p^{e_p}`$ is a unit times a column of evaluations of $`B`$ times a row of evaluations of $`C`$. Each factor is unimodular by base point freeness. The deductions can be made in two ways.

* Every integral quadric through the embedded curve vanishes at $`y`$ modulo $`M`$ after clearing fixed denominators. This alone only bounds its value by $`O(Me^{2w})`$, insufficient to force zero.
* In the multiplication matrix the two-row minors are divisible by $`p^{e_p}`$. After a unit pivot and row elimination all but the pivot row are divisible by $`p^{e_p}`$, so **every** three-row minor is divisible by $`p^{2e_p}`$. Invariance of the ideal of minors under invertible operations justifies passing back. Fixed denominators are supported at bad primes, so one obtains divisibility by $`M^2`$ for the cleared three-row minors. Their absolute values are $`O(M^{3/2}e^{3w})=o(M^2)`$. These minors vanish integrally.

For rank $`j\in\{1,2\}`$, the left kernel $`W\subset H^0(B)`$ has dimension $`l-j\ge2`$. Let $`D`$ be its scheme-theoretic fixed divisor. Riemann–Roch gives $`\deg D\le j`$ since a degree-zero bundle cannot have two independent sections. After removing $`D`$ choose a pencil in the residual space without base points over the algebraic closure. The same exact sequence now has kernel $`CB^{-1}(D)`$ of positive degree. Thus $`y`$ annihilates $`H^0(L(-D))`$ and factors through restriction to $`D`$. A multiplication pairing supported on a length-$`\deg D`$ scheme has rank at most $`\deg D`$. Therefore $`\deg D=j`$ and $`W=H^0(B(-D))`$. Any other length-$`j`$ spanning divisor would have its vanishing space contained in $`W`$, hence equal, and can be recovered as its fixed divisor. This proves uniqueness including doubled points. Rank one gives the original embedded curve, so an external point has rank exactly two. Galois invariance gives a rational degree-two divisor, so far possibly nonsplit.

Take two independent columns in $`A_y`$. Their wedge gives the Plücker vector for the annihilator of $`W`$. Clearing fixed denominators and dividing by $`M`$ gives an integral representative of size $`O(e^{2w})`$. Thus the Plücker height is at most $`2w+O(1)`$. The map $`D\mapsto H^0(B(-D))`$ on $`\operatorname{Sym}^2 X_a`$ is a morphism by constant rank and geometrically injective by residual base point freeness. It is finite onto its image by properness and quasi-finiteness. Pull back the ample Plücker bundle, then pull back along the finite map from $`X_a^2`$. Ample height comparison bounds each endpoint's logarithmic height by $`O(w+1)`$, uniformly even for a varying quadratic field.

**PROVED, §3.** At a good prime the degree-two divisor has finite flat closure, by torsion-free closure over a DVR and properness with finite fibres. Equivalently take the sum of the horizontal prime divisors with multiplicity on the regular model. The section lattice vanishing on that closure is saturated, as is the integral left kernel of $`A_y`$. They coincide over the fraction field, hence integrally. Reduction of the former fills all of $`H^0(B(-D_p))`$ by positive degree and base change. The rank-one reduction at the accepted point $`P_p`$ shows that every one of these sections vanishes at $`P_p`$. Since the residual bundle has degree $`l-2\ge2`$, their common zero scheme in $`B`$ is precisely $`D_p`$. So $`D_p`$ has a rational support point.

If the endpoints were a nonsplit pair, normalize them in a common chart using a coordinate nonzero at both conjugates. Choose a coordinate ratio separating them. It has a primitive integral quadratic polynomial of height $`\exp(O(w+1))`$. The same bound holds for denominators of all the ratios, by multiplying each by the leading coefficient of its minimal polynomial to get an algebraic integer. Exclude primes dividing the product of these coefficients, the nonzero discriminant of the chosen polynomial, 2 and the bad primes. This product $`D_0`$ and the conductor $`f`$ of the quadratic character have size $`\exp(O(w+1))`$. Choose a unit class of character $`-1`$ modulo $`f`$, and impose 1 at excluded primes not dividing $`f`$. The Chinese remainder theorem produces a positive integer at most $`f|D_0|<X`$ coprime to the exclusions. A prime factor has character $`-1`$. At that prime the two distinct reduced conjugates have no rational support point, a contradiction. This elementary step needs no effective Chebotarev or RH.

A rational double divisor $`2P`$ forces rational $`P`$. An integral representative of $`P`$ of primitive coordinates has size $`\exp(O(w+1))`$. Its wedge with $`y`$ is divisible by $`\operatorname{rad}M`$ and has size at most $`\sqrt M\exp(O(w+1))`$. It must vanish, contradicting externality. The two endpoints are therefore distinct and rational, trivializing the torsor. This proves (i) on the stated range.

**PROVED scope.** All thresholds are for fixed curve, fixed $`l`$, fixed extensions and bases, simultaneously for the finite list of torsors. A fixed rational change of allowed bases changes logarithmic heights by a bounded amount depending on that change. No uniformity in $`l`$ is established. Uniformity over arbitrary bases is false even for fixed $`l`$. At any large fixed $`t`$ partition the full prime powers into three nonempty factors $`F_i`$ with product $`M`$. Use three fixed distinct rational endpoints and remove the content from $`\sum_{i=1}^3(M/F_i)u_i`$. The result passes (1) and has rank three by independence of evaluations in both smaller embeddings. A unimodular change of point coordinates can carry this primitive vector to the first coordinate vector, preserving rank and acceptance while making its length one. The change depends on $`t`$. In fact for each fixed data set the recovery argument works for $`w\le c t`$ with a sufficiently small positive data-dependent $`c`$, by requiring the logarithmic CRT bound above to be less than $`t`$.

## 2. Exact local test, minimum and count of lines

**PROVED, §4 and (5), including coincident reductions.** For primitive coordinate columns $`u,v`$ at $`P,Q`$, put $`U=\|u\|,\ V=\|v\|,\ g=\gcd(u\wedge v)>0,\ \sin\theta=\|u\wedge v\|/(UV)`$. The gcd means the positive gcd of all coordinates. Write $`y=A u+D v`$, with rational coefficients, a primitive integral vector and $`AD\ne0`$. Wedging against each endpoint gives integers $`a=gA,\ b'=gD`$.

At a good $`p`$, $`s=v_p(g)`$ is the largest depth to which the two sections coincide. If $`s>0`$, normalize a common unit coordinate. Then the minimum valuation of the affine differences is $`s`$, and the remaining wedge coordinates cannot have smaller valuation. For $`s=0`$ the reductions are distinct. All three complete systems $`B,C,L`$ are closed immersions over the good model and hence give the same depth on every $`\mathbb Z/p^j`$-point. At the two endpoints, $`A_u`$ and $`A_v`$ are unit multiples of outer products of primitive evaluation vectors. A two-row minor of $`A_y`$ expands to $`AD`$ times a row wedge times a column wedge, up to units. The two minimum valuations $`s,s`$ can be attained independently. Thus acceptance implies $`v_p(AD)+2s\ge e_p`$, or
```math
M\mid a b'.
```
Since $`AD\ne0`$, projecting off $`u`$ and off $`v`$ and multiplying the two norm bounds gives
$`\|y\|^2\ge |AD|UV\sin^2\theta\ge M UV\sin^2\theta/g^2`$.
No assumption $`2s<e_p`$ is needed for this lower bound.

**PROVED, useful converse.** For primitive $`y`$ on this line, the same divisibility is sufficient. For $`s=0`$ both coefficients are integral, at least one is a unit, and the other is zero modulo $`p^{e_p}`$. For $`s>0`$ write local unit-normalized columns as $`(1,x),(1,x')`$, changing the coefficients by units to $`A',D'`$. If their minimum valuation is negative they must have equal valuation, by integrality of the first coordinate. Then $`v_p(D')+s\ge e_p/2>0`$. If both are integral the inequality $`v_p(D')+s>0`$ is automatic. Thus the term $`D'(x'-x)`$ is zero modulo $`p`$, and $`A'+D'`$ is a unit by primitivity. In this chart $`y`$ has coordinate $`x+\gamma(x'-x)`$ with $`\gamma=D'/(A'+D')`$. For an integral equation $`f`$, put $`f(x+z(x'-x))=\sum_i c_i z^i`$, $`v_p(c_i)\ge i s`$. Since the values at $`0,1`$ vanish, the value at $`\gamma`$ is
```math
\sum_{i\ge2}c_i\,\gamma(\gamma-1)(1+\gamma+\cdots+\gamma^{i-2}).
```
It vanishes modulo $`p^{e_p}`$, since $`v_p(\gamma(\gamma-1))+2s\ge e_p`$ and $`v_p(\gamma)\ge-s`$. This proof even permits nonintegral interpolation parameters.

Consequently an exact finite test for a given pair at radius $`Y`$ is to set $`L_{uv}=\|u\wedge v\|/g`$ and require
```math
\begin{gathered}
 0<|a|\le Y V/L_{uv},\qquad 0<|b'|\le Y U/L_{uv},\qquad M\mid a b',\\
 \gcd(a u+b' v)=g,\qquad \|a u+b'v\|\le gY .                 \tag{A}
 \end{gathered}
```
The coefficient bounds follow by wedging. A line with two distinct endpoints contains no third curve point, since length-three schemes impose independent conditions in degree $`m\ge4`$. This test is for vectors off the endpoints, up to simultaneous sign.

**PROVED, (6) and lower half of (4).** On $`E^2`$ the coordinate wedges are sections of $`\operatorname{pr}_1^*L\otimes\operatorname{pr}_2^*L`$ vanishing on the diagonal. After dividing by the diagonal they are base point free, off it by injectivity and on it by nonzero projective derivative. Thus the height of the primitive Plücker vector is
```math
\log(UV\sin\theta/g)=\log U+\log V-\tfrac12 H(P-Q)+O(1).
```
Here the diagonal is the pullback of $`O`$ by subtraction and $`h_O=\frac12H+O(1)`$ since $`x`$ has pole divisor $`2O`$. Euclidean and max norms change heights by a bounded amount. Also $`\log U+\log V=(m/2)(H(P)+H(Q))+O(1)`$ on the trivial component. Thus $`2\log(g/\sin\theta)=H(P-Q)+O(1)`$ including at bad primes, and (5) gives the claimed lower bound $`2\log\lambda-\log M\ge q-O(1)`$ with
$`q=\frac m2(H(P)+H(Q))-H(P-Q)`$.

**PROVED, upper half of (4).** Write $`g=g_{\rm good}g_{\rm bad}`$. For $`H(P)+H(Q)=O(w)`$, the parallelogram bound gives $`\log g\le H(P-Q)/2+O(1)=O(w+1)`$. For any good prime of positive coincidence depth $`s`$,
$`(2s+1)\log p\le3\log g<t`$ eventually. Hence **every** such prime is included and $`e_p\ge2s+1`$. No division by a missing prime power occurs. The construction uses a coprime split of $`K=M/g_{\rm good}^2=A D`$, after removing the square forced by the good coincidence depths.

We want $`\log A`$ within a bounded error of $`(\log K+\log(V/U))/2`$. The adjusted powers weigh at most $`t`$ in logarithms. Reserve $`\lceil t^2\rceil`$ disjoint pairs of primes, one each in $`[X/4,X/3]`$ and $`[2X/3,X]`$, available by the prime number theorem. None divides $`g`$, all have exponent one. Begin with the smaller primes in $`A`$, the larger in $`D`$. The total reserved weight is $`O(t^3)=o(\log K)`$, and $`\log(V/U)=O(w+1)`$. Fill $`A`$ by unreserved whole powers until the next one would overshoot. The remaining gap is at most $`t`$, and the total switchable weight is at least $`\lceil t^2\rceil\log2`$. Each swap adds at most $`\log4`$, so $`AU\asymp DV`$.

The vector $`Au+Dv`$ is primitive at every $`p\mid M`$ because one coefficient is a unit and the other is divisible by $`p^{e_p-2s}`$. Divide out its remaining content away from $`M`$. The local test above applies, or use integral interpolation as in the note. The squared length is at most $`O(KUV)`$. Substituting (6) gives precisely
```math
2\log\lambda-\log M\le q+2\log g_{\rm bad}
                              +2\log(1/\sin\theta)+O(1).
```
This gives an upper bound within the displayed error. Exact minimization can also involve other coefficient choices. At a finite level with $`2s\ge e_p`$, use (A) directly. Merely replacing $`e_p-2s`$ by zero need not give a primitive vector.

**PROVED, (7).** In a height box $`H(P)+H(Q)\le Cw`$, the loss $`\log g_{\rm bad}+\log(1/\sin\theta)>\epsilon w`$ forces the difference into an arbitrarily small neighborhood of zero at one of finitely many places. This follows from projective distance, compactness of the local group and injectivity of the embedding, even without good reduction at that place. For any fixed $`J`$, choose the neighborhood so its translates by the first $`J`$ multiples of one nontorsion rational point are disjoint. Translation of the first variable by those multiples puts the pairs in $`H(P)+H(Q)\le(C+1)w`$ for all sufficiently large $`w`$. The enlarged box has $`O_{C,E}(w^r)`$ pairs independently of $`J`$. Divide by $`J`$, take limsup, then $`J\to\infty`$ and sum over places. This proves the required $`o(w^r)`$.

**PROVED, (3).** In orthonormal height coordinates the quadratic form is
```math
q=\tfrac m2\left\|\frac{P+Q}{\sqrt2}\right\|^2+
       (\tfrac m2-2)\left\|\frac{P-Q}{\sqrt2}\right\|^2.
```
Here $`P,Q`$ denote free vectors tensored with $`\mathbb R`$. Each block has diagonal $`(m-2)/2`$, off-diagonal 1, determinant $`m(m-4)/4`$, so positivity is exactly $`m>4`$. All counted pairs then have $`H(P)+H(Q)=O(w)`$. For the upper bound count $`q\le2w+O(1)`$. For the lower bound take $`q\le(2-\epsilon)w`$, omitting the $`o(w^r)`$ losses in (7) at a smaller $`\epsilon`$. The two-copy lattice has covolume $`R`$ and every free pair has $`d^2`$ lifts. The Euclidean unit $`2r`$-ball has volume $`\pi^r/r!`$. Its scaled volume at $`q\le2w`$ is
```math
\frac{\pi^r}{r!}\frac{(2w)^r}{(m(m-4)/4)^{r/2}}.
```
Tiling by a fixed fundamental parallelotope bounds the boundary error by $`O_{E,m}(1+w^{r-1/2})`$. The diagonal, anti-diagonal and even the sets with $`P-Q`$ or $`P+Q`$ torsion contribute only $`O_E(w^{r/2})`$ each by fixing one free coordinate. Only the actual diagonal must be removed. The unordered pair determines the line and conversely by independence of triples. Swapping distinct endpoints acts freely, so the factor is $`1/2`$ even if the difference has order two. Taking $`\epsilon\downarrow0`$ proves
```math
S_l(t,w)\sim \frac{d^2}{2R}\frac{\pi^r}{r!}
             \left(\frac{4w}{\sqrt{m(m-4)}}\right)^r .
```
No analytic hypothesis on $`E`$ is needed.

## 3. What changes in degree four

**PROVED, the degenerate count.** This is a separate $`|4O|`$ experiment on the trivial curve. Degree four is outside $`m=3l,\ l\ge4`$. Now $`q(P,Q)=H(P+Q)`$ by the parallelogram law. For every sum $`S`$ of height at most $`2w`$, all $`Q=S-P`$ pass the form cutoff. For positive rank the count of unordered distinct pairs in this sublevel set is **infinite even at fixed $`w\ge0`$**, already for $`S=O`$. Each such pair determines a different secant, since any three points impose independent conditions. Every bounded ball still contains only finitely many integral vectors.

An exact replacement for the divergent volume is the following truncated count. Use a second height cutoff $`H(P)+H(Q)\le L`$ with $`L/w\to\infty`$. For the form cutoff alone the number of distinct lines is
```math
(1+o(1))\frac{d^2 v_r^2}{2R}(wL)^{r/2},
 \qquad v_r=\pi^{r/2}/\Gamma(1+r/2).
```
Indeed in the orthogonal coordinates $`z_\pm=(P\pm Q)/\sqrt2`$ the region is $`\|z_+\|^2\le w,\ \|z_-\|^2\le L-\|z_+\|^2`$. Bound the second squared radius between $`L-w`$ and $`L`$. Tiling the product of balls gives the stated volume and relative error $`o(1)`$ as both radii grow. The actual diagonal contributes $`O(w^{r/2})`$.

**PROVED, finite-radius rational secants in the quartic embedding.** Write $`S^{\rm rat}_4(t,w)`$ for the number of distinct rational endpoint lines containing an external accepted primitive vector of norm $`\le Y=\sqrt M e^w`$, counting all lines even if a vector lies on more than one. For large $`t`$ it is finite. For any fixed $`0<c<1/3`$, the part with $`H(P)+H(Q)\le ct`$ satisfies
```math
S^{\rm rat}_{4,\le ct}(t,w)\sim\frac{d^2v_r^2}{2R}(cwt)^{r/2}.
                                                               \tag{B}
```
In particular $`S^{\rm rat}_4(t,w)/w^r\to\infty`$. For the unrestricted finite-radius count an exact finite prescription and bounds are
```math
S^{\rm rat}_4(t,w)
 =\frac12\!\!\sum_{\substack{P\ne Q\in E(\mathbb Q)\\
          H(P)+H(Q)\le C_E(\log M+w+1)}}\!\!\mathbf1_{\text{test (A) succeeds}},
 \qquad
 (wt)^{r/2}\ll_E S^{\rm rat}_4(t,w)\ll_E(w\log M)^{r/2}.         \tag{C}
```
Here a sufficiently large $`C_E`$ depends also on the fixed embedding. These statements do not assume the rank-two recovery of §1 for a quartic.

For the proof, the complete quartic model is the intersection of two quadrics. Explicitly in the basis $`1,x,y_{\rm W},x^2`$ they are $`Z_0 Z_3=Z_1^2`$ and the Weierstrass equation homogenized using $`x^3=Z_1Z_3`$ and $`x^2=Z_0Z_3`$ on the affine chart. They give the good model also in characteristics 2 and 3. Indeed the only point outside the affine chart is $`[0:0:0:1]`$, smooth there by the two independent gradients. This description and the local arguments are invariant under integral changes of good projective coordinates.

For distinct reduced endpoints the polar cross terms of the two quadrics cannot both vanish modulo $`p`$, since otherwise the entire line lies in the curve. If the endpoints agree to depth $`s>0`$, normalize as in §2. The cross terms are, up to sign and units, the values of the quadrics on their difference. After division by $`p^s`$ this difference reduces to a nonzero tangent direction, independent of the base column by the normalized coordinate. If both quadratic values on the direction vanished, the tangent line would lie in the curve, again impossible. Thus the minimum valuation of the two cross terms is exactly $`2s`$. This proves the necessity in (A) directly in degree four. Sufficiency follows by the same quadrics or interpolation. The wedge height identity and the proof of the lower bound in (4) therefore still apply, now with $`q=H(P+Q)`$.

For $`H(P)+H(Q)\le ct`$ we have $`3\log g\le3ct+O(1)<t`$. The construction in §2 works since $`\log(V/U)=O(t)=o(\log M)`$ and the reserved primes exceed $`g`$. To control the bad and real losses in this elongated region, translate by $`(P,Q)\mapsto(P+jP_0,Q-jP_0)`$, keeping the sum fixed. The difference shifts by $`2jP_0`$, so disjointness works as in (7), and the enlarged box with $`H(P+Q)\le 2w+O(1)`$ has size $`O((wt)^{r/2})`$ by the product-of-balls calculation. The exceptional fraction is $`o(1)`$. Sandwich by sum-height cutoffs $`2w+O(1)`$ and $`(2-\epsilon)w`$ as before. This proves (B).

To verify the height bound in (C), let $`F_1,F_2`$ be the two quadrics. Each external $`y`$ determines the nonzero quadric $`F_2(y)F_1-F_1(y)F_2`$ in the pencil. A secant through $`y`$ lies on this quadric, since it has three zeros on the line. Every pencil member has rank at least three, as a geometrically reducible quadric would put the irreducible nondegenerate curve in a plane. The singular members are finite in number. For example there is a smooth member over the algebraic closure by Bertini off the base and independent gradients on it. The vertices form a fixed finite set off $`E`$ and cannot pass (1) for all large $`t`$, by divisibility of at least one fixed nonzero integral quadric value after clearing denominators for each rational vertex. Thus $`y`$ is a smooth point of this member. It lies on at most two lines on it. They arise from the nonzero binary quadratic in tangent directions modulo $`y`$. To bound heights, use a nonzero coordinate of $`y`$ to set the matching coordinate of a direction vector to zero. One further linear equation cuts out the tangent plane. Elimination gives two basis vectors of sizes polynomial in $`1+\|y\|`$. The quadratic in their coefficients has polynomially bounded integer coefficients. Any rational root has polynomially bounded primitive coordinates. Restrict the other independent quadric of the pencil to the resulting line. It is nonzero since there is no line on $`E`$. A second rational root bound gives endpoint heights $`O_E(1+\log Y)`$ logarithmically. Combining this with (A) proves the sum formula in (C). The upper bound follows using $`H(P+Q)\le 2w+O(1)`$. Equivalently the finite count can be computed by enumerating vectors and the at most two lines on that quadric, retaining split distinct intersections and deduplicating the lines.

**OPEN in this audit.** I do not obtain a full asymptotic equivalent for the unrestricted quartic vector-induced line count (C). The form count is infinite and (B)–(C) already rule out an extension of the $`w^r`$ asymptotic. In rank zero the degenerate form count is eventually $`\binom d2`$, also attained by the finite set of distinct rational pairs by the same balancing construction.

## 4. Exhaustive small-modulus checks and an independent volume check

**PROVED by finite enumeration for the stated boxes.** I used the trivial component only, $`l=4,m=12`$, on both
```math
37{\rm a}1:\ y_{\rm W}^2+y_{\rm W}=x^3-x,\qquad
 389{\rm a}1:\ y_{\rm W}^2+y_{\rm W}=x^3+x^2-2x .
```
Write the right side as $`x^3+A x^2+B x`$. The monomial columns have entries $`1,x,y_{\rm W},x^2,xy_{\rm W},x^3,\ldots,x^4y_{\rm W},x^6`$ in increasing pole order $`0,2,3,\ldots,12`$, with the last unit vector for $`O`$. These monomials are full on every good fibre by distinct pole orders. I used $`X=7,8,9`$, i.e. $`M=420,840,2520`$, and $`e^w=2,3,4`$. This tests finite cases only.

**Direct route, with no endpoint assumption.** For each $`q=p^{e_p}`$, enumerate all affine solutions modulo $`q`$. Add the points reducing to infinity in coordinates $`u=y_{\rm W}/x^2,\ v=1/x`$, both in $`p\mathbb Z/q`$, solving
$`u^2+uv^2=v+Av^2+Bv^3`$.
This is the smooth chart at infinity, with coordinates normalized by $`x^6`$, so the entries there are $`v^6,v^{6-i},uv^{4-j}`$ for $`1,x^i,x^j y_{\rm W}`$ respectively. Multiply each by every unit modulo $`q`$. Check there are no duplicates. Combine the four local lists by CRT in each coordinate. For these radii $`4\sqrt M<M/2`$, so the centered lift is the only possible one. Retain nonzero lifts with first nonzero coordinate positive, gcd one and squared length within the bound. I computed $`\operatorname{rank}A_y`$ by integer elimination in the $`4`$-by-$`8`$ matrix, multiplying monomials with the substitution $`y_{\rm W}^2=x^3+A x^2+B x-y_{\rm W}`$.

**Independent endpoint route.** Enumerate $`O`$ and $`x=a/c^2`$ with $`(a,c)=1,\ c>0,\ \max(|a|,c^2)\le100`$. Test squareness of $`c^6+4(a^3+A a^2 c^2+B a c^4)`$, keeping both ordinates $`(-c^3\pm\sqrt{\cdot})/(2c^3)`$. This gives 19 points for 37a1 and 39 for 389a1. Take all unordered pairs of distinct points, clear denominators in the columns and use (A), enumerating $`a>0`$ there and both signs of $`b'`$ in steps $`M/\gcd(a,M)`$. I compared the resulting primitive vector sets up to sign. Every directly enumerated rank-two vector was matched and no two pairs gave the same external vector. Thus the endpoint cutoff was sufficient for these computations.

The following table gives the number of CRT vectors before centering and filtering, then the numbers of projective primitive vectors on the curve, on rational secants off the curve, and outside both. The last column counts the lines only once.

| Curve | $`M`$ | CRT vectors | $`e^w`$ | On curve | Secant vectors | Other | Lines |
|---|---:|---:|---:|---:|---:|---:|---:|
| 37a1 | 420 | 483,840 | 2 | 7 | 40 | 0 | 7 |
| 37a1 | 420 | 483,840 | 3 | 7 | 179 | 0 | 18 |
| 37a1 | 420 | 483,840 | 4 | 7 | 403 | 4 | 19 |
| 37a1 | 840 | 1,935,360 | 2 | 7 | 35 | 0 | 8 |
| 37a1 | 840 | 1,935,360 | 3 | 8 | 182 | 0 | 19 |
| 37a1 | 840 | 1,935,360 | 4 | 9 | 417 | 0 | 19 |
| 37a1 | 2520 | 17,418,240 | 2 | 9 | 38 | 0 | 8 |
| 37a1 | 2520 | 17,418,240 | 3 | 9 | 162 | 0 | 19 |
| 37a1 | 2520 | 17,418,240 | 4 | 9 | 368 | 0 | 19 |
| 389a1 | 420 | 673,920 | 2 | 7 | 36 | 0 | 5 |
| 389a1 | 420 | 673,920 | 3 | 7 | 143 | 0 | 12 |
| 389a1 | 420 | 673,920 | 4 | 9 | 340 | 4 | 18 |
| 389a1 | 840 | 2,695,680 | 2 | 7 | 29 | 0 | 5 |
| 389a1 | 840 | 2,695,680 | 3 | 9 | 145 | 0 | 17 |
| 389a1 | 840 | 2,695,680 | 4 | 9 | 339 | 0 | 18 |
| 389a1 | 2520 | 24,261,120 | 2 | 9 | 34 | 0 | 5 |
| 389a1 | 2520 | 24,261,120 | 3 | 9 | 122 | 0 | 15 |
| 389a1 | 2520 | 24,261,120 | 4 | 9 | 291 | 0 | 19 |

**PROVED finite exceptions.** At $`M=420,\ e^w=4`$, on both curves
```math
y=(24,0,60,0,0,0,0,0,0,0,0,-35)
 =84u_{(0,0)}-60u_{(0,-1)}-35u_O .
```
It has norm squared $`5401<16M`$, is primitive, reduces projectively to $`O`$ modulo 4 and 3, to $`(0,0)`$ modulo 5 and $`(0,-1)`$ modulo 7. The three evaluation vectors are independent in both smaller embeddings since degree $`4`$ and degree $`8`$ separate triples. Thus the rank is three. All four exceptions on each curve had rank three. This disproves an all-moduli version of (i) and is consistent with the eventual statement. A collision example on 37a1 is $`P=(-1,-1), Q=(1,-1), g=2,\ (a,b')=(20,-42)`$ at $`M=420`$. Here $`e_2=2s=2`$ and (A) still succeeds.

**Numerical evidence for (3) separately.** I used the free Gram matrices and regulators recorded in [`numerics/curves.json`](../numerics/curves.json) and the curve and generator data in [`numerics/gens.txt`](../numerics/gens.txt). These are inputs to the numerical check only. I did not certify the generator indices or real heights anew. Both have recorded $`d=1`$. I rounded the matrix entries to multiples of $`10^{-15}`$, then counted by integer arithmetic in the block matrix $`\left(\begin{smallmatrix}5G&G\\G&5G\end{smallmatrix}\right)`$. A positive lower eigenvalue bound for $`G`$ is the minimum diagonal minus the row's sum of absolute off-diagonal entries, minimized over rows. If this is $`\lambda_0`$, all coordinates have size $`\le\sqrt{2w/(4\lambda_0)}`$. Loop over all but the last, solve the remaining quadratic inequality by integer square root, subtract the diagonal and divide by two.

| Curve | $`w`$ | Unordered pairs $`q\le2w`$ | Main term in (3) |
|---|---:|---:|---:|
| 37a1 | 10 | 118 | 125.47 |
| 37a1 | 100 | 1,236 | 1,254.66 |
| 37a1 | 1,000 | 12,497 | 12,546.61 |
| 389a1 | 10 | 270 | 269.73 |
| 389a1 | 100 | 26,941 | 26,973.18 |
| 389a1 | 1,000 | 2,696,475 | 2,697,317.57 |

This last table tests the ellipsoid constant only. The CRT table tests the actual vectors, without using these Gram matrices.

## 5. Large ball, first vector per secant and the missing inequality

**PROVED, §6 (8).** Let $`G_M`$ denote the number of allowed projective residue classes in a single component, and $`A_M`$ the number of vector residues. Smoothness gives $`p^{e_p-1}`$ lifts per point. The good reduction torsor has $`n_p=\#E(\mathbb F_p)`$ points by local solubility. Scalar multiplication on primitive vectors acts freely. Hence
```math
G_M=\prod_{p\mid M}p^{e_p-1}n_p=M^{1+o(1)},\qquad
 A_M=\varphi(M)G_M=M^{2+o(1)} .
```
The exponents use Hasse and $`\pi(X)=o(\log M)`$. Write $`\mathcal N_t(Y)`$ for the total count of primitive accepted vectors up to sign over the $`h_l`$ components, including curve points. Put
```math
\mathcal V_t(Y)=\frac{h_l v_mY^m}{2\zeta(m)}
 \frac{A_M}{M^m}\prod_{p\mid M}(1-p^{-m})^{-1}.
```
For one vector residue the signed-vector count before identifying opposites follows by Möbius inversion over $`k\le Y,\ (k,M)=1`$. Scaling by $`k^{-1}`$ gives a single new residue. Cubes of side $`M`$ around the lattice points cost $`O_m((Y/(kM))^{m-1}+1)`$ in the ball of radius $`Y/k`$. Summing and extending the main term to infinity costs $`O_m((Y/M)^{m-1}+Y)`$ against a main term $`\gg_m(Y/M)^m`$. Thus $`\mathcal N_t(Y)/\mathcal V_t(Y)\to1`$ both for fixed $`M,\ Y\to\infty`$ and for $`Y=M^2,\ t\to\infty`$. This proves (8) including the diagonal choice of radii.

Set $`b=\Omega_E\prod_{p\mid N_E}c_p,\ b_0=b\prod_{p\mid N_E}(1-a_p/p)`$. Normalize the actual count by
```math
\widetilde U_l(t;Y)=
 b_0\frac{2\zeta(m)\mathcal N_t(Y)}{v_m Y^m}
 \prod_{p\mid M}\frac{p^{me_p}(1-p^{-m})}
                         {p\,\varphi(p^{e_p})p^{e_p-1}} .
```
It is $`U_l(t)(1+o(1))`$ at $`Y=M^2`$, where
```math
U_l(t)=h_l b_0\prod_{p\mid M}n_p/p=h_l b/\mathcal P(t),
 \qquad \mathcal P(t)=\prod_{p\le e^t}L_p(E,1).
```
The last equality holds once all bad primes are included in the cutoff of $`\mathcal P`$. The real period and bad factors are inserted in the normalization. They are not measured by (1).

**PROVED, §6 (9).** Keep the lines detected at $`w=t^{3/4}`$, and write $`s=2\log\lambda-\log M`$ for the shortest accepted external vector on each. Put $`D_m=\sqrt{m(m-4)}`$ and $`\kappa=2\pi/(D_m e^\gamma)`$. For $`\alpha=1/3,2/3`$, (3) gives, for fixed $`x>0`$,
```math
t^{-\alpha r}\#\{s\le xt^\alpha\}
 \ \longrightarrow\ \frac{d^2\pi^r}{2Rr!}(2x/D_m)^r .
```
Here multiplicities are lines. The lower bound of (4) gives $`s\ge-O(1)`$ and count $`O((1+\max(u,0))^r)`$ for $`s\le u`$. The contribution from $`s<0`$ is bounded. Integrate the cumulative count for nonnegative $`s`$ against $`\kappa e^{-\kappa x}\,dx`$, using this domination. Since the $`r`$-th moment is $`r!/\kappa^r`$, this gives
```math
W_{l,\alpha}(t)=2\sum e^{-\kappa s/t^\alpha}
   \sim d^2(e^\gamma t^\alpha)^r/R,\qquad
 W_l(t)= W_{l,2/3}(t)^2/W_{l,1/3}(t)
   \sim d^2(e^\gamma t)^r/R .
```
The weights and the cutoff agree with those in the note. In particular, the exponent of $`t`$ in the quotient is $`r`$.

**CONDITIONAL, §6 (10).** I use the following specific unrefereed hypotheses.

* Elliptic RH, Theorem 1.1 of [rh-sym PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf).
* Rank equality, Theorem 1.1 of [bsd-rank PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf).
* Only for passing from $`h_l`$ to $`h=\#\mathrm{Ш}(E)`$, finiteness, Theorem 1.1 of [sha-finite PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf).

For clarity I apply the previously derived integrated consequence (8) in §5 of [`torsor-duality.md`](torsor-duality.md). With the first two inputs, $`c=c_r`$ the uncompleted leading coefficient, and $`Y_0(t)=\sqrt2(e^\gamma t)^r\mathcal P(t)/c`$, it gives
```math
\int_T^{T+1}|Y_0(t)^{\pm1}-1|^2\,dt=o(1).
```
That calculation uses the explicit formula and the classical second moment at good primes. The extra squares $`e^{t/2}<p\le e^t`$ contribute $`-(\log 2)/2+o(1)`$ to $`\log\mathcal P`$ relative to the prime-power cutoff. This accounts for the direction of the $`\sqrt2`$ factor. No pointwise sharp-product limit, Dedekind RH or higher symmetric power RH is assumed here. By direct cancellation, for $`M_E=cd^2/(bR)`$,
```math
\frac{\widetilde U_l(t;M^2)}{\sqrt2 W_l(t)}
 =\frac{h_l}{M_E}Y_0(t)^{-1}(1+o_l(1)).                       \tag{D}
```
The same holds for $`U_l`$. The bound $`|\log z|\le |z-1|+|z^{-1}-1|`$ for $`z>0`$ controls the log in mean on every unit interval in the tail. Covering $`[T,2T]`$ by such intervals and using the bounded probability density $`\phi`$ gives (10), with limit $`\log(h_l/M_E)`$. In particular its sign and all constants agree with the original calculation.

**OPEN, exact missing estimate.** One version with ordinary positive counts asks, for every $`\epsilon>0`$, for all integers $`j\ge j_0(E,\epsilon)`$, and for all real $`T\ge T_0(E,j,\epsilon,\text{fixed models})`$, with $`l=j!,\ m=3l`$, that
```math
\left|\int_T^{T+1}
 \big(\widetilde U_l(t;M(t)^2)-\sqrt2 W_l(t)\big)\,dt\right|
 \le\epsilon\sqrt2\int_T^{T+1}W_l(t)\,dt .                    \tag{E}
```
All primes, prime powers, components, lengths and multiplicities on both sides were specified above. The quantifiers take the radius limit at fixed $`l`$ first. In particular no estimate uniform in growing dimensions is sought.

**CONDITIONAL proof of equivalence, outcome (b).** For fixed $`l`$, (9) makes $`W_l(t)`$ uniformly equivalent to $`d^2(e^\gamma T)^r/R`$ on the interval. Equation (D) and Cauchy–Schwarz then give the limit of the left side divided by $`\sqrt2\int W_l`$ as $`|h_l/M_E-1|`$. By finiteness, $`h_{j!}=h`$ eventually. Consequently (E) implies $`h=M_E`$, and conversely $`h=M_E`$ gives (E) with exactly the displayed order of limits. The same argument with logarithms gives the other note’s target after (10). The allowed inputs evaluate the limit in terms of $`c`$. Identifying that limit as one for the positive ratio, or zero for its log, remains the leading coefficient problem. This equivalence makes no independence claim about the input conjectures.

## 6. What Poisson summation actually compares

**PROVED, finite and infinite identities.** Work on one component. Write $`f_q`$ for the indicator of the unit multiples of projective points modulo $`q=p^e`$, extended by zero to all vectors, in particular at zero. Let $`r_j(z)`$ count projective points over $`\mathbb Z/p^j`$ annihilated by the linear form $`z`$ modulo $`p^j`$. With positive sign in the unnormalized finite transform,
```math
F_q(z)=\sum_{v\bmod q} f_q(v)e^{2\pi i v\cdot z/q}
 =\begin{cases}
 p r_1(z)-n_p,& e=1,\\
 p^e(r_e(z)-r_{e-1}(z)),& e\ge2 .
 \end{cases}                                                   \tag{F}
```
Indeed summing over units gives $`p^e\mathbf1_{p^e\mid v\cdot z}-p^{e-1}\mathbf1_{p^{e-1}\mid v\cdot z}`$ per projective representative. The second term uses all $`n_p`$ points for $`e=1`$ and $`p`$ lifts per lower point otherwise. The *unitary* transform has the extra factor $`q^{-m/2}`$. Including the zero vertex would add one to the unnormalized prime formula. CRT gives $`F_M=\prod F_{p^{e_p}}`$ since the local twists by units have no effect. In particular $`F_M(0)=A_M`$.

For Schwartz $`\Phi`$ use negative sign in its Euclidean Fourier transform. Poisson on each residue lattice gives the exact equality
```math
\sum_{v\in\mathbb Z^m} f_M(v)\Phi(v/Y)
  = (Y/M)^m\sum_{z\in\mathbb Z^m}F_M(z)\widehat\Phi(Yz/M).
                                                               \tag{G}
```
For compactly supported $`\Phi`$ in the ball of radius $`C`$, insert global primitivity by summing both sides at $`Y/k`$ with weights $`\mu(k)`$ for $`1\le k\le CY,\ (k,M)=1`$. This uses invariance under scalar units and $`f_M(0)=0`$ for $`M>1`$. For even weights divide by two for signs. At $`Y=\sqrt M`$ the Gaussian $`\exp(-\pi\|x\|^2)`$ gives the same scale on both sides before Möbius inversion. At the secant radius the first dual length is $`\sqrt M e^{-w}`$. At $`Y=M^{1-1/k}e^w`$ it is $`M^{1/k}e^{-w}`$. At $`Y=M^2`$ it is $`M^{-1}`$.

This gives a relation of **vector sums** to signed hyperplane counts. It does not carry the minimum on a line or the operation of counting the line once. Even locally $`F_p`$ cannot be a scalar multiple of $`f_p`$, by their values at zero. The large-ball zero frequency in (G) can be subtracted exactly at any length, leaving the displayed nonzero-frequency sum. The self-dual identity has no term that extracts $`W_l`$ alone.

**PROVED, a sufficient range for the primitive density law.** For fixed data and every fixed $`\eta>0`$, uniformly for
```math
Y\ \ge\ M^{1-1/m+\eta},\qquad
 \mathcal N_t(Y)=(1+o(1))\mathcal V_t(Y) .                     \tag{H}
```
This improves the $`M^2`$ radius needed in (E) without comparing the two constants.

First, for an integer vector $`z`$ put $`g_M(z)=\gcd(M,z_1,\ldots,z_m)`$. At good primes of exponent one a nonzero hyperplane contains at most $`m`$ points of the nondegenerate curve, counting even geometric multiplicities. The exceptional case $`z=0\bmod p`$ costs $`n_p`$. The product of the powers with $`e_p>1`$ is at most $`\exp(t\pi(\sqrt X))=M^{o(1)}`$, so their contribution can be bounded trivially. Together with $`O_m(1)^{\pi(X)}=M^{o(1)}`$ this gives
```math
|F_M(z)|\le M^{1+o(1)}g_M(z),\qquad
 \#\{\bar u\text{ allowed projective residue}: z\cdot\bar u=0\bmod M\}
       \le M^{o(1)}g_M(z).                                    \tag{I}
```
For every $`H\ge1`$,
```math
\sum_{0<\|z\|\le H}g_M(z)
 \le\sum_{\substack{d'\mid M\\d'\le H}}d'\,O_m((H/d')^m)
 \ll_m H^m
```
by the convergent sum of $`(d')^{1-m}`$. Dyadic summation in (G) now bounds all nonzero frequencies in absolute value by $`O_\Phi(M^{1+o(1)})`$. Indeed the weighted gcd sum is $`O_\Phi((M/Y)^m)`$ by rapid decay, also when $`M/Y<1`$. The zero frequency has size $`Y^m M^{2-m+o(1)}\int\Phi`$, so the error saves a power throughout (H) for any fixed nonnegative test of positive integral.

For an upper bound on the primitive count, drop global primitivity except at primes dividing $`M`$ and at the fixed bad primes. Use finite inclusion-exclusion over the bad primes in (G). This leaves the zero frequency multiplied by $`\prod_{p\mid N_E}(1-p^{-m})`$, with the same error estimate. The omitted Euler product over good primes $`p>X`$ tends to one. Approximating the ball from above by fixed smooth tests with integrals tending to $`v_m`$ gives the required upper limit.

For the matching lower bound use the lattices
```math
\Lambda_{\bar u}=M\mathbb Z^m+\mathbb Z\bar u,\qquad
 \det\Lambda_{\bar u}=M^{m-1},\qquad
 \Lambda_{\bar u}^*=\{z/M:z\cdot\bar u=0\bmod M\},
 \quad z\in\mathbb Z^m .
```
A representative of $`\bar u`$ generates a cyclic summand of order $`M`$. Each globally primitive vector in this lattice has unit scalar at every $`p\mid M`$, hence belongs to exactly one such lattice in the component. Choose $`0<\delta<1/m`$ with $`(m-1)^2\delta<\eta`$. By (I) the number of $`\bar u`$ admitting a nonzero orthogonal $`z`$ modulo $`M`$ of norm at most $`M^{1/m-\delta}`$ is at most $`M^{1-m\delta+o(1)}=o(G_M)`$. In every other lattice, for successive Euclidean minima $`\lambda_i`$,
```math
\lambda_m\ll_m M^{1-1/m+\delta},\qquad
 \lambda_1\gg_m M^{1-1/m-(m-1)\delta}.
```
For the first bound, $`\lambda_i(\Lambda)\lambda_{m+1-i}(\Lambda^*)\ge1`$ by integral pairing and dimensions. The product of these inequalities has bounded left side by Minkowski's second theorem on the two lattices. Apply the resulting upper bound to $`i=m`$. For the second use the determinant and the first bound.

Here are details ensuring that sieving for primitivity is uniform on those lattices. For a full lattice $`\Gamma`$ with first minimum $`a`$, the nonzero ball count at radius $`Z`$ differs from $`v_m Z^m/\det\Gamma`$ by $`O_m((Z/a)^{m-1})`$. For $`Z<a`$ bound the volume term using $`\det\Gamma\gg_m a^m`$. Between first and last minimum the points lie in dimension at most $`m-1`$, where packing suffices, and $`\det\Gamma\gg_m a^{m-1}\lambda_m(\Gamma)`$ bounds the volume. Above the last minimum use Voronoi cells, of radius $`O_m(\lambda_m(\Gamma))`$ by rounding in a sublattice spanned by independent short vectors. The resulting boundary shell has volume $`O_m(Z^{m-1}\lambda_m(\Gamma))`$. Omitting zero costs at most one in this range.

For $`d'\mid\operatorname{rad}M`$, $`\Lambda\cap d'\mathbb Z^m`$ has index $`d'`$ in $`\Lambda`$, because the coefficient along $`\bar u`$ must vanish modulo $`d'`$. Its first minimum is at least $`\lambda_1`$. For the coprime part $`k`$ of a common divisor, multiplication by $`k`$ is invertible on residues modulo $`M`$. Apply the nonzero ball estimate to that sublattice at $`Z=Y/k`$, summing with $`\mu(d')\mu(k)`$ for all such $`d'`$ and all $`k\ge1,\ (k,M)=1`$. The main and error sums converge absolutely since $`m>2`$. The primitive count per lattice before identifying signs is
```math
\frac{v_m Y^m}{M^{m-1}}
 \prod_{p\mid M}(1-1/p)\prod_{p\nmid M}(1-p^{-m})
 \ +\ O_m\!\left(2^{\pi(X)}(Y/\lambda_1)^{m-1}\right).
```
The relative error is $`O_m(M^{1-1/m+(m-1)^2\delta+o(1)}/Y)=o(1)`$. Summing over just the $`G_M(1-o(1))`$ good lattices supplies the full lower limit since $`G_M\prod_{p\mid M}(1-1/p)=A_M/M`$. This proves (H) for primitive vectors, including the factor for signs and all components.

## 7. Counting vectors on the lines and locating the obstruction

**PROVED, scarcity of occupied residues at the first layer.** Write $`n=\#\{p:p\mid M\}\sim X/t`$, and use natural logs. Let $`B_t`$ count the primitive external vectors up to sign at $`Y=\sqrt M e^w`$, and $`J_t`$ the number of different projective CRT classes they occupy. Then
```math
\log J_t\sim\log B_t\sim n\log 2,\qquad
 G_M=\exp((1+o(1))X).                                         \tag{J}
```
In particular the distribution on projective residues has total variation distance at least $`1-J_t/G_M=1-o(1)`$ from uniform even on the trivial component. The number of distinct lines in (3) is much smaller still.

For the lower bound fix a rational pair. Split $`M=A D`$ into whole prime powers in as many ways as possible with $`\log A=\tfrac12\log M+O(1)`$. Reserve $`\lceil X^{2/3}\rceil`$ pairs of large primes as in §2. Assign each unreserved power independently to one side with equal probability. The variance of the log weight is at most $`nt^2/4`$, which is $`o(X^{4/3})`$. With probability $`1-o(1)`$ the deviation from its mean is smaller than half the total available swap range (at least $`\lceil X^{2/3}\rceil\log 2`$ for the full range). The midpoint of the reserved choices completes the mean to $`(\log M)/2`$. Swapping successively from the lower choice therefore completes each such assignment within $`\log4`$. There are at least $`2^{n-o(n)}`$ distinct completions. The vector $`A u+D v`$ is primitive at all primes dividing $`M`$, reduces projectively to one endpoint at each full prime power and has norm $`O_{u,v}(\sqrt M)`$. Divide away any remaining content. The endpoint reductions are distinct at all but a fixed finite set of primes, so at most a bounded number of assignments give the same projective residue. This proves the lower bound for $`J_t`$.

For the upper bound (A) gives boxes of side bounds $`B_1=Y V/L_{uv}`$, $`B_2=Y U/L_{uv}`$. Cover $`M\mid ab'`$ by assignments $`d_1d_2=M,\ d_1\mid a,\ d_2\mid b'`$. Each costs at most $`4B_1 B_2/M`$ by nonzero coordinates. By the height identity,
```math
B_1 B_2/Y^2=UV/L_{uv}^2=\exp(-q+O(1)).
```
The sum over all rational pairs converges by positive definiteness. Also $`\log\tau(M)=n\log2+o(n)`$ since $`e_p>1`$ only at $`p\le\sqrt X`$, each contributing $`O(\log(2+t))`$. Section 1 classifies every external vector in this ball. Thus $`J_t\le B_t\ll \tau(M)e^{2w}`$, proving (J). Curve points add at most $`O((1+\log M)^{r/2})`$ vectors by height comparison and lattice counting.

**PROVED, a second asymptotic for the same secants.** At larger radii one can count **all** primitive external vectors on rational secants, with their multiplicities along each line. Write $`\mathcal S_t(Y)`$ for this count up to sign on the trivial component. Put
```math
D(t)=\prod_{p\mid M}(1-1/p),\quad
 C_{\rm lines}=\sum_{\{P,Q\},\ P\ne Q}\frac{g_{\rm good}}{L_{uv}},
 \quad C_{\rm bad}=\prod_{p\mid N_E}(1-p^{-2}).
```
Here $`g_{\rm good}`$ uses all good primes, independent of $`t`$, and the sum is over unordered rational pairs. It is positive and converges since $`g_{\rm good}/L_{uv}\le UV/L_{uv}^2`$ by the definition of $`L_{uv}`$. For every fixed $`\eta>0`$, uniformly for $`Y\ge M^{1/2+\eta}`$,
```math
\boxed{\displaystyle
 \mathcal S_t(Y)\sim
 \frac{\pi}{2}\frac{Y^2}{M}\,2^n D(t) C_{\rm bad}\, C_{\rm lines}.}       \tag{K}
```
The same formula for any fixed nonempty subset of the lines uses its own subsum. The proof uses neither elliptic RH nor any height zeta continuation.

*One fixed line.* Eventually $`e_p>2s`$ for every good $`p`$ dividing $`g`$, all included. In the notation $`y=A u+D v`$ of §2, a negative valuation at $`p\mid M`$ forces equal negative valuations of $`A,D`$ by integrality and primitivity of $`u,v`$. This contradicts $`v_p(AD)\ge e_p-2s>0`$. Hence at each such prime one coefficient is a unit and the other divisible by $`p^{e_p-2s}`$. Conversely this suffices locally. At good primes outside $`M`$ neither coefficient can have a denominator for this fixed pair and large $`t`$. Accordingly the vector has the unique description up to signs
```math
y=\frac{A_0 b_1 u+D_0 b_2 v}{g_{\rm bad}},\qquad
 A_0D_0=M/g_{\rm good}^2,\quad (A_0,D_0)=1,\quad
 (b_1,D_0)=(b_2,A_0)=1 .
```
Here $`A_0,D_0>0`$ and $`b_1,b_2`$ are nonzero integers, with integrality and primitivity still to be imposed away from $`M`$. There are $`2^n`$ ordered assignments. The coefficient ellipse in $`b_1,b_2`$ has area
```math
\frac{\pi Y^2 g_{\rm bad}^2}{A_0 D_0\|u\wedge v\|}.
```
The local conditions at bad primes have joint density $`C_{\rm bad}/g_{\rm bad}`$. Indeed the map with columns $`A_0u,D_0v`$ has elementary divisors $`1,p^s`$ up to units there. After division by the local part $`p^s`$ of $`g_{\rm bad}`$, integrality imposes one divisibility by $`p^s`$ and the resulting two independent coordinates must not both vanish modulo $`p`$. These are conditions modulo a fixed integer depending only on the endpoints and bad primes, with the same density for every assignment.

For precise error control put $`\eta'=\min(\eta/4,1/8)`$. Except for a fraction $`O_\eta(t/\log M)=o(D(t))`$ of assignments, both $`A_0g_{\rm good},D_0g_{\rm good}`$ lie between $`M^{1/2-\eta'}`$ and $`M^{1/2+\eta'}`$. This follows by the log variance bound $`nt^2/4`$ and Chebyshev, using $`D(t)\asymp_E 1/t`$ by classical Mertens. Each exceptional assignment costs $`O_{u,v}(Y^2/M)`$ by the enclosing coefficient box and nonzero coordinates. For the others set $`T_1=Y/A_0,\ T_2=Y/D_0`$, both at least $`M^{\eta-\eta'}`$. The ellipse is in a box of sides $`O_{u,v}(T_i)`$, with perimeter $`O_{u,v}(T_1+T_2)`$. Inclusion-exclusion for the two coprimalities at $`M`$ and the fixed bad congruences gives its area times $`D(t)C_{\rm bad}/g_{\rm bad}`$, with error $`O_{u,v}(2^n(T_1+T_2+1))=o(D(t)T_1T_2)`$. To see this, for each congruence rectangle scale each coordinate by the reciprocal of its step and translate. The unit-square boundary bound for the scaled convex ellipse is at most the displayed perimeter bound plus a constant. The axes cost $`O_{u,v}(T_1+T_2+1)`$. At remaining primes $`p>X`$, nonprimitivity requires $`p\mid b_1,b_2`$, since the two columns are independent there. The cost off the axes is $`O_{u,v}(T_1T_2\sum_{p>X}p^{-2})=o(D(t)T_1T_2)`$. Multiplying out and dividing by two for signs proves (K) for the fixed pair.

*Uniform summation.* Here is a domination argument so a varying pair with large coincidence depths causes no extra main term. In (A) assign $`d_1 d_2=M`$ as above. At $`p\nmid g`$ only the two extreme allocations are needed since $`\min(v_p(a),v_p(b'))=0`$. For $`p\mid g,\ e_p>2s`$, the argument for the fixed line gives the two choices $`(s,e_p-s)`$ and its reverse. For $`e_p\le2s`$ allow all $`e_p+1\le 2p^s`$ allocations. Thus there are at most $`2^n g`$ choices. Under the uniform measure on these candidate assignments, $`\log d_1`$ has mean $`(\log M)/2`$ by symmetry and variance at most $`nt^2/4`$ by independence. Again the fraction outside the balanced range is $`o(D(t))`$ uniformly.

For $`H(P)+H(Q)\le t`$, in the balanced range both $`B_i/d_i`$ are at least $`M^{\eta-\eta'}\exp(-O(t))`$ by the height bounds. At every $`p\mid M,\ p\nmid g`$, the unassigned coordinate must be a unit. Inclusion-exclusion in this box therefore bounds the number per assignment by
```math
O\left(\frac{B_1B_2}{M}\prod_{\substack{p\mid M\\p\nmid g}}(1-1/p)\right)
 \ll \frac{B_1B_2}{M}D(t)g .
```
Indeed the summed error in the two rescaled side lengths is $`O(2^n(1+B_1/d_1+B_2/d_2))`$, negligible even relative to $`D(t)B_1 B_2/M`$. The exceptional assignments use the crude box bound. The total per line, normalized by $`2^n D(t)Y^2/M`$, is consequently $`O(g^2 e^{-q})`$. This is summable since $`\log g\le H(P-Q)/2+O(1)\le H(P)+H(Q)+O(1)`$ and $`q\ge4(H(P)+H(Q))`$ for $`m\ge12`$. For larger heights the crude bound gives $`O(g e^{-q}/D(t))`$ in this normalization. Its sum over $`H(P)+H(Q)>t`$ tends to zero by exponential decay and polynomial growth of the point lattice. Dominated convergence proves (K), since distinct secants share no external vector by independence of length at most four.

**PROVED, implication for the suggested density scale.** Formula (K) holds with the same leading constant even if we count only vectors on lines detected at $`w=t^{3/4}`$. Every fixed line is eventually detected by (4), so the fixed-line lower limits exhaust the convergent sum and (K) bounds it above. Denote this restricted count by $`\mathcal S_t^*(Y)`$. Set
```math
K_m=\frac{\pi C_{\rm lines}}{v_m}
           \prod_{p\mid N_E}\frac{1-p^{-2}}{1-p^{-m}} .
```
Dividing (K) by the volume term in §5 gives
```math
\frac{\mathcal S_t^*(Y)}{\mathcal V_t(Y)}
 \sim \frac{K_m b_0}{U_l(t)}\,
       \frac{2^n M^{m-3}}{Y^{m-2}},
 \qquad Y\ge M^{1/2+\eta}.                                    \tag{L}
```
Indeed $`\zeta(m)\prod_{p\mid M}(1-p^{-m})\to\prod_{p\mid N_E}(1-p^{-m})^{-1}`$, and $`D(t)`$ cancels. Hasse alone gives $`\log U_l(t)=o(n)`$ at fixed $`l`$. Thus the count of this subset already exceeds the proposed volume by a factor tending to infinity whenever, for fixed $`\eta,\delta>0`$,
```math
M^{1/2+\eta}\le Y\le
 M^{1-1/(m-2)}\exp\!\left((\log 2/(m-2)-\delta)n\right).
```
This conclusion also holds for just one fixed rational secant, replacing the positive constant in (L) by its single summand.

**WRONG if interpreted as a density assertion.** The exponent $`1-2/m`$ makes the volume $`M^{o(1)}`$. A single line then gives $`M^{1-4/m+o(1)}`$ vectors. More generally, at $`Y=M^{1-1/k}e^w`$ for $`3\le k\le m/2,\ w=o(t)`$, the volume exponent is $`2-m/k`$ and the line exponent is $`1-2/k`$, larger by $`(m-2)/k-1>0`$. For $`k=2`$, (J) applies with $`w\to\infty`$ and the volume tends to zero. None of these radii gives the raw primitive relative law. This does not contradict (8).

**PROVED, a way of stating the comparison at a single intermediate radius.** Replace $`C_{\rm lines}`$ inside $`K_m`$ by its finite sum over the detected lines, writing the result $`K_m^*(t)\to K_m>0`$. This can use recovered endpoints alone. Define the length
```math
Y_*(t)=
 \left(\frac{K_m^*(t)b_0\,2^n M^{m-3}}{\sqrt2\,W_l(t)}\right)^{1/(m-2)} .
```
It is $`M^{1-1/(m-2)+o(1)}`$ and satisfies the hypothesis of (K). Using (L) gives the exact asymptotic reduction
```math
\frac{\mathcal S_t^*(Y_*(t))}{\mathcal V_t(Y_*(t))}
    =(1+o(1))\,\frac{\sqrt2\,W_l(t)}{U_l(t)} .                   \tag{M}
```
The volume here can itself be measured by $`(Y_*/M^2)^m\mathcal N_t(M^2)`$ with relative error $`o(1)`$. No conjecture enters (M).

**CONDITIONAL, meaning of (M).** By (D) its unit-interval average tends to $`M_E/h_l`$. A double limit of one along factorials is precisely outcome (b) again. This is a comparison between the count contributed by previously detected lines and an extrapolation of the large-ball main term. Equating them would require an additional argument. In particular one cannot replace that extrapolation by an assertion of raw density at $`Y_*`$ and infer equality for the subset. **OPEN** in this audit is the transition for the total primitive count between the failure range in (L) and the sufficient range in (H). Determining such a transition alone is not (E).

## 8. The proposed tower of higher secants

**PROVED, scope of the rank argument.** At $`Y=M^{1-1/k}e^w`$ the $`(k+1)`$-minors of the multiplication matrix, when present, are divisible by $`M^k`$ and bounded after fixed clearing by $`O(M^{k-1/k}e^{(k+1)w})`$. Thus the rank is at most $`k`$. For exact rank $`k\le l-2`$, §1 still recovers a unique length-$`k`$ support, because the kernel contains a pencil after removal of its fixed divisor. The $`k`$-column Plücker vector is divisible by $`M^{k-1}`$, so has height at most $`kw+O(1)`$ after projectivization. The argument on $`\operatorname{Sym}^k X_a`$ works since the residual bundle has degree $`l-k\ge2`$. In particular every geometric point of the support has height $`O(w+1)`$, giving $`O((1+w)^{kr/2})`$ possible supports consisting of $`k`$ rational points. The minor bound also explains the advertised scale for exact rank, since at least one $`k`$-minor must be nonzero.

Conversely for $`k\le l-2`$, every set of $`k`$ distinct rational endpoints in the trivial component with all $`H(P_i)\le c w`$, for sufficiently small fixed $`c>0`$, occurs in an exact rank-$`k`$ vector. Split $`M=\prod_{i=1}^k F_i`$ into whole powers with $`\log F_i=(\log M)/k+O(1)`$. Reserve disjoint pairs as in §2 for the first $`k-1`$ factors, with the other member of each pair destined for the last. Fill successively from unreserved powers to within $`t`$ and adjust by the reserved swaps. At each step at least one last share of order $`(\log M)/k`$ remains, so the $`O_k(t^3)`$ reserved weights do not obstruct filling. Then $`\sum_i(M/F_i)u_i`$ reduces to a single unit multiple at every prime power, has all coefficients nonzero and has length $`O(M^{1-1/k}\exp(mc w/2))`$. Remove content away from $`M`$. Independence in both smaller embeddings gives rank $`k`$. The distinct rational supports therefore contribute order $`w^{kr/2}`$ for positive rank in this range.

**WRONG, a tower consisting only or asymptotically only of rational tuples.** Here is a fixed-field counterexample already for $`k=5,\ l=7,\ m=21`$. I use the trace idea of §8 of [`trisecants.md`](trisecants.md) with a fixed principal ideal domain, and give a separate count using ranks. It needs no uniformity in number fields.

Use $`E:y^2=x^3-25x`$ and $`K=\mathbb Q(i)`$. Its bad primes are 2 and 5 (the Weierstrass discriminant $`10^6`$ has valuations 6 and 6 there, both below 12). It has positive rank since $`(-4,6)`$ doubles to a point with $`x=1681/144`$, excluding torsion by Nagell–Lutz. Over $`K`$ there is the automorphism $`\iota(x,y)=(-x,iy)`$ with $`\overline\iota=-\iota`$. For a concrete support take the three points $`O,(0,0),(-4,6)`$ and $`Q=(4,6i),\bar Q`$. More generally choose three distinct rational points and a conjugate **nonrational** pair in $`E(K)`$, all of height $`\le c w`$. Use the monomial embedding by $`21O`$ and primitive columns $`u_1,u_2,u_3`$ over $`\mathbb Z`$ and $`u_Q`$ over $`\mathbb Z[i]`$. The last exists by principality, and is primitive at every finite prime of $`K`$. Its logarithmic Euclidean norm equals $`(m/2)H(Q)+O(1)`$ by the height comparison over $`K`$, because the two complex embeddings have equal norms and there is no finite contribution. The same estimate holds on the rational columns.

Split good primes $`p\equiv1\bmod4`$ carry $`(1/2+o(1))\log M`$ of the log weight by the prime number theorem in fixed progressions. Choose some of their full powers of product $`L`$ with $`\log L=(2/5)\log M+O(1)`$. The spare positive proportion permits the same filling and swapping as in §2 with split primes in the two intervals. For each chosen prime take one Gaussian prime above it to its full exponent. Their product $`\xi`$ has norm $`L`$, and $`\beta=M/\xi`$ is integral with $`|\beta|\asymp M^{4/5}`$. Partition all remaining powers into three factors $`F_j`$ with log weights $`(\log M)/5+O(1)`$, using disjoint reserves of inert primes in the two intervals. Form
```math
y=\operatorname{Tr}_{K/\mathbb Q}(\beta u_Q)
                   +\sum_{j=1}^3 (M/F_j)u_j .                  \tag{N}
```
At an unchosen prime power the trace vanishes and just the assigned rational column survives, with a unit coefficient. At a chosen split prime the two local components of $`\beta`$ are a unit and a multiple of the full power. Thus the trace reduces to a unit times one local endpoint column, and the rational terms vanish. This proves (1) at every required prime power and primitivity there. Remove content away from $`M`$. The length is at most $`O(M^{4/5}e^{mcw/2})`$, within the requested ball for $`0<c<2/m`$ and large $`t`$. Each of the five geometric coefficients is nonzero. Evaluation at five distinct points in degrees 7 and 14 has rank five by Riemann–Roch. Thus (N) has exact rank five and the recovered support is unique. It cannot come from a rational five-tuple.

In fact there are $`\gg w^r`$ such nonrational conjugate pairs in that height range. Let $`Q=P+\iota(S)`$ with $`P,S`$ in a torsion-free subgroup of full rank in $`E(\mathbb Q)`$, $`S\ne O`$, each of height at most $`cw/4`$. The sum and difference with its conjugate give $`2P,2\iota(S)`$, so these choices are injective before identifying conjugates, and $`Q`$ is nonrational. The parallelogram law bounds $`H(Q)\le cw`$. Ordinary lattice counting gives the claimed order from below. For each pair there are $`\gg w^{3r/2}`$ choices of the three distinct rational endpoints. Different supports give different spans, since the union of two length-five supports has length at most ten and imposes independent conditions in degree 21. Hence at least $`\gg w^{5r/2}`$ different nonsplit spans occur, already matching the **order** of all the rational ones from above. This refutes a negligible-exception assertion as well. No claim about an exact constant for all nonsplit spans is needed.

**PROVED, boundary limitations.** The original $`l`$-by-$`2l`$ matrix has no $`(k+1)`$-minors when $`k\ge l`$, and the pencil argument requires $`k\le l-2`$. Even independent of that choice, uniqueness of geometric supports at $`2k=m`$ is no general fact. For even $`m`$ choose $`m`$ distinct rational points in opposite pairs on the trivial curve. Their sum is $`O`$, so their divisor is a hyperplane section in $`|mO|`$. Every $`m-1`$ impose independent conditions. There is one linear dependence with all coefficients nonzero. Splitting it into two halves gives a common point of the two spans with all coefficients on each half nonzero. This example is about geometric recovery only. It does not assert acceptance of that common point for growing $`M`$.

**OPEN, scope of possible identities.** Equations (F)–(G) give the exact linear Fourier identities. Equations (J) and (L) quantify why a uniform projective distribution of the first layer, or a relative raw volume law at any of the proposed layer radii, cannot supply (E). The fifth layer also contains other factorization types in positive quantity. No general impossibility theorem about other identities follows. A specific next target would be to separate the contribution (K) inside the nonzero frequencies of (G) and estimate the remaining primitive count near $`Y_*`$. That would test the transition without assuming that a raw count equals its volume there. It would still require an independent argument for the value in (M).

## 9. Extra check on the multiplicities and final verdicts

**PROVED finite counts, numerical check on (K).** For both curves of §4, take the single line $`O,(0,0)`$. Its endpoint columns are coordinate vectors, so $`L_{uv}=g_{\rm good}=1`$. By (A) the exact signed-quotient external count is
```math
2\sum_{\substack{1\le a<Y\\ \gcd(a,s_a)=1}}
    \ \sum_{1\le j\le \lfloor\sqrt{Y^2-a^2}/s_a\rfloor}
                     \mathbf1_{(a,j)=1},
 \qquad s_a=M/\gcd(M,a).
```
The factor two keeps both signs of the second coordinate after fixing the first positive. I evaluated this by integer square root and gcd loops. For comparison I used the single-line main term in (K), both retaining the finite primitive correction $`\prod_{p\nmid M}(1-p^{-2})=\zeta(2)^{-1}\prod_{p\mid M}(1-p^{-2})^{-1}`$ in place of $`C_{\rm bad}`$ and using $`C_{\rm bad}=1-37^{-2}`$ directly for 37a1. Both versions are asymptotically equivalent. The finite correction is identical on the two curves here.

| $`X`$ | $`M`$ | $`Y`$ | Exact on either curve | Finite correction prediction | (K) on 37a1 |
|---:|---:|---:|---:|---:|---:|
| 7 | 420 | 4,200 | 233,248 | 233,957.77 | 241,098.08 |
| 9 | 2,520 | 25,200 | 1,397,868 | 1,403,746.60 | 1,446,588.45 |
| 11 | 27,720 | 277,200 | 28,244,632 | 28,308,889.73 | 28,931,768.94 |
| 13 | 360,360 | 720,720 | 27,074,532 | 27,338,299.22 | 27,774,498.18 |

**Verdicts for [`secants.md`](secants.md).**

| Proposed statement | Verdict | Scope |
|---|---|---|
| §1, (1)–(2) and the assertion before (3) | PROVED | Positive rank, $`l\ge4`$, fixed models, eventual range only |
| §2, rank and degree-two recovery | PROVED | The decisive divisibility is $`M^2`$ on order-three minors |
| §3, rationality and distinctness | PROVED | Local support, small inert prime by CRT, then the radical wedge bound |
| §4, (4) | PROVED | Lower bound unrestricted, upper for heights $`O(w)`$ |
| §4, (5)–(6) | PROVED | Also (A) for all coincidence depths |
| §5, (7) and (3) | PROVED | Successive limits in the translation argument, distinct unordered lines |
| §6, (8)–(9) | PROVED | Unconditional with the fixed data above |
| §6, (10) | CONDITIONAL | Elliptic RH and rank equality as named in §5 |
| Value zero after the factorial limit in (10), equivalently (E) | OPEN | Outcome (b) given the two preceding inputs and finiteness of Sha |
| Raw density already at $`M^{1-2/m}`$, or a general tower of rational tuples up to $`m/2`$ | WRONG | The proof in the note uses neither extrapolation |
