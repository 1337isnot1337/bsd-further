# Check of the two divisor counts

**Outcome (b). CONDITIONAL equivalence.** The two proposed comparisons, with the orders of limits specified below, are each equivalent to strong BSD under the three named December inputs. The comparison itself remains **OPEN**. The ordinary lattice counting and local Fourier calculations are valid without those inputs. They evaluate each side separately. They do not identify the two leading coefficients.

The line numbers refer to the versions audited on December 19, 2026. Files are identified by absolute paths and abbreviated SHA-256 checksums.

* D is [`divisor-count.md`](divisor-count.md) (e71749d2f4170a26).
* M is [`marked.md`](marked.md) (4f9ed8f179158d7f).
* Q is the supporting quadratic estimate in [`quartic.md`](quartic.md) (3b96d3b531ea6a15), §§1–4.
* The symplectic Fourier assertion appears in [`dual-series.md`](dual-series.md) (bbf4b5482b5f1f33), lines 10–21. M itself uses Euclidean Poisson summation on the free point lattice.

PROVED means re-derived below with classical theorems as indicated. CONDITIONAL identifies reliance on unrefereed manuscripts. The numerical checks are supporting evidence only. All curves are over $`\mathbb Q`$. Put $`H=\lim 4^{-j}h_x(2^jP)`$, $`R=\mathrm{Reg}_E`$ for its Gram determinant, $`r=\operatorname{rank} E(\mathbb Q)`$, $`d=\#E(\mathbb Q)_{\rm tors}`$, $`h_j=\#\mathrm{Ш}(E)[j]`$, $`b=\Omega_E\prod c_p`$, $`V_S=b\prod_{p\in S}n_p/p`$ with $`S`$ containing all bad primes. The real integral includes every component.

### Verdict index

| Statement | Verdict | Scope |
|---|---|---|
| D (1) | PROVED | Fixed data, counting limit before exhaustion |
| D (2), (3) | PROVED | Exact sequence and order discriminant |
| D (4), (5) | PROVED | Local differential and split integral with all orderings |
| D (6), (7) | PROVED | Primitive local vectors and global density |
| D (8) | PROVED | Separated rational summand, residual order only |
| D (9) | CONDITIONAL | December rank, elliptic RH and finiteness |
| M (1) | PROVED | Fixed-level assertion, stronger normalized version in (C) |
| M (2) | PROVED | Character order, including good reduction at 2 |
| M (3), (4) | PROVED | Positive rank, even level, bounds in (D) |
| M (5) and §5 | CONDITIONAL | Same December inputs for the limiting value and supremum |
| Finite symplectic transform | PROVED | Counts of all section roots, including the zero section |
| D and M target equalities | OPEN | Inequalities (F) and (H), both equivalent under those inputs |

## 1. Verdicts on D, equations (1)–(7)

**PROVED, D §1 local volume.** At a good prime each residue disk has measure $`1/p`$ for a minimal differential. At a bad prime the smooth identity component has $`p-a_p`$ rational residue points (split, nonsplit or additive). There are $`c_p=[E(\mathbb Q_p):E_0(\mathbb Q_p)]`$ translates. The corresponding measures on the torsor agree by local translation. This uses local solubility, with no choice of rational point on the global curve.

**PROVED, D (2)–(3).** For a line bundle of degree $`m>0`$ on a genus-one curve, Riemann–Roch gives $`h^0=m`$ and $`h^1=0`$. Off $`S`$, closure of a divisor gives an invertible sheaf on the regular smooth model. Two extensions with the same generic identification differ by a vertical divisor, a multiple of the unique special fibre. The section lattices glue over the principal ring $`\mathbb Z[1/S]`$ after fixing the spread outside a finite set. A primitive section is nonzero on the special fibre by base change. Its divisor is a relative effective Cartier divisor, finite flat of degree $`m`$ by properness, fibrewise dimension zero and fibrewise regularity. Flatness identifies it with the schematic closure. Apply cohomology to $`L^{-1}\to\mathcal O_C\to\mathcal O_D`$ and relative Serre duality with the given $`\omega`$, a generator on the good model. This gives the exact sequence D (2) over the field and integrally off $`S`$, since the final arrow is evaluation at the section and is surjective.

The connecting map on the quotient by constants scales by $`a^{-1}`$ under $`s\mapsto as`$, and a final lift of 1 by another $`a^{-1}`$. Hence the determinant identification scales by $`a^{-m}`$. The trace discriminant on the inverse image of a fixed dual volume scales by $`a^{2m}`$. The universal zero scheme over the punctured section space is finite flat by the same argument. Thus this discriminant is regular there and extends to a polynomial because $`m\ge2`$ and affine space is normal. A primitive integral determinant maps to a unit times the fixed volume at each good $`p\notin S`$. This gives the discriminant of the actual order, and the product formula for this rational number gives D (3). Replacing the order by its normalization would divide out the square of its index.

**PROVED, D (4)–(5).** In the chart $`s=e_m+\sum_{j<m}t_je_j`$, let $`\epsilon_i`$ be the first $`m-1`$ idempotents of the split algebra. The evaluation matrix for $`1,\epsilon_1,\ldots,\epsilon_{m-1}`$ has determinant $`\pm1`$, so its trace discriminant is one. In the determinant identification use the last lift $`e_m^\vee`$. The remaining matrix is, up to sign, $`J_{ij}=e_j(x_i)(\omega/ds)(x_i)`$, by the simple-pole residue formula for the connecting map. Differentiation at a simple root gives $`\omega(dx_i)=-\sum_j J_{ij}dt_j`$, in the sense of pulled-back differentials. Thus $`\mathcal D(s)(\det J)^2=1`$. This proves the claimed density including at residue characteristic dividing $`m!`$, since the change of variables is in characteristic zero. In a different chart the projective coordinate Jacobian has power $`m`$, canceled by homogeneity of the square root.

Fixing the divisor class determines the last point uniquely from the first $`m-1`$, by the isomorphism $`C\to\operatorname{Pic}^1(C)`$. The forbidden coincidences have measure zero, including $`x_i=x_m`$ where fixing the other variables gives a finite fibre of multiplication by two. The covering has $`m!`$ actual orderings on the split distinct locus. One divides the real-valued integral by the integer $`m!`$ at **each** place. Exhaustion gives $`I_v=\mu_v(C)^{m-1}/m!`$ by monotone convergence. This proves integrability of the local cusp.

**PROVED, D (6)–(7).** For fixed compact restrictions the angular discriminant on the permitted part of the real unit sphere is bounded away from zero. The cone cut by $`|\mathcal D|^{1/2}\le1`$ is bounded and Jordan measurable. Writing $`s=a(t,1)`$ gives the scalar integral
$`\int_{|a|\le|\mathcal D(t,1)|^{-1/(2m)}}|a|^{m-1}da=2|\mathcal D(t,1)|^{-1/2}/m`$.
At $`p\in S`$ partition by the first maximal coordinate and use it as $`a`$. Primitivity says $`|a|_p=1`$, giving $`1-p^{-1}`$ and D (6). Only finitely many valuations occur on each compact primitive region. For each valuation tuple the real volume scales by $`B\prod_{p\in S}|\mathcal D|_p^{-1/2}`$. Boundary-zero conditions are bracketed by finite congruence conditions, to which Chinese remaindering and ordinary Riemann sums apply. For a nonzero vector in a box of size $`C B^{1/m}`$, a common prime divisor is at most that size. The contribution of such primes $`>Y`$ is $`O_C(B\sum_{p>Y}p^{-m})`$ by counting multiples in the box. Consequently primitivity outside $`S`$ contributes $`\zeta(m)^{-1}\prod_{p\in S}(1-p^{-m})^{-1}`$. Dividing by two for the sign gives D (7).

**PROVED, D (1), with exactly the stated iterated limits.** At an extra good prime $`q`$, nonzero projective reductions are uniform by the same count and independent over any fixed list of such primes. For $`F`$ the $`q`$-power Frobenius, the nonzero endomorphism $`T_j=1+\cdots+F^{j-1}`$ is surjective on geometric points. Every preimage of a rational point lies in $`E(\mathbb F_{q^j})`$ by $`(F-1)T_j=F^j-1`$. Thus the trace fibre above the prescribed class has size $`\#E(\mathbb F_{q^m})/\#E(\mathbb F_q)`$. A proper subdegree $`j\mid m`$ supplies at most $`(m/j)^2\#E(\mathbb F_{q^j})/\#E(\mathbb F_q)`$ points, since the condition becomes $`[m/j]T_j x`$ equal to the prescribed class. The bound holds for inseparable multiplication as well. Divide the remaining count by $`m`$ conjugates and by $`\#\mathbb P^{m-1}(\mathbb F_q)`$. Hasse gives probability $`1/m+O_m(q^{-1/2})`$ of irreducible reduction.

A proper rational subdivisor has a flat closure of smaller positive degree inside the original finite flat divisor, impossible if the special fibre is a single degree-$`m`$ field. Thus reducibility forces failure at every sieve prime. Choose $`k`$ fixed sufficiently large primes, each with success probability at least $`1/(2m)`$. The limiting reducible coefficient is bounded above by the total coefficient times $`(1-1/(2m))^k`$, hence zero. This includes factorizations without any rational point. For the rational-point subset there is also a direct check. If $`C(\mathbb Q)\ne\varnothing`$, a root of an integral section of size $`O(B^{1/m})`$ has logarithmic height $`O(1+\log B)`$ by the incidence equations (or the height of the map from the linear system to the symmetric power). There are $`O((1+\log B)^{r/2})`$ such points by Mordell–Weil. Each imposes one nonzero linear equation by base point freeness, hence costs $`O(B^{(m-1)/m})`$ sections by solving for one coordinate. This is $`o(B)`$ for fixed data.

Substituting D (5) in D (7) yields
```math
k_{m,S}=\frac1{m\zeta(m)(m!)^{1+|S|}}
           \prod_{p\in S}\frac{1-p^{-1}}{1-p^{-m}}.
```
No BSD statement, finiteness of the whole Sha, RH or effective form of a sieve theorem is used. The direct height check can be omitted entirely.

**PROVED, finiteness even without separation.** For fixed $`B,S,m,L`$ the étale algebra of a reduced divisor has maximal-order discriminant dividing the order discriminant away from $`S`$. At the fixed places of $`S`$ its discriminant exponents are bounded in terms of $`p,m`$ by the local different bound. Hermite–Minkowski therefore gives finitely many possibilities for the algebra, so a fixed number field suffices to split all the divisors in question. Over it write their points $`x_1,\ldots,x_m`$. At every prime above $`p\notin S,\ p>B^2`$, the closure is étale and the points reduce distinctly. Hence for $`i<m`$ the nonzero differences $`x_i-x_m`$ are integral points on $`E\setminus\{O\}`$ outside a fixed finite set. Siegel's theorem gives finitely many choices. Once the differences are fixed, the sum class fixes $`x_m`$ up to the finite kernel of multiplication by $`m`$. This argument proves no uniform growth bound as $`B`$ increases.

**OPEN here, untruncated higher-degree cusp.** D takes $`B\to\infty`$ at fixed $`m,S,\mathcal U`$, then exhausts the split locus. Local integrability does not itself bound the limsup of the discarded lattice points when the separation is allowed to depend on $`B`$. Neither a full unseparated asymptotic for $`m\ge3`$ nor uniformity in growing $`S`$ is needed in D. **WRONG as an unrestricted relative uniformity claim** would be $`N(B)\sim B k_{m,S}V_S^{m-1}`$ for all varying $`S`$. Each additional large good prime multiplies the coefficient by a factor tending to $`1/m!<1`$. One can take enough primes that the strictly positive predicted count tends to zero. An integer count cannot then have ratio tending to one. D makes no such claim.

## 2. Independent computations for $`m=2,3`$ on 37a1

**PROVED.** Use $`E:y^2+y=x^3-x`$ with $`\omega=dx/(2y+1)`$. Its discriminant is 37. At 37 the node has tangent slopes with squares 15, a nonsquare, so type $`I_1`$ is nonsplit and $`n_{37}=38,\ c_{37}=1`$. Take $`S=\{37\}`$.

For $`|2O|`$ the equation $`x=z`$ gives the order with basis $`1,y`$ and discriminant $`F_2(z)=4z^3-4z+1`$. This basis has unit determinant in D (2) since the residue sum $`\sum y_i/(2y_i+1)=1`$. Homogenization for the primitive section $`w x-a`$ gives $`w(4a^3-4aw^2+w^3)`$. For either ordered root, $`|\omega|=|dz|/\sqrt{|F_2|}`$ with the local absolute value throughout. There are two choices. A nonsquare positive $`F_2(z)`$ gives conjugate points with $`2y+1=\pm\sqrt{F_2(z)}`$. Equivalently the twist $`\Delta Y^2=4x^3-4x+1`$ has the rational solution $`x=z`$ for the corresponding squareclass $`\Delta`$. This counts parameters, allowing repetitions of twist fields.

For $`|3O|`$ use $`y=ux+v`$, put $`A=1+u+2uv,\ D=v(v+1)`$, and take
```math
G(X)=X^3-u^2X^2-AX-D,\qquad
 F_3(u,v)=4A^3-27D^2-18u^2AD+u^4((1+u)^2+4uv).
```
This is the ordinary monic cubic discriminant. Indeed $`d(y-ux-v)=G'(x)\omega`$ along a fixed line at a root. The residue sums $`\sum x_i^j/G'(x_i)`$ are $`0,0,1,u^2`$ for $`j=0,1,2,3`$, by Lagrange interpolation and the cubic relation. Thus $`1,x,x^2`$ has determinant $`\pm1`$ in D (2) using columns $`1,x`$ for the first two coordinates. For varying $`u,v`$, the differential is $`\omega(dx_i)=(x_i\,du+dv)/G'(x_i)`$. The absolute two-root Jacobian is
```math
\left|\frac{x_1-x_2}{G'(x_1)G'(x_2)}\right|_v
 =\left|\prod_{i<j}(x_i-x_j)\right|_v^{-1}
 =|F_3(u,v)|_v^{-1/2}.
```
There are six orderings. The computation holds on a full-measure open chart and determines the polynomial by homogenization.

Independently, fixing the last coefficient positive in the real cone gives scalar factors $`1/2,1/3`$. The $`p`$-adic primitive chart gives $`1-1/p`$. Removing the excluded primes from the primitive density and dividing by the local numbers of orderings gives
```math
k_{2,S}=\frac1{4\zeta(2)}\prod_{p\in S}\frac{p}{2(p+1)},\qquad
 k_{3,S}=\frac1{18\zeta(3)}\prod_{p\in S}\frac{p^2}{6(p^2+p+1)}.
```
No further factor of two for real components or of $`m`$ for the sum map occurs.

**Numerical check of the exhausted constants.** For roots $`e_1>e_2>e_3`$ of $`4x^3-4x+1`$, the integral on the unbounded branch follows by substituting $`x=e_3+(e_1-e_3)/u^2`$. The two signs and two equal-volume components give
$`\Omega_E=4K((e_2-e_3)/(e_1-e_3))/\sqrt{e_1-e_3}`$, where the elliptic integral $`K`$ uses the parameter, not its square root. Numerically $`\Omega_E=5.98691729246\ldots`$, $`V_{\{37\}}=6.14872586794\ldots`$. I obtain $`k_{2,\{37\}}=0.07399112753\ldots`$ and $`k_{3,\{37\}}=0.00749480898\ldots`$, hence exhausted coefficients $`0.45495115983\ldots`$ and $`0.28335496741\ldots`$ respectively. The following direct lattice test uses smaller compact domains with their own coefficients.

**PROVED finite test by integer enumeration.** At 37 restrict to the chart with $`w`$ a unit and monic polynomial having distinct completely split reduction. At infinity take $`K_2=[-1,0]`$ for $`z=a/w`$, $`K_3=[0,1/4]^2`$ for $`u=a/w,v=b'/w`$, with $`w>0`$. On these boxes $`F_2\ge1,\ F_3>3/4`$ by the formulas. Hensel lifting and exhaustive enumeration over $`\mathbb F_{37}`$ give $`R_2=18,\ R_3=204`$ admissible residues in these charts. Independently, the affine smooth points are the 37 nonidentity elements of the nonsplit torus of order 38. In degree two, removing the nonidentity involution and dividing by two gives 18. In degree three, ordered nonidentity pairs with nonidentity sum give $`37\cdot36`$ choices. Each of three possible equalities removes 36, disjointly since there is no nonzero 3-torsion. Dividing by six gives 204. No line through the singular point can have three distinct intersections. Vertical lines are excluded by the chart.

Write $`B=L^m`$. Count primitive integer triples or pairs in the boxes with the above residues and $`w^{2m}F_m\le L^{2m}`$. The predicted coefficient, computed directly as volume times primitive residue density, is
```math
C_m=\frac{R_m(37-1)}{m\zeta(m)(37^m-1)}
          \int_{K_m}\frac{d\mathbf z}{\sqrt{F_m(\mathbf z)}}.
```
This is D (7), or equivalently $`k_{m,S}(m!)^2(R_m/37^{m-1})`$ times the integral for these restricted charts.

**Numerical evidence only.** Adaptive quadrature on the real intervals gave integrals $`0.724912214909623,\ 0.0277172800318962`$ respectively and $`C_2\simeq0.104374843083614,\ C_3\simeq0.001114398189934`$. The predicted column is rounded to two decimal places.

| $`m`$ | $`L`$ | All | Reducible | Irreducible | $`C_mB`$ |
|---|---:|---:|---:|---:|---:|
| 2 | 1,000 | 104,385 | 4 | 104,381 | 104,374.84 |
| 2 | 2,000 | 417,511 | 4 | 417,507 | 417,499.37 |
| 2 | 4,000 | 1,670,001 | 4 | 1,669,997 | 1,669,997.49 |
| 3 | 384 | 65,322 | 5,605 | 59,717 | 63,100.68 |
| 3 | 768 | 513,908 | 22,633 | 491,275 | 504,805.48 |
| 3 | 1,536 | 4,074,576 | 90,463 | 3,984,113 | 4,038,443.81 |

Reproduction details. The degree-two loop uses $`1\le w\le L,\ -w\le a\le0`$, checking exact squareness of the homogeneous discriminant. The degree-three loop uses $`1\le w\le1800,\ 0\le4a,4b'\le w`$ for all three cutoffs. This covers the largest region by the lower bound on $`F_3`$. Set $`A_0=w^2+aw+2ab'`$, $`D_0=b'(b'+w)`$. Test the sextic $`4A_0^3-27D_0^2w^2-18a^2A_0D_0+a^4((w+a)^2+4ab')`$ and test for an integer root of
```math
z^3-a^2z^2-w^2A_0z-w^4D_0=0,\quad z=w^2 x.
```
A rational root must give an integer $`z`$ by monicity. For $`b'=0`$ zero is a root. Otherwise the signs at $`x=-3,-1/2,0,3`$ alternate, so integer bisection in each root interval suffices. In the loop the nearest integer on either side of $`-w^2/2`$ with nonnegative polynomial value was used as interior endpoint, checking that sign. All polynomial comparisons used exact integers. As a separate check, the subfamily $`b'=0`$ through $`(0,0)`$ alone contributed $`2797,11271,45067`$ reducibles. These compact counts test factors and multiplicities. They cannot validate the removal of a moving cusp.

## 3. The exceptional parameters in M

**PROVED, fixed list.** In the supporting note Q §4, for a fixed finite map $`X\to\mathbb P^1`$ with $`X`$ geometrically integral, the number of rational parameters of multiplicative height $`\le R_0`$ where the fibre fails to be reduced and irreducible is $`O_X(R_0)`$. Indeed the branch set is finite. In the Galois closure a nontransitive specialization subgroup is contained in a proper subgroup of the transitive group. The associated intermediate cover has a rational point above this parameter, using the fixed coset in the unramified fibre. There are finitely many subgroups. A nontrivial constant field precludes a rational point. For a rational genus-zero quotient of degree $`e\ge2`$, functoriality of heights bounds the number by $`O(R_0^{2/e})`$. On a positive-genus quotient with a rational point, embed it in its Jacobian. The ample pullback of $`\mathcal O(1)`$ bounds the canonical height there by $`O(1+\log R_0)`$, giving a polylogarithmic count by Mordell–Weil. This proves the assertion and allows any fixed finite list. In M the maps are $`x\circ\pi_\xi`$ up to a fixed change of coordinates.

### Additional result. One exceptional set works for every Selmer level in this pencil

**PROVED here, independently of the manuscripts.** For $`E/\mathbb Q`$ and the pencil $`|2O|`$, the number of rational parameters of multiplicative height $`\le R_0`$ for which the fibre is not an irreducible reduced quadratic divisor, **or** some pullback by an $`n`$-cover in $`\operatorname{Sel}_n(E)`$, for **any** $`n\ge1`$, is not irreducible and reduced, is $`O_E(R_0)`$. The constant includes the fixed pencil basis. This strengthens the fixed-list statement for M specifically. I use the classical adelic open image theorem of Serre in the non-CM case, the classical open image theorem of complex multiplication over the CM field in the CM case, finite descent, Northcott and Mordell–Weil. No bound on the whole Sha is used.

**Step 1. Uniform facts about the linear action.** Let $`K`$ range over quadratic fields, excluding the CM field in the CM case. Write $`\rho_\ell`$ for the action on $`T_\ell E`$. There are integers $`b_\ell,c_\ell\ge0`$, zero for all but finitely many primes, independent of $`K`$, with the following properties.

* The $`\mathbb Z_\ell`$-algebra spanned by $`\rho_\ell(G_K)`$ contains $`\ell^{b_\ell}\operatorname{End}_{\mathbb Z_\ell}(T_\ell E)`$.
* The image of $`G_K`$ on **all** torsion contains an adelic scalar whose $`\ell`$-component $`u`$ has $`v_\ell(u-1)=c_\ell`$. The scalar may depend on $`\ell`$.

For the second assertion, the open image over $`\mathbb Q`$ or over the CM field contains an open subgroup of the scalar units in $`\widehat{\mathbb Z}^{\,*}`$. Take squares to lie in the image of every $`G_K`$. Away from finitely many primes one may take component $`2`$ before squaring, hence $`u=4`$ and $`c_\ell=0`$ away from 2 and 3 and the exceptional primes. At the other primes use a sufficiently deep scalar congruent to 1 and with square different from 1.

For the first assertion in the non-CM case, all squares of the full image lie in the image over $`K`$. At almost all primes use the squares of $`1+e_{ij}`$ for off-diagonal matrix units. Subtract 1 and multiply the resulting off-diagonal units to obtain the diagonal units. At the other primes use $`1+\ell^k e_{ij}`$ for fixed sufficiently large $`k`$. This gives a fixed power of $`\ell`$ times the full matrix ring. In the CM case let $`D_\ell`$ be the order in the quadratic étale algebra of CM endomorphisms over $`\mathbb Q_\ell`$ preserving $`T_\ell E`$. Squares of the open Cartan image span a lattice containing $`\ell^b D_\ell`$ for a fixed $`b`$ at each prime. Indeed squares near $`1`$ of $`1+\ell^k z`$ with integral nonscalar trace-zero $`z`$ give the second direction after subtracting a scalar. At almost all primes one has the full Cartan units and their squares span modulo $`\ell`$. For a split torus use $`(1,a^2)`$ with $`a^2\ne1`$, and for a nonsplit torus use $`(\ell^2-1)/2>\ell-1`$. Thus $`b=0`$ there by Nakayama. Because $`K`$ differs from the CM field there is an element of $`G_K`$ acting by conjugation on that algebra. Relative to a fixed complex conjugation $`\iota`$ its matrix is $`a\iota`$ with $`a\in D_\ell^\times`$, by the centralizer of the rank-one CM module over $`\mathbb Q_\ell`$. Hence the span contains $`\ell^b(D_\ell+D_\ell\iota)`$, independently of $`K`$. This is a full lattice in the endomorphism ring and equals it at almost all primes, as is seen after splitting the good étale algebra, where the two summands give diagonal and off-diagonal matrices. This proves both assertions.

**Step 2. Divisibility exceptions for quadratic roots.** Discard the exceptional parameters of the base pencil by the fixed-list argument. An irreducible fibre consists of $`P,-P`$ over a quadratic field $`K`$, with $`\tau P=-P`$ for the nonidentity automorphism. Discard torsion $`P`$ (finitely many by Northcott). Also discard the CM field if applicable and all $`K`$ giving new torsion at any of the finitely many levels $`2`$ or $`\ell^{c_\ell}`$ with $`c_\ell>0`$. These are finitely many fields since the torsion points of these levels form a finite set. For each fixed $`K`$ the parameters contribute only $`O_K((1+\log R_0)^{O_K(1)})`$ by the canonical height comparison and Mordell–Weil.

Discard the parameters where
```math
P=[\ell]W+T,\qquad W\in E(K),\quad \tau W=-W,\qquad
 T=0\ \text{for odd }\ell,\quad T\in E(\mathbb Q)[2]\ \text{for }\ell=2. \tag{A}
```
This costs $`O_E(R_0^{1/2}\sqrt{1+\log R_0})`$. Indeed $`x(W)`$ is rational and $`W`$ is nontorsion. Northcott gives a positive lower bound for nonzero canonical heights of degree at most two for this fixed curve. Thus $`\ell\ll_E\sqrt{1+\log R_0}`$ and $`h_x(W)\le(\log R_0)/\ell^2+O_E(1)`$, since $`H(P)=\ell^2 H(W)`$. Each rational $`x(W)`$ gives at most two points, and there are $`O_E(R_0^{2/\ell^2})`$ possibilities for it. Sum over $`\ell`$. All exclusions so far cost $`O_E(R_0)`$.

**Step 3. Translations on the twisted fibre.** Fix any $`n`$ and $`\xi\in\operatorname{Sel}_n(E)`$. Over $`P`$ the affine action of $`G_K`$ on the sheets of $`\pi_\xi`$ has linear part $`\rho_n`$ and translation cocycle $`\beta=c_P+z_\xi`$, with $`c_P`$ the Kummer cocycle for a choice of $`n`$-division of $`P`$, and $`z_\xi`$ a cocycle on $`G_{\mathbb Q}`$ in $`E[n]`$, absorbing a possible sign in the twist convention. Set $`\Gamma=\operatorname{Gal}(\overline{\mathbb Q}/K(E[n]))`$. The restriction of $`\beta`$ to $`\Gamma`$ is a homomorphism, with image $`H_n\subset E[n]`$ stable under $`\rho_n(G_K)`$. For any lift $`\sigma`$ of $`\tau`$ and $`g\in\Gamma`$, one has
```math
c_P(\sigma g\sigma^{-1})=-\rho_n(\sigma)c_P(g),
 \qquad z_\xi(\sigma g\sigma^{-1})=\rho_n(\sigma)z_\xi(g).
```
For the first identity $`\sigma^{-1}`$ takes the chosen division point to its negative plus $`n`$-torsion, fixed by $`g`$ on the torsion summand. The second is the cocycle identity on the kernel of the linear action. Normality of $`\Gamma`$ follows since $`K/\mathbb Q`$ is quadratic.

Put $`e_\ell=v_\ell(2)`$ and $`k_\ell=c_\ell+1+2e_\ell`$. If $`\ell^{k_\ell}\mid n`$ and the reduction of $`H_n`$ to $`E[\ell^{k_\ell}]`$ by $`[n/\ell^{k_\ell}]`$ were zero, the two identities together would give $`2c_P=0`$ on $`\Gamma`$ at that level. Hence the Kummer cocycle of level $`\ell^{k_\ell-e_\ell}`$ vanishes on $`\Gamma`$. Its class inflates from $`\operatorname{Gal}(K(E[n])/K)`$. Step 1 supplies a **central scalar on the whole finite image**, acting by $`u`$ on this coefficient group. For every cocycle $`z`$ there, $`(u-1)z(g)=(g-1)z(u)`$, so $`\ell^{c_\ell}`$ kills the class. Kummer injectivity over $`K`$ gives
```math
\ell^{c_\ell}P=\ell^{k_\ell-e_\ell}Q,\qquad Q\in E(K).
```
Thus $`P=\ell^{1+e_\ell}Q+T_0`$ where $`T_0`$ is killed by $`\ell^{c_\ell}`$ and is rational by Step 2. Subtracting conjugates gives $`2P=\ell^{1+e_\ell}(Q-\tau Q)`$. For odd $`\ell`$, Bézout for $`2,\ell`$ writes $`P=\ell W`$ with $`W`$ anti-invariant. For $`\ell=2`$, $`P-2(Q-\tau Q)`$ is rational 2-torsion by Step 2. Both contradict the exclusion (A).

It follows that for $`\ell^a\Vert n,\ a\ge k_\ell`$, the projection of $`H_n`$ to $`E[\ell^a]`$ contains a vector of valuation at most $`k_\ell-1`$. Acting on it by the span in Step 1 gives every vector divisible by $`\ell^{b_\ell+k_\ell-1}`$. The weaker inclusion is automatic if $`a<k_\ell`$. A subgroup of the torsion module is the direct sum of its primary parts by integer projectors. We have proved
```math
N_* E[n]\subset H_n,\qquad N_*=\prod_\ell\ell^{b_\ell+k_\ell-1}<\infty \tag{B}
```
with $`N_*`$ independent of $`P,K,n,\xi`$.

**Step 4. Only a finite list remains.** Let $`g=\gcd(n,N_*)`$. The quotient of the sheets by $`N_*E[n]`$ is the affine torsor at level $`g`$ via $`[n/g]`$, since its kernel is $`g E[n]=N_*E[n]`$. The induced twist is in $`\operatorname{Sel}_g(E)`$ by functoriality of Kummer local conditions. Use the fixed-list argument once for all $`g\mid N_*`$ and all these finitely many Selmer covers. Outside $`O_E(R_0)`$ parameters the quotient is transitive over $`K`$, since the pullback of the quadratic fibre is irreducible over $`\mathbb Q`$ precisely when the stabilizer of $`P`$, namely $`G_K`$, is transitive over $`P`$. Now (B) acts transitively within each quotient fibre. This proves transitivity on the full set over $`P`$, for **every** $`n,\xi`$ at once. Reducedness follows from étaleness of the covering maps and the distinct base roots. This finishes the additional result.

## 4. Verdicts on M, equations (1)–(4)

**PROVED, M §1.** The height in M is that of the actual vector, omitting valuations at the fixed bad primes $`S_0`$. It agrees with the square root of the order discriminant for a primitive vector. The quartic scales as $`k^4`$, so $`H(s)=k^2 H(s_0)`$ for $`(k,\prod_{p\in S_0}p)=1`$. This is distinct from the canonical point height. The identity $`\#\operatorname{Sel}_n=a_n h_n`$, $`a_n=|E(\mathbb Q)/nE(\mathbb Q)|`$, follows from Kummer and uses finite descent.

### The full quadratic cusp and residue uniformity

**PROVED, Q (1)–(5) as used in M.** Here the Subspace Theorem is the classical finite-set version with algebraic linear forms in dimension two. I check the argument because removing the separation restriction in D by an unquantified exchange of limits would not suffice.

* Riemann–Hurwitz gives four distinct geometric branch values of the separable double cover, accounting for the entire degree-four discriminant. At a nonbranch rational parameter the quadratic algebra splits locally exactly when its discriminant is a square. For a primitive vector $`z`$ of size $`R=\|z\|_\infty`$ define $`b_v=|F(z)|_v/\|z\|_v^4`$, $`v\in W=S_0\cup\{\infty\}`$, using sup norms. Then $`R^4\prod b_v=H(z)^2`$, Q (2). Near each local root $`b_v`$ is comparable to distance from that root, and elsewhere bounded below on the complementary compact set.
* Use a vanishing linear form and an independent coordinate at each nearby root, and two coordinates elsewhere. The product of their two values divided by the squared local norm is $`O(b_v)`$. Roots in a completion are algebraic and there are only finitely many choices. The Subspace Theorem gives $`\prod b_v\gg_{\eta,E}R^{-2-\eta}`$ outside finitely many rational lines. Each such line contributes one primitive pair up to sign, so nonzero values there are absorbed into the constant. This is Q (3). Taking $`\eta=1`$ gives $`R\ll_E Y^2`$ for a primitive cutoff $`H(z)\le Y`$. Each $`b_v`$ has only $`O_E(\log(2Y))`$ dyadic sizes there, since the other factors are bounded above.
* In a size shell $`[R,2R)`$ with $`b_v\asymp d_v`$, partition the finitely many root neighborhoods. Distinct primitive directions have determinant divisible at the small finite factors by powers of product $`\gg_E\prod_{p\in S_0}d_p^{-1}`$. Indeed in a unit chart the directions are congruent to a common root to the corresponding precision. The nonzero determinant thus gives angular spacing $`\gg_E R^{-2}\prod d_p^{-1}`$ on finitely many real intervals of total length $`O_E(d_\infty)`$. This proves Q (4), $`O_E(1+R^2\prod d_v)`$. Above $`R_0=Y^{2/3}`$, the box count is $`O_E(1+Y^2/R^2)`$. Summing gives $`O_{E,\epsilon}(Y^{2/3+\epsilon})`$ for the high cusp.
* In the main box fix $`e_p=v_p(F(z))`$ and $`J=\prod_{p\in S_0}p^{e_p}`$. The real inequalities are precisely $`\|z\|_\infty\le R_0,\ 0<F(z)\le Y^2J`$, Q (5). Integrality up to a fixed denominator bounds $`J\ll_E R_0^4`$ for any counted vector. The $`e_p`$ have fixed lower bounds and only polylogarithmically many tuples. In a projective unit chart the primitive directions for given $`e_p`$ and squareclass are a bounded number of congruence balls of precision $`p^{-e_p+O_E(1)}`$. Near a simple root divide by its linear factor. The residual unit squareclass is locally constant and a unit square test needs only three digits at 2. On bounded shells this follows from compactness. Each ball imposes one linear congruence and one unit condition. Inclusion-exclusion for the latter costs at most $`2^{|S_0|}`$ lattices.
* For any translate of a sublattice of $`\mathbb Z^2`$, in the region scaled down by a Möbius divisor $`d'\le R_0`$, the error from area over index is $`O_E(1+R_0/d')`$. Indeed a shortest vector of length $`\lambda\ge1`$ gives parallel lines spaced by $`h\ge\sqrt3\lambda/2`$ by basis reduction. Each line has $`O(1)`$ intervals to count, including possible endpoints. The transverse slice length has variation $`O_E(R_0/d')`$, since the semialgebraic boundary splits into a bounded number of monotone arcs in the rotated coordinates, each in a disk of that size. Thus the interval errors cost $`O(1+R_0/(d'h))`$, and the transverse summation error costs $`O_E(R_0/(d'\lambda))`$. This works uniformly for a coset and all values of $`J`$. Summing over $`d'`$ costs $`O_E(R_0\log(2R_0))`$ per tuple. Extending the density series costs $`O(R_0)`$, by area $`O(R_0^2)`$ and the tail of $`\sum (d')^{-2}`$.
* In the continuous measure the dyadic box above costs $`O_E(R^2\prod d_v)`$ with no lattice remainder. Summing products $`\le u\le1`$ of bounded dyadic sizes costs $`O_E(u(1+|\log u|)^{|W|})`$ by grouping by total depth. For $`R>R_0`$ take $`u=Y^2/R^4`$, and within the box the missing $`J\gg_E R_0^4`$ costs $`O_{E,\epsilon}(R_0^{-4+\epsilon})`$ in finite measure before multiplying by $`O(R_0^2)`$. These errors are $`O_{E,\epsilon}(Y^{2/3+\epsilon})`$. The full volume follows from D (5)–(7) by monotone convergence of the continuous integrals. The exceptional parameter estimate from §3 in the inner box and the high-cusp estimate outside it remove the reducible fibres. This proves Q (1) for fixed data, including its ineffective error term. The fixed-list proof needs no open image theorem.

**PROVED, M (1).** Write $`P_t=\prod_{p\le e^t,\ p\notin S_0}p`$. For $`T\le t\le2T,\ B=\exp(\exp(3T))`$, one has $`\log P_t=O(e^{2T})=o(\log B)`$. This product is a residue modulus, **not** part of $`W`$ in the Subspace Theorem. For fixed $`k\le\sqrt B`$ take $`Y=B/k^2`$. In the main box restrict to the at most $`P_t^2`$ residue vectors nonzero at each prime of $`P_t`$, using Möbius divisors prime to $`P_t\prod_{p\in S_0}p`$. Scaling by such a divisor just permutes the residue vectors. The coset error above is uniform. The independent local probability on nonzero vectors follows by Chinese remaindering and the changed Euler product in the density. On the high cusp and on the exceptional set simply bound all marks by $`\prod n_p\le P_t^3`$ by Hasse, apart from the fixed real and bad factors. Thus $`O_{E,\epsilon}(P_t^5 Y^{2/3+\epsilon})`$ is sufficient **per cover**, using §3 for uniformity in $`n`$. Small $`1\le Y<2`$ cost a fixed bound by the preceding height estimate. Summation in $`k`$ uses $`\sum k^{-4/3}<\infty`$.

On a primitive local vector each point imposes one of $`p+1`$ projective classes. The mean mark at $`p\nmid k`$ is $`n_p/(p+1)`$. At $`p\mid k`$ it is $`n_p`$. Extending the main term in $`k`$ past $`\sqrt B`$ costs $`O_E(P_t^3\sqrt B)`$ per cover. With the resulting $`k^{-2}`$ weights, the local probability $`p\mid k`$ is $`p^{-2}`$. Thus the mean is $`n_p/p`$. The fixed-place multiplier is
```math
2^{1+|S_0|} k_{2,S_0}\zeta(2)\prod_{p\in S_0}(1-p^{-2})
 =\tfrac12\prod_{p\in S_0}(1-p^{-1})=c_0.
```
Consequently even with simultaneous irreducibility on all Selmer covers,
```math
\frac{A_n(B,t)}{a_n h_n}=c_0 B V_{S(t)}
       +O_{E,\epsilon}(P_t^5 B^{2/3+\epsilon}). \tag{C}
```
For M's original per-cover definition the same estimate holds by the uniform exceptional set. This yields M (1) for fixed $`n`$ and a relative estimate uniform in $`n`$ after dividing by the number of covers. The absolute error for unnormalized $`A_n`$ is not claimed independent of that number. The displayed polynomial cost suffices whenever $`P_t\le B^{1/15-\eta}`$ with fixed $`\eta>0`$ for an absolute power saving per label. The actual range $`P_t=B^{o(1)}`$ also gives a relative saving by Hasse.

### The split count

**PROVED, M (2).** Two local sections $`U,-U`$ on the good model are distinct generically since $`2U\ne0`$. A primitive equation for their divisor has no vertical component and factors locally as a unit times the two horizontal equations. The union exact sequence embeds its order into $`\mathbb Z_p^2`$ with cokernel of length the intersection multiplicity. Thus the discriminant valuation is twice this length. At $`U`$, the differential of the first section equation generates the relative cotangent line by smoothness. The other factor has valuation exactly the intersection length. These facts use no division by two, so they hold at a good 2. Scaling by $`k`$ adds $`v_p(k)`$ to the derivative length. The direct sum of the local quotients therefore has order $`kI(U)`$, $`I(U)=H(s_0)`$, because $`k`$ avoids the bad primes. Its character group has the same order.

**PROVED, M (3).** A soluble cover has a rational origin and its map is $`[n]`$ followed by translation by some $`R_0'\in E(\mathbb Q)`$. In free coordinates $`H_\xi(P)`$ is the squared norm of the corresponding translate by $`R_0'/n`$, with multiplicity $`d`$. Poisson for a Gaussian gives $`d(e^\gamma t)^{r/2}/\sqrt R`$ times $`1+O_E(e^{-c_E t})`$ uniformly over all translates, since the dual phases have modulus one. The omitted tail beyond $`t^2`$ is bounded by a wider Gaussian times $`e^{-c_Et}`$. At most $`d`$ points per first point have the same image, so the excluded mass is at most $`d Z_\xi(t)`$. Relative to $`Z(t)^2`$ this is $`O_E(T^{-r/2})`$, requiring $`r>0`$. Kummer gives exactly $`a_n`$ soluble covers.

In fact take any even $`2\le n\le e^{3T/2}/(10T)`$. On the support $`H_E(U)\le n^2t^2`$ by $`2U=\pi_\xi(P)-\pi_\xi(Q)`$ and the norm triangle inequality. The primitive parameter height differs from $`H_E(U)`$ by $`O_E(1)`$. The coefficients of the quartic have bounded denominator, so $`\log I(U)\le2n^2t^2+O_E(1)\le0.08\log B+O_E(1)`$. In particular $`I(U)\le B^{1/10}`$ for large $`T`$. Elementary inclusion-exclusion over the fixed bad primes gives
```math
I(U)\sum_{\substack{k\le\sqrt{B/I(U)}\\(k,\prod_{p\in S_0}p)=1}}k
 =c_0 B+O_E(\sqrt{B I(U)}).
```
Thus throughout that range
```math
\frac{D_n(B,t)}{a_n}=c_0 B Z(t)^2
   \left(1+O_E(T^{-r/2}+B^{-2/5})\right).                 \tag{D}
```
The equations (C), (D) use only the canonical height lattice and algebraic counting results discussed above, even with the growing level.

**PROVED, M (4).** Hasse implies $`|\log V_{S(t)}|=O_E(1+e^{t/2})`$. Hence $`V_{S(t)}^{\pm1}=B^{o(1)}`$. Dividing (C) by (D) proves (4), uniformly over the stated larger range of $`n`$, with $`h_n`$ still present. No upper bound for $`h_n`$ is needed for this relative estimate.

## 5. What the finite symplectic Fourier transform actually returns

**PROVED, local assertion.** In the degree-two specialization at a good prime $`p`$, put
```math
r_p(s)=\#\{U\in E(\mathbb F_p):s(U)=0\},
 \qquad \mathscr F_p f(y)=p^{-1}\sum_{s\in\mathbb F_p^2}
 f(s)e^{2\pi i\det(s,y)/p}.
```
The pencil is complete and base point free over $`\mathbb F_p`$. Every evaluation kernel $`L_U`$ is a one-dimensional vector line, and $`r_p=\sum_U\mathbf1_{L_U}`$ **with multiplicities**. In particular $`r_p(0)=n_p`$. Each line equals its own alternating orthogonal and has $`p`$ elements, so $`\mathscr F_p\mathbf1_{L_U}=\mathbf1_{L_U}`$, also at $`p=2`$. This proves the stated self-duality. In general dimension $`m`$ the corresponding hyperplane has $`p^{m-1}`$ elements and transforms to $`p^{m/2-1}`$ times its ordinary dual line indicator. This agrees with (1) in the dual series note. The claim that the binary proof itself appears in M is **WRONG as attribution** in the version examined. M uses the local average and height Poisson, without a binary Poisson identity.

**PROVED finite check.** For 37a1 I enumerated all $`(a,b')`$ modulo each of the eleven primes $`2\le p\le31`$ and the roots of $`b'x-a`$, including the point at infinity if $`b'=0`$. The $`n_p`$ in increasing prime order were $`5,7,8,9,17,16,18,20,22,24,36`$. For each test vector $`y`$, the sums of weights over $`\det(s,y)=j`$ were equal for all nonzero $`j`$, and the zero sum minus this common value was $`p r_p(y)`$. This verifies the unnormalized transform exactly in integers.

**PROVED, ordinary Poisson and its scale.** Put $`P=P_t`$, $`r_P=\prod_{p\mid P}r_p`$. The Chinese remainder unit multipliers in the character do not change the line indicators. For a fixed Schwartz function $`\Phi`$ on $`\mathbb R^2`$ write $`\widehat\Phi_J(y)=\int\Phi(x)e^{-2\pi i\det(x,y)}dx`$. Poisson on each residue class gives
```math
\sum_{s\in\mathbb Z^2}r_P(s)\Phi(s/L)
     =\frac{L^2}{P}\sum_{y\in\mathbb Z^2}r_P(y)\widehat\Phi_J(Ly/P).
```
For $`L\ge P`$ the total of the nonzero frequencies on the right has absolute value at most
```math
C_{\Phi,A}\frac{L^2}{P}r_P(0)(P/L)^A\qquad(A>2)
```
by $`r_P(y)\le r_P(0)`$ and summability of $`\|y\|^{-A}`$. At the ordinary real size $`L=\sqrt B`$ the dual length $`P/L=B^{-1/2+o(1)}`$ is below one. The zero term is the ordinary mean of the marks. This computation concerns a fixed smooth weight. It does not replace the cusp and arithmetic restrictions in M.

**WRONG as a proposed identification** would be to equate the nonzero dual contribution here with M's derivative-marked split main term. In addition to the scale contradiction for fixed smooth weights, the finite Fourier transform as displayed has no variable for a cover or its rational points, no height weights, and no derivative quotient. There is a check for the original nonsmooth count too. If the original root marks alone are kept on globally split sections, then per cover the contribution is $`O_{E,\epsilon}(P_t^3B^{2/3+\epsilon})`$ by the high-cusp bound and fixed-list exceptional bound on the primitive vector at $`B/k^2`$, summed over $`k`$. This is $`o(B)`$. In contrast each soluble cover in M (3) supplies order $`B Z(t)^2`$ using derivative characters and ordered point pairs. The change of weight is essential. A new identity comparing these two statistics would require extra arithmetic information.

## 6. The decisive comparison, with quantifiers

### D (8)–(9) and M (5)

**PROVED, D (8).** Finite descent suffices for $`h_m`$. On a representative torsor of class $`a`$ killed by $`m`$, the degree-$`m`$ Picard torsor is trivial. For a rational class in it the obstruction to descent of the line bundle belongs to $`\operatorname{Br}(\mathbb Q)`$. Every local point splits the local obstruction, and the Brauer local-global theorem gives zero. Each of these $`h_m`$ systems therefore contributes $`V_S^{m-1}`$ after normalization by $`k_{m,S}`$. On the other side $`m\ge3`$, so an irreducible residual divisor of degree $`m-1`$ has no rational point. The single rational point and total sum are unique. For fixed $`P,Q`$ the residual linear system has sum $`Q-P`$, is rational and contributes $`V_S^{m-2}`$ after normalization by $`k_{m-1,S}`$. The weights have finite support. Hence
```math
A_m(S)=h_m V_S^{m-1},\qquad D_m(S,t)=Z(t)^2 V_S^{m-2}.
```
Here the discriminant on the second side is exclusively that of the residual divisor, equivalently of the product order with the rational component separated. The actual union order may have an additional squared intersection index. Also this is not the density of the reducible locus in the first count, which was zero.

**CONDITIONAL, D (9), M (5) and M §5.** Use the December Theorems 1.1 for rank equality, elliptic RH and finiteness of Sha at commit `da599f2cecbc41da346df8a6f7af76ef37f27771` of [OpenAI Math](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771). The corresponding local text sources are [bsd-rank PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf), [rh-sym PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) and [sha-finite PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf). Write $`c=L^{(r)}(E,1)/r!`$, $`M_E=cd^2/(bR)`$, $`h=\#\mathrm{Ш}(E)`$. For $`t`$ beyond all bad primes in log scale put
```math
\mathcal P(t)=\prod_{p\le e^t}L_p(E,1),\qquad
 Y(t)=\sqrt2(e^\gamma t)^r\mathcal P(t)/c.
```
Equation (8) of [`torsor-duality.md`](torsor-duality.md) §5 gives $`\|Y^{\pm1}-1\|_{L^2[U,U+1]}=o_E(1)`$. This is the result about ordinary sharp products, derived there from elliptic RH, the explicit formula underlying Corollary 1.4, classical zero counting and the prime second moment. The factor $`1/\sqrt2`$ in $`\mathcal P`$ comes from the extra prime squares between $`e^{t/2}`$ and $`e^t`$, whose log contribution tends to $`-\tfrac12\log2`$. This suffices for the smooth logarithmic means here because $`|\log y|\le|y-1|+|y^{-1}-1|`$ for $`y>0`$, and the interval $`[T,2T]`$ can be covered by $`O(T)`$ unit intervals with a uniform tail bound. The smooth test contributes a factor $`O(1/T)`$ after changing variables.

Since $`V_{S(t)}=b/\mathcal P(t)`$ and $`Z(t)^2=(d^2/R)(e^\gamma t)^r(1+o_E(1))`$,
```math
\frac{A_m(S(t))}{\sqrt2 D_m(S(t),t)}
 =\frac{h_m}{M_E}Y(t)^{-1}(1+o_E(1)),
 \qquad
 \frac{A_n(B,t)}{\sqrt2 D_n(B,t)}
 =\frac{h_n}{M_E}Y(t)^{-1}(1+o_E(1)).                         \tag{E}
```
The first notation is D, the second M. For the first ratio $`m=m(T)`$ may be any factorials tending to infinity **after** forming each leading density. Thus $`h_m=h`$ eventually. For M at fixed even $`n`$ the log mean tends to $`\log(h_n/M_E)`$, and the supremum over even $`n`$ or limit along factorials is $`\log(h/M_E)`$, by divisibility and finiteness. This proves both claims. For M we require $`r>0`$. In rank zero the deletions in M (3) can remove the whole count, for instance when $`n`$ annihilates the finite rational group. Neither the October low-rank formula, Dedekind ERH, symmetric-power RH nor a further normalization in the December Theorem 1.10 is needed.

### Exact inequalities

**OPEN, outcome (b).** For D take $`T\ge3`$, $`m=\lfloor T\rfloor!`$, $`1<v<2,\ t=Tv,\ S(t)=S_0\cup\{p\le e^t\}`$, and fix a smooth nonnegative $`\phi`$ supported in $`(1,2)`$ of integral one. Define
```math
L_{C,L,j,S}=\frac1{k_{j,S}}\lim_{\mathcal U\uparrow}\lim_{B'\to\infty}
 \frac1{B'}\sum_{\substack{D'\in|L|(\mathbb Q)\ {\rm irreducible}\\
              \sqrt{\Delta^S(D')}\le B',\ D'_v\in\mathcal U_v\ (v\in S\cup\{\infty\})}}1 .
```
Here $`j=\deg L`$ and the compact domains are split and distinct. Use a degree-$`m-1`$ bundle $`L_{Q-P}`$ on $`E`$ of sum $`Q-P`$. The exact missing estimate is that for every $`\epsilon>0`$ and all $`T\ge T_0(E,\phi,\epsilon)`$,
```math
\left|\int_1^2\phi(v)\log
 \frac{\displaystyle\sum_{a\in\mathrm{Ш}(E)[m]}L_{C_a,L_a,m,S(t)}}
 {\displaystyle\sqrt2
 \sum_{\substack{P,Q\in E(\mathbb Q)\\H(P),H(Q)\le t^2}}
 e^{-\pi(H(P)+H(Q))/(e^\gamma t)}
 L_{E,L_{Q-P},m-1,S(t)}}\,dv\right|\le\epsilon.                 \tag{F}
```
This is an iterated statement. No rate in $`B'`$ relative to $`T,m,S`$ is required or supplied. By (E) the left side tends to $`|\log(h/M_E)|`$, so (F) holds if and only if $`h=M_E`$.

For M one can avoid **both** the inner discriminant limit and the iterated limit in $`n`$. Take real $`T\to\infty`$ with
```math
n=n(T)=2\operatorname{lcm}(1,\ldots,\lfloor T\rfloor),\quad
 B=\exp(\exp(3T)),\qquad T\le t\le T+1 .
```
The prime number theorem gives $`\log n\sim T`$, so $`n\le e^{3T/2}/(10T)`$ eventually. The following is a single comparison of finite sums. In both, $`\xi`$ runs through $`\operatorname{Sel}_n(E)`$. Define $`S_*=\prod_{p\in S_0}p`$, $`\mathcal P_t^g=\{p\le e^t:p\nmid N_E\}`$, $`W_0=S_0\cup\{\infty\}`$ and
```math
\begin{aligned}
 A(T,t)&=
 \sum_{\xi}
 \sum_{\substack{s_0\in\mathbb Z^2_{\rm prim}/\{\pm1\},\,F(s_0)\ne0\\
 D(s_0),\ \pi_\xi^*D(s_0)\ {\rm irreducible,\ reduced}\\
 D(s_0)\ {\rm split\ at\ all}\ v\in W_0}}
 2^{|W_0|}\!
 \sum_{\substack{1\le k\le\sqrt{B/H(s_0)}\\(k,S_*)=1}}
                 \prod_{p\in\mathcal P_t^g}r_p(k s_0),\\
 D(T,t)&=
 \sum_{\xi}
 \sum_{\substack{P,Q\in X_\xi(\mathbb Q),\ \pi_\xi(P)\ne\pi_\xi(Q)\\
 H_\xi(P),H_\xi(Q)\le t^2}}
 e^{-\pi(H_\xi(P)+H_\xi(Q))/(e^\gamma t)}
 I(U)\!\!\sum_{\substack{1\le k\le\sqrt{B/I(U)}\\(k,S_*)=1}} k,
 \qquad U=[n/2](P-Q).
 \end{aligned}                                                     \tag{G}
```
In $`A`$ sum only sections with $`H(s_0)\le B`$, where $`H(s_0)=\sqrt{\Delta^{S_0}}`$ for the primitive parameter. By Q (3) the parameter size for each $`k`$ is at most $`O_E((B/k^2)^2)`$, with $`k\le\sqrt B`$. In $`D`$, $`H_\xi(P)=H_E(\pi_\xi(P))/n^2`$ and $`I(U)`$ is the same primitive section height for the pair $`U,-U`$. The new version of the missing estimate is
```math
\boxed{\ \forall\epsilon>0\ \exists T_0(E,\epsilon)\ \forall T\ge T_0:
 \quad \left|\int_T^{T+1}(A(T,t)-\sqrt2\,D(T,t))\,dt\right|
 \le \epsilon\sqrt2\int_T^{T+1} D(T,t)\,dt .\ }                  \tag{H}
```
One may strengthen the pullback condition to simultaneous irreducibility over all covers as proved above. The integrals over sharp prime cutoffs are ordinary real integrals, with finite sums throughout.

**CONDITIONAL proof of equivalence.** In this interval (D) is uniformly $`c_0 B a_n d^2(e^\gamma T)^r/R`$ times $`1+o_E(1)`$ for the unnormalized split count. Also $`h_{n(T)}=h`$ eventually. Integrating (E) with weights proportional to $`D(T,t)`$ and using the mean-square bound gives
```math
\frac{\int_T^{T+1}A(T,t)\,dt}{\sqrt2\int_T^{T+1}D(T,t)\,dt}
   \ \longrightarrow\ \frac{h}{M_E}.                          \tag{I}
```
This proves both directions of (H). With the original smooth log mean of M and the same diagonal, the analogous absolute log inequality on $`1<v<2`$ follows equivalently from (E). If the simultaneous strengthening of §3 is set aside, the fixed-$`n`$ argument already proves the original iterated equivalence of M §5.

**PROVED scope of the obstruction.** In (G) the modulus is $`P_t=\exp((1+o(1))e^t)`$, negligible in any fixed positive power of the parameter scale $`\sqrt B`$. The error in (C) already saves a power at that modulus. The conductor $`N_E`$ is fixed, and no family of twist $`L`$-functions appears in (F) or (H). There is no residual estimate here asking for a longer range of distribution of primes in progressions. Even exact evaluation of all local factors leaves the global multiplicities $`a_nh_n`$ versus $`a_n`$, and the archimedean coefficient from the free-point lattice. The allowed inputs establish (I) but leave its value undetermined. I have no proof that these inputs logically preclude another argument for the value one. Claiming (a) by replacing $`c`$ with $`bRh/d^2`$ in (E) would assume the conclusion. This is why the verdict is (b), with no assertion of (c).

## 7. Converse check on the diagonal

**PROVED as an equivalence, without assuming the manuscripts.** In positive rational rank the ratio $`\mathfrak R(T)`$ on the left of (I) has a positive finite limit if and only if elliptic RH, rank equality and Sha finiteness all hold for $`E`$. Its limit is one if and only if elliptic RH and full BSD hold. Thus the raw comparison (H) itself entails the analytic hypothesis used in (I). This is a converse argument of the same type as §8 of [`torsor-duality.md`](torsor-duality.md).

Indeed (C)–(D), using only Hasse to make (C) a relative estimate, give
```math
\mathfrak R(T)=
 \frac{bR\, h_{n(T)}}{\sqrt2\,d^2(e^\gamma T)^r}
 \left(\int_T^{T+1}\mathcal P(t)^{-1}\,dt\right)(1+o_E(1)).          \tag{J}
```
A polynomial upper bound on $`\mathfrak R(T)`$ implies a polynomial upper bound on the integral since $`h_{n(T)}\ge1`$. By Jensen the moving unit average of $`\log\mathcal P`$ is bounded below by $`-O_E(1+\log T)`$. Put $`S(t)=\sum_{p^j\le e^t}A(p^j)/(jp^j)`$ with the traces of Frobenius powers and $`a_p^j`$ at bad primes. The difference of $`S(t)`$ and $`\log\mathcal P(t)`$ is bounded by Hasse and the bounded prime reciprocal sum on $`(e^{t/2},e^t]`$, the higher powers being absolutely summable. Thus $`C(1+T)+\int_T^{T+1}S(t)\,dt`$ is nonnegative for a suitable constant. For $`\Re z>1/2`$ its Laplace transform is
```math
C(z^{-1}+z^{-2})+\frac{e^z-1}{z^2}\log L(E,1+z)
       -\int_0^1 e^{zv}\int_0^v e^{-zt}S(t)\,dt\,dv.
```
The last term is entire. If the transform has positive abscissa $`\sigma`$, solving for the logarithm and exponentiating gives $`L(E,1+z)`$ throughout $`\Re z>\sigma`$. A zero at real $`z=\sigma`$ would make the transform tend to $`-\infty`$ from the right, impossible. Otherwise a local logarithm continues the transform across $`\sigma`$, contradicting Landau's positivity theorem. A Taylor disk from the right reaching past $`\sigma`$ would give convergence there by monotone summation of the exponential series against a nonnegative function. Hence the abscissa is nonpositive. Since $`e^z-1`$ has no zeros in $`\Re z>0`$, the exponential identity gives zero-freeness there. Reflection of the completed $`L`$-function proves elliptic RH.

Now apply the unit-interval theorem in §5 of the same torsor note with **analytic rank** $`\rho`$ and $`c_\rho=L^{(\rho)}(E,1)/\rho!`$ in place of $`r,c`$. The RH hypothesis has just been obtained. Thus
```math
\mathfrak R(T)\sim
 \frac{bR\,e^{\gamma(\rho-r)}}{d^2c_\rho}\,
         h_{n(T)} T^{\rho-r}.
```
If $`\mathfrak R(T)`$ tends to a positive finite limit, the ratios $`h_{n(T+1)}/h_{n(T)}`$ tend to one. They are positive integers by subgroup inclusion, so the orders stabilize. The levels are cofinal under divisibility and every torsor class is torsion by restriction to a splitting field followed by corestriction. Consequently the full Sha is finite. The exponent of $`T`$ must then vanish. The converse and the condition for value one follow from the last display.

**OPEN next step.** Obtain an arithmetic upper bound for the left count in (G) averaged over the indicated unit interval, with leading coefficient at most $`\sqrt2`$ times the corresponding split average. This would give $`h\le M_E`$. The opposite bound is also required. The local mark alone loses all information about which Selmer covers have a rational point. In fact with the simultaneous irreducibility condition the irreducible sum is exactly the same for each label. A proof must use information beyond the distribution of that mark.
