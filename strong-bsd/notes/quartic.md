# A quadratic divisor count without local separation

This is a refinement of [`divisor-count.md`](divisor-count.md) for a degree-two linear system. It uses the classical subspace theorem with finitely many places over $`\mathbb Q`$, the Mordell–Weil theorem and elementary lattice estimates. The error constant is ineffective. The counting theorem does not use an elliptic BSD or RH assumption.

## 1. Statement

Let $`C,L,S`$ be as in the divisor count, $`\deg L=2`$. The pencil gives a degree-two map $`f:C\to\mathbb P^1`$, identifying the target with the space of divisors in the pencil. One may additionally specify finitely many nonconstant finite maps $`g_i:X_i\to C`$ over $`\mathbb Q`$ from smooth projective geometrically integral curves. Count irreducible quadratic fibers $`D`$ over rational values of the parameter such that

* $`D`$ splits over the real numbers and $`\mathbb Q_p`$ for $`p\in S`$,
* the discriminant of its order away from $`S`$ satisfies $`\sqrt{\Delta^S(D)}\le B`$,
* all $`g_i^*D`$ are irreducible and reduced over $`\mathbb Q`$.

There are no separation cutoffs. For fixed data and $`B\ge2`$ the count is
```math
\boxed{\displaystyle
 N(B)=\frac{V_S}{4\zeta(2)}
          \prod_{p\in S}\frac{p}{2(p+1)}\ B
                   +O_\epsilon(B^{2/3+\epsilon}).}              \tag{1}
```
The splitting conditions refer to the original quadratic divisor. There is no assertion of complete local splitting of the higher covers. If $`K`$ is the quadratic field of $`D`$, its order away from $`S`$ is given by a conductor $`f_D^S`$ prime to all primes of $`S`$. Thus the actual bound is $`f_D^S\sqrt{|\operatorname{disc} K|}\le B`$, since $`S`$ splits in $`K`$. The count is of divisors, so a field can occur many times.

## 2. A height bound and a uniform estimate in dyadic intervals

Take the primitive pair $`(x,y)`$ up to simultaneous sign in a basis as in §2 of the divisor count. Its discriminant form $`F`$ is a squarefree binary quartic over $`\mathbb Q`$. Indeed the four branch points of the double cover are distinct by Riemann–Hurwitz and the degree, and they account for all four zeros of the form. For $`F(x,y)\ne0`$, the local splitting test is $`F(x,y)\in(\mathbb Q_v^\times)^2`$. Write $`W=S\cup\{\infty\}`$, $`H=\max(|x|,|y|)`$, and
```math
b_v(x,y)=\frac{|F(x,y)|_v}{\max(|x|_v,|y|_v)^4}.
```
By (3) of the divisor count,
```math
H^4\prod_{v\in W} b_v(x,y)=\Delta^S(D)\le B^2.     \tag{2}
```
On the local projective line $`b_v`$ is bounded above, and away from its finitely many zeros it is bounded below on compact subsets. Near each zero it is comparable to projective distance from that zero, since the roots are simple. Throughout we exclude the zeros themselves.

For every $`\eta>0`$ one has
```math
\prod_{v\in W} b_v(x,y)\gg_{\eta,F,S} H^{-2-\eta}.
                                                                    \tag{3}
```
Indeed at each place choose a closest local root where the value is small. Use its defining linear form and one independent coordinate form in the two-dimensional subspace theorem. Where the value is bounded below one can use the two coordinate forms. The product of the absolute values of the two forms, divided by the squared local max norm, is bounded by a fixed multiple of $`b_v`$ in either case. The forms have algebraic coefficients and there are only finitely many choices. The subspace theorem, in its normalized finite-place version, bounds that product from below by $`H^{-2-\eta}`$ outside finitely many rational directions, after adjusting the constant. Each exceptional direction contributes only a primitive pair up to sign, and nonzero values on them are absorbed in the constant. One can use a smaller exponent in the theorem to absorb fixed factors. Equations (2) and (3) give $`H\ll B^2`$, already taking $`\eta=1`$. In particular only $`O_{F,S}(\log B)`$ dyadic ranges per local factor can occur. No uniformity in $`S`$ is used.

In a box with $`R\le H<2R`$ and $`b_v\asymp d_v`$ for all $`v`$, the number of primitive directions is
```math
O_{F,S}\left(1+R^2\prod_{v\in W} d_v\right).
                                                                    \tag{4}
```
To see this, separate the finitely many possible root neighborhoods. At each finite place where $`d_p`$ is small the two primitive pairs in any such neighborhood have determinant divisible by $`p^{j_p}`$ with $`p^{j_p}\gg 1/d_p`$, by using a unit projective coordinate. At all remaining primes in $`S`$ use the trivial modulus one. Thus the absolute value of a nonzero determinant is $`\gg \prod_{p\in S}d_p^{-1}`$. On the real projective line the directions occupy finitely many intervals of angular length $`O(d_\infty)`$, while distinct directions have angular distance at least a constant times $`R^{-2}\prod_{p\in S}d_p^{-1}`$. This proves (4).

For $`R\ge B^{2/3}`$, (2) and (4) bound each box by $`O(1+B^2/R^2)`$. Summing over the logarithmically many ranges shows that all points above the cutoff $`R_0=B^{2/3}`$ contribute at most $`O_\epsilon(B^{2/3+\epsilon})`$.

## 3. Counting in the main box

At each $`p\in S`$ separate the integers $`e_p=v_p F(x,y)`$ and impose splitting, on primitive local vectors. For a fixed $`e_p`$ the allowed directions are a disjoint union of a bounded number of projective congruence balls of moduli $`p^{j_p}\asymp_{F,p}p^{e_p}`$. For $`e_p`$ bounded this follows by compactness and local constancy on the specified shell, taking $`j_p\ge1`$. For large $`e_p`$ use a unit chart and write the quartic as $`(t-\alpha)g(t)`$ near a simple local root, with the valuation and unit square class of $`g`$ constant there. Specifying the valuation and square class of $`t-\alpha`$ requires only a bounded number of digits beyond its valuation, also at 2. Changing the chart by homogeneous scaling does not affect the square class.

Put $`J=\prod_{p\in S}p^{e_p}`$. For each tuple of these balls the real region is
```math
\max(|x|,|y|)\le R_0,\qquad
                          0<F(x,y)\le B^2J.                       \tag{5}
```
Each local ball imposes a primitive linear congruence and a unit condition on the chart coordinate. The congruences define a sublattice of $`\mathbb Z^2`$ of index $`\prod p^{j_p}`$, and inclusion-exclusion for the unit conditions gives at most $`2^{|S|}`$ sublattices. The density at $`p`$ of that ball in the full local vector space is $`(1-p^{-1})p^{-j_p}`$.

For any sublattice of $`\mathbb Z^2`$, the count in a region (5) divided in length by $`d\le R_0`$ is the area divided by the lattice index, with error $`O_F(R_0/d+1)`$ uniform in the lattice, the cutoff and $`J`$. One proof slices parallel to a shortest vector of length $`\lambda\ge1`$. The spacing of the lines is at least $`\sqrt3\lambda/2`$ by reduction of a second basis vector. Each slice consists of a bounded number of intervals by the degree. The total variation of the slice length as a function of the transverse coordinate is $`O_F(R_0/d)`$. Indeed the boundary has length $`O_F(R_0/d)`$ by the line intersection bound for plane algebraic curves in a disk, including the straight sides. Equivalently split the boundary into a bounded number of monotone arcs in the rotated coordinates. Counting by intervals along each line and bounding the transverse Riemann sum error by this variation proves the assertion, also for strict inequalities and boundary lines.

Use Möbius inversion for divisibility by $`d`$ prime to $`S`$. The local conditions on the divided vector are unchanged. The sum of errors for a tuple of balls is $`O_{F,S}(R_0\log(2R_0))`$ and completing the density series costs $`O(R_0)`$. The nonzero rational quartic value at an integer pair of height $`\le R_0`$ has denominator bounded in terms of $`F`$ and numerator $`O_F(R_0^4)`$. Thus the number of valuation tuples to be counted is polylogarithmic. We may include all locally admissible tuples with $`J\le C_F R_0^4`$ for a sufficiently large fixed $`C_F`$, since each $`e_p`$ is bounded below.

To complete the main term to the unrestricted volume of §4 of the divisor count, use the continuous version of (4). In a dyadic height shell the real area times the local vector measures is $`O(R^2\prod_v d_v)`$, with no extra 1. All $`d_v`$ are bounded above. The sum of their products over dyadic boxes of product $`\le u\le1`$ is $`O_{F,S}(u(1+|\log u|)^{|W|})`$, by grouping by total dyadic depth. Thus completing the real region above $`R_0`$ costs $`O_\epsilon(B^2R_0^{-2} B^\epsilon)`$. Within the truncated real region, the omitted tuples $`J>C_F R_0^4`$ have total finite measure $`O_\epsilon(R_0^{-4+\epsilon})`$ by the same estimate, before multiplication by the area $`O(R_0^2)`$. After dividing by two for signs, the unrestricted volume is exactly (7) and (5) of the divisor count times $`B`$, for $`m=2`$. This proves (1) before the irreducibility conditions.

## 4. Simultaneous irreducibility

For each of the finitely many covers of the parameter line, including $`f`$ itself, the number of rational parameters of height at most $`R`$ with reducible or nonreduced fiber is $`O(R)`$. Here the constant depends on the cover. For clarity, take a Galois closure over $`\mathbb Q(t)`$. Outside the finite branch set, a specialization with nontransitive action on the sheets has decomposition group contained in a proper subgroup. It therefore gives a rational point of one of finitely many intermediate quotient curves of degree at least two over the line. Take their smooth projective normalizations. A quotient with a nontrivial constant field has no rational point. A genus-zero quotient with a rational point is a rational line, and for a map of degree $`e\ge2`$ the preimage points have ordinary multiplicative height $`O(R^{1/e})`$, giving $`O(R^{2/e})`$ possibilities. On a positive-genus quotient with a rational point use that point to embed the curve in its Jacobian. The logarithmic height of the image for a fixed symmetric ample divisor is $`O(1+\log R)`$, by ampleness of the pullback of $`\mathcal O(1)`$ from the parameter line and the height comparison on the curve. The Mordell–Weil lattice then gives at most a fixed power of $`1+\log R`$ possibilities. This proves the claim.

Use this bound in the box $`R\le R_0`$, and the bound in §2 beyond it without any irreducibility condition. This finishes (1).

## 5. All torsors of a prescribed exponent

For the pencil $`|2O|`$ on $`E`$, fix $`n\ge1`$ and choose one $`n`$-cover $`\pi_a:X_a\to E`$ above each $`a\in\mathrm{Ш}(E)[n]`$. This is a finite list by finite Selmer theory and does not require finiteness of the whole group. Include the primes dividing $`n`$ in $`S`$. By (1) we may require every $`\pi_a^*D`$ to be irreducible **for the same quadratic divisor $`D`$**, with no change of the main term. Each higher divisor is a single point of degree $`2n^2`$. Away from $`S`$ its order has discriminant
```math
\Delta^S(\pi_a^*D)=\Delta^S(D)^{n^2}.      \tag{6}
```
Indeed $`X_a`$ has local points. Locally the map is multiplication by $`n`$ followed by translation, both extending on the good model, with the composite finite étale of degree $`n^2`$ at primes outside $`S`$. The pullback order is finite étale over the original order, and its relative trace form is perfect. The discriminant formula in a tower, or the determinant of that trace form over the original semilocal order, gives (6). No maximality of the order is necessary.

Consequently the coefficient of $`B`$ in the count of labeled pullback divisors with $`(\Delta^S)^{1/(2n^2)}\le B`$, retaining the base splitting condition and simultaneous irreducibility, is
```math
|\mathrm{Ш}(E)[n]|\ \frac{V_S}{4\zeta(2)}
                    \prod_{p\in S}\frac{p}{2(p+1)} .              \tag{7}
```
Labels consist of the chosen torsor class and the base divisor. There is no division by an automorphism group or assertion that the resulting number fields are pairwise different. Although these higher divisors are irreducible, the construction is a pullback from a pencil. The resulting fields carry a distinguished quadratic subfield, and the coefficient has a single power of the local volume.

Formula (7) gives the numerator of the comparison after removal of its known scalar factor, using actual irreducible divisors and one discriminant bound. As in (9) of the divisor count, one still needs to compare it to the squared rational-point sum at the relevant scale. Neither the power-saving error for fixed data nor the simultaneous irreducibility supplies that comparison.

## 6. Numerical check with the height box retained

The C++20 calculation [`quartic-check.cc`](../checks/quartic-check.cc) uses $`E:y^2=x^3-x`$, $`|2O|`$, $`F(a,b)=4ab(a-b)(a+b)`$ and $`S`$ consisting of the primes through the displayed bound. At odd primes the defining equation is a smooth model and the integral trace discriminant for the fiber is $`4ab(a-b)(a+b)`$ in one of the two primitive charts, up to a fourth power of a unit. The period is $`\mathrm B(1/4,1/2)`$ by integrating the minimal differential, $`n_2=2`$ and $`c_2=2`$. For the last assertion, the points outside the subgroup of nonsingular reduction are those with odd integral $`x`$. Translation by $`(1,0)`$ takes all of them to nonsingular reduction since $`x`$ changes to $`1+2/(x-1)`$, with the origin as the image at $`x=1`$.

The check enumerates the box $`H\le B^{2/3}`$, using $`x\mapsto-1/x`$ to identify the two real split regions and counting both. For $`B=120^3=1{,}728{,}000`$, the counts were as follows.

| Largest prime | Exact count in box | Approximate model in box | Exact count divided by **unrestricted** main term |
|---:|---:|---:|---:|
| 2 | 869346 | 866394 | 0.94684 |
| 3 | 352546 | 350788 | 0.76794 |
| 5 | 175870 | 174411 | 0.57464 |
| 7 | 58620 | 57962 | 0.38307 |

Here is how the box model was computed. For $`f=F/4`$, put $`k_p=v_p(f)/2`$ on the split primitive locus. In the local integral the measure of a shell is weighted by $`p^{k_p}`$. Common factors disappear when normalizing to probability. At odd primes the resulting weights for $`k=0`$ and $`k\ge1`$ are
```math
\frac{(p-1)(n_p-4)}{2p^2},\qquad 2(1-1/p)^2p^{-k}
```
by counting unit squares and the four simple root lines. At 2 the weights are zero for $`k=0`$, $`2^{-k}/8`$ for $`k=1`$, and $`3\cdot2^{-k}/8`$ for $`k\ge2`$. To see this, when exactly one coordinate is even the valuation of that coordinate must be $`2k`$, and one in four odd units gives a square after rescaling. When both are odd, one of $`a-b,a+b`$ has valuation 1 and the other $`2k-1\ge3`$, again with one in four units allowed. The second case adds twice the mass of the first for $`k\ge2`$.

Average over these independent normalized weights. For $`\tau=B^{1/3}/\prod_{p\in S}p^{k_p}`$, the real fraction retained in the box is
```math
\frac{\int_0^1\min(\tau,(z(1-z^2))^{-1/2})\,dz}
                 {\int_0^1(z(1-z^2))^{-1/2}\,dz},
```
by using $`z=b/a`$ in $`a>b>0`$ and integrating radially. The program approximates this integral after the substitution $`z=\sin^2\theta`$, truncating local depths at 48. The box predictions are numerical approximations. No estimate for the omitted rational pairs is inferred from this experiment.
