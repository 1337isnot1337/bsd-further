# Counting divisors with a character on the intersection of their components

Working note. I use the geometric normalization and elementary counting argument of [`divisor-count.md`](divisor-count.md), §§1–4. The main comparison is (10) in §7. It compares the raw coefficients of $`B`$ using the **full order discriminant of the whole divisor** outside the fixed set of bad primes. The irreducible side marks local roots. The other side counts a character at the intersection with a rational component. All degree-dependent factors cancel up to a product $`1+O(e^{-t})`$. Section 6 gives a second version with two irreducible factors of nearly equal degree. The independent arithmetic estimate required for strong BSD remains open.

## 1. Two degree comparisons

Take an everywhere locally soluble genus-one curve $`C/\mathbb Q`$ with Jacobian $`E`$. Let $`S`$ contain the bad primes of $`E`$, write $`W=S\cup\{\infty\}`$, and use the minimal absolute differential $`\mu_v=|\omega|_v`$ at every place. Put
```math
V_S=\prod_{v\in W}\mu_v(C(\mathbb Q_v)),\qquad
 k_{j,S}=\frac{1}{j\,\zeta(j)(j!)^{|W|}}
                      \prod_{p\in S}\frac{1-p^{-1}}{1-p^{-j}} .
```
For a reduced rational effective divisor $`D`$ put $`H(D)=\sqrt{\Delta^S(D)}`$ in the order convention of the divisor count. Thus at each $`p\notin S`$ use the schematic closure on the smooth proper good model, including all gluing between distinct components.

For disjoint rational effective divisors $`A,D`$, form the finite ring
```math
T(A,D)=\prod_{p\notin S} H^0(\overline A_p\cap\overline D_p,\mathcal O),
 \qquad I(A,D)=|T(A,D)|.
```
The product uses just the nonempty intersections. For no intersections take the zero ring of cardinality one. Count triples $`(A,D,\chi)`$, where $`\chi`$ is an additive character of this ring with values in $`\mathbb Q/\mathbb Z`$. There are exactly $`I(A,D)`$ choices for the character. All counts use
```math
H(A+D)\le B.                            \tag{1}
```
At each place of $`W`$ impose splitting and distinctness of **all** the points in the union. First use compact boundary-zero restrictions inside this open locus on the variable linear systems, and exhaust the locus after the limit $`B\to\infty`$. Disjointness and reducedness are required over $`\mathbb Q`$ as well.

Fix $`a\ge1,\ n\ge2,\ m=a+n`$ and a rational line bundle $`M`$ of degree $`n`$ on $`C`$.

* Fix a reduced rational $`A`$ of degree $`a`$, split and distinct at $`W`$. Count irreducible $`D\in|M|`$ and characters as above. Denote the count by $`N_A(B,\mathcal U)`$. Then
```math
\boxed{\displaystyle
 \lim_{\mathcal U\uparrow}\lim_{B\to\infty}\frac{N_A(B,\mathcal U)}B
           =\frac n m\,\frac{k_{n,S} V_S^{n-1}}{H(A)} .}          \tag{2}
```
For a rational point $`A=P`$ one has $`H(P)=1`$.

* Now let $`a\ge2`$ and let $`A`$ also vary, through irreducible divisors in a fixed rational linear system $`|L|`$ of degree $`a`$. The two factors are labeled. Their degrees will be distinct in the application. For this count $`N_{L,M}(B,\mathcal U)`$ one has
```math
\boxed{\displaystyle
 \lim_{\mathcal U\uparrow}\lim_{B\to\infty}
                  \frac{N_{L,M}(B,\mathcal U)}{B\log B}
          =\frac{a n}{m^2}\, k_{a,S} k_{n,S}\,V_S^{m-2}.}         \tag{3}
```
A single free radial parameter in the two section heights gives the logarithm. The order of limits in both formulas permits the restrictions to depend on the fixed arithmetic data.

## 2. The resultant and the discriminant

At a good prime outside $`S`$, the defining equations of $`\bar A,\bar D`$ are nonzerodivisors with no common component on the regular surface. Their product defines the closure of $`A+D`$. The union sequence on the finite schemes gives
```math
0\longrightarrow \mathcal O_{\bar A+\bar D}
 \longrightarrow \mathcal O_{\bar A}\oplus\mathcal O_{\bar D}
 \longrightarrow \mathcal O_{\bar A\cap\bar D}\longrightarrow0.
```
Indeed their ideal intersection equals the product, by regularity and the absence of a common prime divisor. The last map subtracts the restrictions. Taking sections and using the index-squared law for the trace discriminant gives
```math
H(A+D)=H(A)H(D)I(A,D).                       \tag{4}
```

Use bases of the full lattices of sections away from $`S`$ as in §2 of the divisor count. With $`D`$ represented by a primitive vector $`y`$, restriction of its section to $`\bar A`$ acts by multiplication from $`\mathcal O_{\bar A}`$ to $`M|_{\bar A}`$. For fixed $`A`$ choose bases of the two section lattices over $`\mathbb Z[1/S]`$, using the good models as there. The determinant gives a homogeneous polynomial $`R_A(y)`$ of degree $`a`$. At every $`p\notin S`$ the cokernel has length $`\operatorname{length}_{\mathbb Z_p} T(A,D)_p`$, by tensoring the intersection with the invertible sheaf on the finite scheme.

For two moving divisors write $`x,y`$ for the primitive vectors of $`A,D`$. There is a simultaneous resultant $`R(x,y)`$ of bidegree $`(n,a)`$ with the same local length property. Here are details to fix the integral constant. Over the open set of nonzero $`x`$ in the section space of $`L`$, use the universal divisor $`A_x`$. For either $`B_0=M`$ or $`B_0=\mathcal O_C`$ the sequence
```math
0\to B_0 L^{-1}\xrightarrow{x} B_0
                      \to B_0|_{A_x}\to0
```
identifies the determinant of the sections on $`A_x`$ with the fixed line
```math
\det R\Gamma(B_0)\otimes(\det R\Gamma(B_0 L^{-1}))^{-1}.
```
Here $`\det R\Gamma`$ means the determinant in degree zero tensored with the inverse determinant in degree one. Take the ratio for $`M`$ over $`\mathcal O_C`$ and choose a generator of the resulting fixed determinant lattice away from $`S`$. At $`p\notin S`$ use the integral cohomology complexes of the extensions on the good model. These complexes are perfect over $`\mathbb Z_p`$, since cohomology is finite and bounded over a discrete valuation ring. Their determinant lattices agree with a spread at almost all primes and hence specify a free rank-one lattice over $`\mathbb Z[1/S]`$. The same exact triangles apply there for primitive $`x`$, including if a degree-zero bundle becomes trivial on a special fiber. This avoids any assumption of base change for individual cohomology groups of that bundle.

The determinant of multiplication by $`y`$ in the chosen ratio is regular for nonzero $`x`$, and extends across zero since $`a\ge2`$. Its degree in $`y`$ is $`a`$. For its degree in $`x`$, replacing $`x`$ by $`c x`$ identifies the new exact sequence with the old one by multiplication by $`c`$ on the first term and the identity on the other two. In the displayed fixed line the determinant coordinate of a fixed section determinant therefore scales by $`c^{\chi(B_0 L^{-1})}`$. The difference of these Euler characteristics for the two choices of $`B_0`$ is $`n`$. This proves the claimed bidegree. At integral primitive pairs the determinant lattice construction and the cokernel computation give the exact local length. In either case the product formula now gives
```math
I(A,D)=\prod_{v\in W}|R|_v,                    \tag{5}
```
using $`R_A`$ for the first case. Multiplying a chosen generator by a unit away from $`S`$ has no effect on (5).

## 3. Counting at fixed local separation

Write $`\mathcal D_M(y)`$ for the discriminant polynomial of the section of $`M`$, and use the projective density
```math
d\sigma_{M,v}=|\mathcal D_M|_v^{-1/2}\,dt
```
in a chart with one coordinate equal to one, using product Haar measure in the other coordinates. Use $`\sigma_{L,v}`$ similarly. By §§3–4 of the divisor count the total $`\sigma_{M,v}`$ on the split distinct locus is $`\mu_v(C(\mathbb Q_v))^{n-1}/n!`$.

**One moving divisor.** For a fixed tuple of primitive vectors at $`S`$ write
```math
d_S(y)=\prod_{p\in S}|\mathcal D_M(y)|_p^{1/2},\qquad
 r_S(y)=\prod_{p\in S}|R_A(y)|_p .
```
These functions take finitely many positive values on the restrictions. In a real projective chart write the section as $`u y`$, with $`y`$ now the normalized chart vector. The radial bound from (1), (4) and (5) is
```math
|u|^m\le\frac{B}{H(A)d_S r_S
                        |\mathcal D_M(y)|_\infty^{1/2}|R_A(y)|_\infty}.
```
The weight from the number of characters is $`|u|^a |R_A(y)|_\infty r_S`$. Multiplying by the Jacobian $`|u|^{n-1}`$ gives radial power $`m-1`$. Integration cancels both resultant factors, giving
```math
\frac{2B}{mH(A)d_S}\, d\sigma_{M,\infty}.
```
The compact restrictions keep all denominators bounded away from zero on the normalized charts. Thus dilation by $`B^{1/m}`$ and ordinary weighted Riemann summation give this main term at fixed congruences. The weight divided by $`B^{a/m}`$ stays bounded on the rescaled region. As in the divisor count one may approximate the $`p`$-adic restrictions by finite congruences and impose primitivity away from $`S`$ by a convergent sieve, since $`n\ge2`$. The $`p`$-adic integrations of $`d_S^{-1}`$ over the primitive vectors give $`(1-p^{-1})d\sigma_{M,p}`$ in each chart. After dividing by the two signs, the only change from (7) of the divisor count is the factor $`n/(mH(A))`$.

**Two moving divisors.** Use chart vectors $`x,y`$ and real radial variables $`u,w`$, so the sections are $`ux,wy`$. For the primitive representatives at $`S`$ put
```math
d_S=\prod_{p\in S}|\mathcal D_L(x)\mathcal D_M(y)|_p^{1/2},
 \qquad r_S=\prod_{p\in S}|R(x,y)|_p .
```
At the real place set $`d_\infty=|\mathcal D_L(x)\mathcal D_M(y)|_\infty^{1/2}`$, $`r_\infty=|R(x,y)|_\infty`$ in the normalized charts. Each of the four functions has positive upper and lower bounds depending on the compact restrictions. Using charts partitioned by a largest coordinate, every integral pair has $`|u|,|w|\ge1`$. Write $`U=|u|^m,\ Z=|w|^m`$. Including the two real Jacobians and the weight $`I`$, radial integration over both signs gives
```math
\frac{4 r_\infty r_S}{m^2}
     \int_{\substack{U,Z\ge1\\ UZ\le B/(d_\infty d_S r_\infty r_S)}}
             dU\,dZ
  =\frac{4 B\log B}{m^2 d_\infty d_S}+O_{\mathcal U}(B).
```
Indeed the integral with upper product $`Y\ge1`$ is $`Y\log Y-Y+1`$. The local projective measures left after cancellation are again the separate discriminant densities.

Here are details for passage from this integral to lattice sums. Partition $`|u|`$ and $`|w|`$ into dyadic intervals starting at 1. In a box of respective lower ends $`U_0,W_0`$ the count with character weight is
```math
O_{\mathcal U}(U_0^m W_0^m),
```
by bounding the numbers of vectors by $`O(U_0^a W_0^n)`$ and the resultant by $`O_{\mathcal U}(U_0^n W_0^a)`$. Only boxes with $`(U_0W_0)^m\ll_{\mathcal U}B`$ occur. The boxes with either lower end at most $`B^\epsilon`$ contribute at most $`O_{\mathcal U}(B+\epsilon B\log B)`$ for $`0<\epsilon<1/(2m)`$, by a geometric sum in the other coordinate. The same bound holds for the integral.

In each remaining box rescale the two vector blocks separately to fixed unit boxes. The weighted Riemann error at fixed congruences is $`o(U_0^m W_0^m)`$ uniformly, since both scales tend to infinity. For the varying threshold $`B/(U_0W_0)^m`$ uniformity follows by monotonicity and a finite grid in the threshold. The threshold distribution is continuous because the joint height on each radial ray is homogeneous of positive degree, with no zero on the restricted unit boxes. Its range is bounded there. Boundary-zero local domains can be approximated as before. Imposing primitivity outside a finite set costs at most
```math
O_{\mathcal U}\!\left(U_0^m W_0^m
                     \sum_{p>Y}(p^{-a}+p^{-n})\right)
```
for the omitted common prime divisors $`p>Y`$ in either vector separately, by counting nonzero multiples in boxes. Summing the errors, taking $`B\to\infty`$, enlarging the finite sieve and letting $`\epsilon\downarrow0`$ justifies the integral calculation.

The signs now cost 4, and the primitive local integrals give a factor $`1-p^{-1}`$ per vector at each $`p\in S`$. Each vector has its own primitive density away from $`S`$. Thus relative to the product of the two individual constants the radial change is exactly $`an/m^2`$.

**Irreducibility and local exhaustion.** In both arguments the limiting densities at any fixed finite set of additional good primes are those of independent uniform primitive vectors, independently in each moving block. This follows from the same fixed-congruence calculation since all height and weight factors in (4)–(5) use just $`W`$. Consequently the auxiliary irreducibility sieve of §4 of the divisor count applies to each block. The contribution of a reducible moving block vanishes in the leading coefficient by a union bound. At the places in $`W`$, coincidence with any fixed root has measure zero under the root parametrization, since each individual root has an atomless marginal when the moving degree is at least two. The same applies to coincidences across the two moving systems by product integration. Exhausting the restrictions therefore recovers the full local volumes, proving (2) and (3).

## 4. A direct comparison with marked roots of irreducible divisors

Fix $`A`$ as in (2). In the degree-$`m`$ linear system of $`M(A)`$, count irreducible $`D'`$ with $`H(D')\le B`$. At each $`v\in W`$ give $`D'`$ the multiplicity equal to the number of ordered choices of $`a`$ distinct roots in a prescribed boundary-zero set $`U_v\subset C(\mathbb Q_v)^a`$. The choices at different places are independent. Take the same local splitting and exhaustion limits as before. Let $`J(U)`$ be the resulting coefficient of $`B`$ with these multiplicities. Then
```math
\boxed{\displaystyle
 \frac{J(U)}{k_{m,S}\big(m!/(m-a)!\big)^{|W|}}
        = V_S^{n-1}\prod_{v\in W}\mu_v^{\otimes a}(U_v).}         \tag{6}
```
Indeed on the ordered split space the first $`m-1`$ roots range independently with measure $`\mu_v^{\otimes(m-1)}`$ by (4) of the divisor count. The last root is fixed by their sum. By symmetry each ordered selection of $`a\le m-1`$ roots contributes the same integral. This proves (6) first with the separation restrictions exhausted, using boundedness of the multiplicities in the limit.

In particular take the $`U_v`$ to be neighborhoods of local orderings of $`A`$ of positive product measure. Dividing (6) by that product and multiplying by $`n k_{n,S}/(m H(A))`$ gives exactly the incidence coefficient in (2). This is an identity of limiting densities for arbitrary neighborhood sizes with boundary zero. It compares distinct types of divisors without moving an incidence condition through a zero-measure locus at fixed $`B`$.

## 5. Requiring a perfect pairing

One can restrict to characters for which the pairing
```math
T(A,D)\times T(A,D)\longrightarrow\mathbb Q/\mathbb Z,
                     \qquad (x,y)\longmapsto\chi(xy)
```
is perfect. For $`A=P`$ rational this means a faithful additive character of the cyclic intersection group. In (2) with $`A=P`$, and in (3) with both factors moving, the restricted coefficient is the original coefficient times an Euler product $`\prod_{p\notin S}\rho_p`$. In both cases
```math
0\le 1-\prod_{p\notin S}\rho_p
                       \ll\sum_{p\notin S}p^{-2}                 \tag{7}
```
with an absolute constant independent of the two degrees. The counting limits precede any variation in the degrees.

**Finite rings.** At every closed point $`x`$ of the intersection, the local ring $`T_x`$ is an Artinian complete intersection in a two-dimensional regular local ring $`R_x`$. Indeed the two divisors are locally cut out by a system of parameters whenever they meet. The socle of $`T_x`$, its subspace killed by the maximal ideal, has dimension one over the residue field $`k(x)`$. To see this, compute $`\operatorname{Tor}^{R_x}_2(T_x,k(x))`$ by the Koszul complex on the two divisor equations, obtaining $`k(x)`$, and then by the Koszul complex on regular parameters of $`R_x`$, obtaining the socle. Every nonzero ideal contains this socle by nilpotence of the maximal ideal. The pairing has a nonzero radical exactly when the kernel of $`\chi`$ contains a nonzero ideal. Thus on $`T_x`$ perfection means that $`\chi`$ is nontrivial on the socle. Restriction of additive characters to the socle is onto since $`\mathbb Q/\mathbb Z`$ is divisible. The fraction of perfect characters is therefore
```math
\prod_{x\in\operatorname{Supp} T(A,D)}
                                     (1-|k(x)|^{-1}).
```
In particular this fraction only tests the common closed points after reduction. The intersection lengths already enter the count through $`I`$.

**Local averages.** Define $`\rho_p`$ to be the mean of the local product of these factors under uniform projective reductions of each moving section at $`p`$, independently. With a fixed rational point $`P`$ the probability that the moving divisor contains its reduction is $`(p^{n-1}-1)/(p^n-1)`$ by Riemann–Roch. Thus
```math
\rho_p=1-\frac{p^{n-1}-1}{p(p^n-1)}.
```
For two moving divisors and a closed point of degree $`d`$, a uniform section of a degree-$`j`$ system contains the point with probability at most $`p^{-d}`$ for $`d<j`$, at most $`p^{1-d}`$ for $`d=j`$, and zero for $`d>j`$. Indeed the relevant subspace has dimension $`j-d`$, at most one, or zero respectively. There are at most $`4p^d/d`$ closed points of degree $`d`$ by Hasse. For $`d=1`$ use both bounds $`p^{-1}`$ and the loss $`p^{-1}`$ per common point. For $`d\ge2`$ use both bounds $`p^{1-d}`$ and the loss $`p^{-d}`$. Hence
```math
0\le1-\rho_p
                     \le 4p^{-2}+4\sum_{d\ge2} p^{2-2d}/d
                     \ll p^{-2}.
```
Independence across every fixed finite list of primes was proved in §3.

**Passing to all primes.** For this step keep the degrees, all models and all local restrictions fixed. In (3) retain first only boxes with $`U_0,W_0>B^\epsilon`$. For primes $`Y<p\le B^\epsilon`$, a specified common rational point modulo $`p`$ imposes one nontrivial linear condition on each vector, since both systems are basepoint free on the special fiber. In enclosing boxes, each condition costs a factor $`O_{a,n}(1/p)`$ by solving for one coordinate, as both sides are at least $`p`$. There are $`O(p)`$ rational points and each costs an additional fraction $`1/p`$ of the characters when present. For points of higher degree the loss is at most $`\min(a,n)/p^2`$ per pair of sections since the reductions of primitive sections have finite divisors of the given degrees. Using the uniform weight bound of §3, the resulting total loss per box is
```math
O_{\mathcal U,a,n}\left(
                        U_0^m W_0^m\sum_{p>Y}p^{-2}\right).
```
For larger primes use $`I\le B`$ by (4) and the integrality of the individual heights. At most $`1/\epsilon`$ primes above $`B^\epsilon`$ divide $`I`$, and their total relative loss is $`O_{a,n,\epsilon}(B^{-\epsilon})`$. The corner boxes can be discarded as before. In (2) with $`A=P`$ use the single enclosing box of side $`O_{\mathcal U}(B^{1/m})`$, $`0<\epsilon<1/m`$, and the one linear condition at the fixed reduction of $`P`$. This gives the same convergent tail. Taking $`B\to\infty`$, enlarging $`Y`$ and then removing the corner cutoff justifies the product under the count. The estimate uniform in the degrees in (7) now follows from the local averages, without a uniform lattice-counting error.

## 6. Replacing the comparison in §5 of the divisor count

Let $`m\ge3`$. Denote by $`A_m(S)`$ the normalized sum of the irreducible degree-$`m`$ counts on one degree-$`m`$ linear system on each torsor in $`\mathrm{Ш}(E)[m]`$, as in §5 of [`divisor-count.md`](divisor-count.md). The existence of those systems uses local solubility and the Brauer local-global principle. For $`P\in E(\mathbb Q)`$, use
```math
w_t(P)=\mathbf1_{H_E(P)\le t^2}
            \exp\!\left(-\frac{\pi H_E(P)}{e^\gamma t}\right),
       \qquad Z(t)=\sum_P w_t(P)
```
with $`H_E`$ the canonical logarithmic $`x`$-height. All sums over rational points below are finite at fixed $`t`$.

**One rational component.** Take $`A=P`$, $`n=m-1`$, and the residual linear system on $`E`$ with sum $`Q-P`$, that is, the system of $`(n-1)[O]+[Q-P]`$. The union has sum $`Q`$. Count the pairs of the whole degree-$`m`$ divisor and the additive character of the intersection with its rational component. Its rational point is intrinsic because the other component is irreducible of degree at least two. Divide the coefficient of $`B`$ in (2) by $`\frac{m-1}{m}k_{m-1,S}`$. Sum with weights $`w_t(P)w_t(Q)`$ to obtain $`D_m^{(1)}(S,t)`$. Only the trivial torsor could contribute here.

**Two moving components.** For $`4\mid m`$ with $`m\ge8`$, take
```math
a=m/2-1,\qquad n=m/2+1.
```
The degrees are distinct, at least two and coprime. A torsor admitting both rational effective divisors has class killed by both $`a`$ and $`n`$ and hence is trivial. Equivalently, a Bézout combination of the divisors has degree one, giving a rational point by Riemann–Roch. On $`E`$ take the respective systems of $`(a-1)[O]+[P]`$ and $`(n-1)[O]+[Q]`$. The factors and their two sums are uniquely determined by the union. Divide the coefficient of $`B\log B`$ in (3) by $`\frac{an}{m^2} k_{a,S} k_{n,S}`$, and sum with weights $`w_t(P)w_t(Q)`$ to get $`D_m^{(2)}(S,t)`$. Every component of such a divisor has degree tending to infinity with $`m`$.

With all additive characters, (2)–(3) give
```math
A_m(S)=|\mathrm{Ш}(E)[m]|V_S^{m-1},\qquad
  D_m^{(1)}(S,t)=D_m^{(2)}(S,t)=Z(t)^2 V_S^{m-2}.                 \tag{8}
```
The equality with the two-component count uses its stated range of degrees. For perfect pairings only, either $`D_m^{(j)}`$ is multiplied by a factor in $`[1-O(\sum_{p\notin S}p^{-2}),1]`$ by (7), uniformly in $`m,t`$.

Take $`S(t)`$ to consist of all primes through $`e^t`$ and the bad primes. Use the rank, finiteness and analytic inputs in §5 of the divisor count. For any sequence $`m=m(T)`$ through factorials tending to infinity, and the smooth probability test $`\phi`$ supported in $`(1,2)`$ there, either $`j=1,2`$ gives
```math
\lim_{T\to\infty}\int_1^2\phi(v)
       \log\!\left(\frac{A_m(S(Tv))}
           {\sqrt2\,D_m^{(j)}(S(Tv),Tv)}\right)dv
      =\log\!\left(
       \frac{\Omega_E R_E\,|\mathrm{Ш}(E)|\prod_p c_p(E)}
                    {d_E^2 C_E}\right).                          \tag{9}
```
Here $`R_E`$ is the regulator in the stated height convention, $`d_E`$ the torsion order and $`C_E=L^{(r)}(E,1)/r!`$ for $`r=\operatorname{rank}E(\mathbb Q)`$. Equation (9) is immediate from (8) and the smoothed product in that note. It holds also for perfect pairings because the change in the logarithm is $`O(e^{-T})`$ uniformly over the integration interval.

Both alternatives now use the same definition of the full discriminant as the irreducible side. The character multiplicities and the logarithm in the two-moving-factor count enter through the radial integrals. We next give a version of the single-rational-component comparison in which the counting constants cancel directly.

## 7. Comparing raw counts at a fixed discriminant convention

Fix $`S_0`$ to be the set of bad primes, $`W_0=S_0\cup\{\infty\}`$, $`G_t=\{p\le e^t:p\notin S_0\}`$ and $`S(t)=S_0\cup G_t`$. Take any $`m\ge3`$ and $`t>0`$. In both counts now use $`\sqrt{\Delta^{S_0}}\le B`$, and require complete local splitting with the same separation convention only at $`W_0`$. Take the raw coefficients of $`B`$ in the same order of limits as before.

* For the irreducible count choose one rational degree-$`m`$ system on each torsor in $`\mathrm{Ш}(E)[m]`$. Mark one root at each place in $`W_0`$. At each $`p\in G_t`$ mark one **distinct rational point of the reduced support** of the divisor on the good special fiber. A multiple zero counts once as a choice. All marks are independent and part of the counted object. Denote the summed coefficient by $`\mathfrak A_m(t)`$.
* On $`E`$ take degree-$`m`$ divisors with rational component $`P`$, irreducible residual component of degree $`m-1`$, and total sum $`Q`$. Count an additive character of the intersection with $`P`$ as in (2), including all primes outside $`S_0`$. Use the weights $`w_t(P)w_t(Q)`$ of §6. Denote the coefficient by $`\mathfrak D_m(t)`$. The rational component already supplies a distinguished point at every place.

Then
```math
\boxed{\displaystyle
  \frac{\mathfrak A_m(t)}{\mathfrak D_m(t)}
   =\frac{|\mathrm{Ш}(E)[m]|\,V_{S(t)}}{Z(t)^2}\,
       \prod_{\substack{p>e^t\\p\notin S_0}}
                   \frac{1-p^{-m}}{1-p^{1-m}}.}                   \tag{10}
```
The final product is $`1+O(e^{-t})`$ uniformly in $`m\ge3`$. The finite-level formula uses no hypotheses about analytic ranks or the finiteness of the whole Sha. Each $`\mathrm{Ш}(E)[m]`$ is finite by finite descent.

**Proof.** Write $`N_p=\#E(\mathbb F_p)`$ at good primes. At any fixed rational point of the good special fiber the probability of a zero in the uniform projective reduction is $`(p^{m-1}-1)/(p^m-1)`$, by the codimension-one evaluation condition. There are $`N_p`$ such points on the torsor since it has a local point. Thus the expected number of marks is exactly
```math
\frac{N_p}{p}\,\frac{1-p^{1-m}}{1-p^{-m}} .
```
This is a bounded function of the projective reduction at each fixed $`p`$, so the fixed-congruence calculation and auxiliary irreducibility sieve apply including the marks. Each place of $`W_0`$ supplies $`m`$ choices. Consequently, writing $`V_0=V_{S_0}`$,
```math
\begin{aligned}
 \mathfrak A_m(t)&=|\mathrm{Ш}(E)[m]|\,m^{|W_0|} k_{m,S_0} V_0^{m-1}
                \prod_{p\in G_t}\frac{N_p}{p}
                            \frac{1-p^{1-m}}{1-p^{-m}},\\
 \mathfrak D_m(t)&=\frac{m-1}{m}\, k_{m-1,S_0} V_0^{m-2} Z(t)^2 .
 \end{aligned}
```
The ratio of the counting constants is
```math
\frac{m^{|W_0|} k_{m,S_0}}{((m-1)/m)k_{m-1,S_0}}
           =\prod_{p\notin S_0}\frac{1-p^{-m}}{1-p^{1-m}} .
```
The primes in $`G_t`$ cancel in this product and $`V_0\prod_{p\in G_t}(N_p/p)=V_{S(t)}`$, proving (10). Each remaining factor differs from one by $`O(p^{-2})`$, giving the stated tail bound.

Under the hypotheses of (9), the same right side as in (9) is therefore
```math
\lim_{T\to\infty}\int_1^2\phi(v)
       \log\!\left(\frac{\mathfrak A_{m(T)}(Tv)}
                    {\sqrt2\,\mathfrak D_{m(T)}(Tv)}\right)dv.
```
In this version there is no change to the discriminant cutoff when $`t`$ grows, and the only growing local requirements are the good-prime root marks on the irreducible side. The integrations and character sums establish (10) exactly. They give no independent reason for the last log average to vanish.

## 8. Optional removal of the small Euler product

The ordinary marks in (10) suffice for the limit. There is also a finite rule for giving extra marks to the rational-component side if an exact equality without the tail at each $`t`$ is desired. This rule uses **all** additive characters.

Put $`n=m-1`$, let $`D`$ be the residual divisor of sum $`Q-P`$, and take $`p>e^t`$ good. Allow a binary mark at $`p`$ when both of the following hold.

1. The reduction of $`D`$ is exactly the reduction of
```math
(n-1)[P]+[Q-nP].
```
This specifies a single element of its projective system, since the sums agree. Repeated points in this target are allowed.
2. The character on $`T(P,D)`$ is trivial on its subgroup of order $`p`$.

The first condition forces $`p\mid I(P,D)`$. The ring $`T(P,D)`$ is a quotient of the base ring $`\mathbb Z[1/S_0]`$, since the fixed component is a section, and its additive group is cyclic. Thus the second condition is well-defined, and only finitely many primes can qualify for a given divisor. Each qualifying prime doubles the number of choices.

For any fixed list of these primes the limiting mean multiplier is the product of
```math
1+\frac{p-1}{p^n-1}\cdot\frac1p
                   =\frac{1-p^{-m}}{1-p^{1-m}} .
```
Indeed the first probability is the reciprocal of the projective space size and the second uses uniform characters of a cyclic group. At different primes the character conditions are independent at fixed divisor, and the first conditions are independent in the limiting count by §3.

To justify the unbounded list, first fix $`t,m,P,Q`$ and compact restrictions. Write $`X=B^{1/m}`$. The weighted count without extra marks has vectors of size $`O(X)`$ and character multiplicity $`O(X)`$. After averaging the extra binary choices over the characters, the expected multiplier is the product of $`1+1/p`$ over primes satisfying condition 1 in the specified range. Dropping primes above $`Y`$ loses at most
```math
\sum_{\substack{d>Y\\d\mid I(P,D)}}\frac1d
```
by expanding the product. Each such $`d`$ divides the nonzero value of a fixed integral linear form in the vector of $`D`$, obtained by clearing denominators in $`R_P`$. In particular $`d\ll X`$. The number of vectors in the box satisfying this divisibility is $`O(X^n/d)`$ uniformly for $`d\ll X`$, by solving in a coordinate with fixed nonzero coefficient and bounding the gcd with $`d`$ by the absolute coefficient. The total loss is $`O(X^{n+1}\sum_{d>Y} d^{-2})=O(B/Y)`$. Constants here may depend on the fixed data. Thus the extra marks give precisely the product in (10) as a multiplier on $`\mathfrak D_m(t)`$, removing it from the ratio. This adjustment to the finite-count convention adds no estimate for the unresolved arithmetic comparison.

## 9. Scope of checks

For $`y^2=x^3-x`$ I enumerated all projective sections in $`|m[O]|`$ at $`p=3,5,7,11,13`$, $`3\le m\le6`$ with $`p^{m-1}\le20000`$. These 17 systems gave 48,543 sections. The mean number of distinct rational zeros, including the point at infinity when the leading pole coefficient vanishes, agreed exactly with the expression in §7. I also enumerated all 80,200 characters of cyclic groups of orders 1 through 400 in total. The faithful fractions and the mean binary multipliers in §8 with every prime divisor eligible agreed with the finite products. These checks concern local factors only. The asymptotic arguments are self-checked and have no independent or formal verification here.
