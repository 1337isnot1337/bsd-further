# Divisibility of split Heegner moments and the elementary divisors of Sha

> This is an unreviewed proposal. The finite divisibility claim and the interpolation assumptions in section 7 have separate roles. Equality in the argument about the elementary divisors requires the latter assumptions.

This is a proposed arithmetic argument over an imaginary quadratic field. The finite divisibility result uses the Kummer complexes and duality described in §2 below. Its proof uses neither a leading-term formula nor a comparison with the analytic series. The equality in §7 needs the additional integral unit comparison stated there. Neither result evaluates the complex leading coefficient. The mixed deformation and scalar arguments need independent checking.

## 1. The finite test

Let $`E/\mathbb Q`$ have conductor $`N_E`$, let $`K`$ be imaginary quadratic with units $`\{\pm1\}`$, and take an odd prime $`p`$ of good reduction. Assume the primes dividing $`pN_E`$ split in $`K`$ and $`E[p]`$ is absolutely irreducible over $`G_K`$.

Write $`c`$ for complex conjugation and $`\rho_\delta`$ for the $`\mathbb Z_p`$-corank of the $`\delta`$ part of the $`p^\infty`$-Selmer group over $`K`$, for $`\delta=+,-`$. This includes the corank of the corresponding part of Sha. Let $`A_{\rm fin}`$ be $`\mathrm{Ш}(E/K)[p^\infty]`$ modulo its maximal divisible subgroup. Use increasing elementary divisor exponents, one per alternating pair,
```math
A_{\rm fin}^\delta
 \simeq\bigoplus_{i=1}^{a_\delta}
         (\mathbb Z/p^{m_{\delta,i}}\mathbb Z)^2,\qquad
 1\le m_{\delta,1}\le\cdots\le m_{\delta,a_\delta},
 \quad \delta=+,- .
```
The dimensions of the two parts of the ordinary $`p`$-Selmer group are
$`d_\delta=\rho_\delta+2a_\delta`$. Put $`d=d_++d_-`$ and $`R_0=\max(\rho_+,\rho_-)`$. When $`d`$ is odd and $`k\ge R_0-1`$, put
```math
h_\delta(k)=\max\left(0,\left\lceil
                    \frac{d_\delta-k-1}{2}\right\rceil\right),
 \qquad
 \nu(k)=\sum_{\delta=+,-}\ \sum_{i=1}^{h_\delta(k)}m_{\delta,i}.
 \tag{1}
```
For even $`d`$ or $`k<R_0-1`$, put $`\nu(k)=+\infty`$.

Choose a modular parametrization $`X_0(N_E)\to E`$ taking the cusp at infinity to zero. Use a Heegner point $`P_s\in E(H_s)`$ with fixed orientations, where $`H_s`$ is the ring class field of squarefree conductor $`s`$ over $`K`$. Let $`s`$ be a product of distinct split good primes $`q_j\nmid pN_E`$, with
```math
p\nmid \# E(\mathbb F_{q_j}).
```
Use anticyclotomic characters
$`\lambda_j:\operatorname{Gal}(H_{q_j}/K)\to\mathbb Z/p^{n_j}\mathbb Z`$
surjective on inertia at $`q_j`$, trivial at all places over $`pN_E`$. Inflate them to $`G_s=\operatorname{Gal}(H_s/K)`$. Choose integral representatives for their values. For a multi-index $`\alpha`$, define the unnormalized moment
```math
Y_{\alpha,s}=\sum_{\sigma\in G_s}
       \left(\prod_j\binom{\lambda_j(\sigma)}{\alpha_j}\right)
           P_s^\sigma .
```
Either simultaneous choice of reciprocity conventions is allowed. The assertion concerns all moments through a given total degree, which is invariant under inverting the variables.

**Finite divisibility.** Fix $`m\ge1`$ and $`k\ge0`$. Provided
```math
n_j\ge m+\lfloor\log_p(k+2m)\rfloor\qquad\text{for every }j,
```
the proposed conclusion is
```math
Y_{\alpha,s}\in p^{\min(m,\nu(k))}E(H_s)
                          \qquad (|\alpha|\le k).                 \tag{2}
```
For example, suppose that $`r=\operatorname{rank}E(\mathbb Q)\ge1`$, take $`k=r-1`$, $`m=b+1`$, and suppose one of these moments is nonzero modulo $`p^{b+1}E(H_s)`$. Then
```math
\mathrm{Ш}(E/\mathbb Q)[p^\infty]\text{ is finite},\qquad
     \#\mathrm{Ш}(E/\mathbb Q)[p^\infty]\le p^{2b}.
```
Indeed (2) forces $`d`$ odd, $`R_0\le r`$ and $`\nu(r-1)\le b`$. Restriction identifies the rational $`p`$-primary group with the plus part since $`p`$ is odd. Thus $`\rho_+\ge r`$ forces equality and the plus part has no divisible summand. Since $`h_+(r-1)=a_+`$, every plus elementary exponent contributes to $`\nu(r-1)`$. Some minus exponents may contribute too. This implication gives no assurance that a given conductor supplies a nonzero test.

## 2. Integral model at a finite conductor

Set $`D=k+2m,\ I=(u_1,\ldots,u_e)`$ and
```math
A=(\mathbb Z/p^m\mathbb Z)[\mathbf u]/I^{D+1},\qquad
 \chi=\prod_j(1+u_j)^{\lambda_j}.
```
The character is well defined since
$`v_p\binom{p^{n_j}}{i}\ge n_j-v_p(i)`$ for $`1\le i\le D<p^{n_j}`$.
Its involution $`\iota`$ inverts the group variables. Use coordinates
$`z_j=((1+u_j)-(1+u_j)^{-1})/2`$, so $`\iota z_j=-z_j`$. This invertible integral substitution preserves the ideals $`I^j`$.

Take a conjugation-stable fixed support $`S`$ containing the places over $`pN_E`$, infinity and enough additional split good primes to generate the $`p`$-class group. One can arrange that all $`\lambda_j`$ are trivial on the additional Frobenii. Their joint field has no nontrivial unramified quotient, because each inertia group surjects onto its own cyclic coordinate and is trivial on the others. Thus it is disjoint from the unramified class field and Chebotarev gives the required ideals.

Here are the cohomological inputs used in the argument. They are the finite-model and Kummer constructions of the October paper, §3, at the fixed scalar levels in this section. Work over $`K`$, using the twist $`E[p^m]\otimes_{\mathbb Z/p^m}A(\chi)`$, or its simultaneous inverse according to the convention for corestriction. Take the mapping fiber from global cochains to the local quotients, using full conditions at the $`q_j`$, and the derived Kummer condition
```math
E(K_v)^\wedge_p[-1]\otimes^{\mathbf L}_{\mathbb Z_p} A
        \longrightarrow C^\bullet(K_v,T_pE)\otimes^{\mathbf L}_{\mathbb Z_p} A
```
at the fixed finite places. This is allowed since $`\chi`$ is trivial there. The local quotient has zero degree-zero cohomology, including after reduction. The Kummer condition retains the invariant torsion in degree zero after derived reduction. At each $`q_j`$, both invariants and dual invariants vanish on the residue field by the point-count hypothesis. Euler characteristic zero gives acyclicity of the entire local complex. This persists over $`A`$ by perfectness. The same holds for the central unramified condition there.

Use finite free models with cup product, invariant maps and the local comparison homotopies retained. The residual global invariants and their duals vanish by the image hypothesis. Thus minimal cancellation gives a complex in degrees 1 and 2. Write $`H^i`$ for the cohomology at the origin with coefficients $`\mathbb Z_p`$. Degree one is the compact Selmer module, free of ranks $`\rho_+,\rho_-`$ by the absence of global $`p`$-torsion. Derived reduction gives
```math
0\to H^1/p^aH^1\to\operatorname{Sel}_{p^a}(E/K)
      \to H^2[p^a]\to0 .
```
Taking inverse limits of the finite Kummer sequences gives the compact point subgroup with quotient the Tate module of $`\mathrm{Ш}[p^\infty]`$. The inverse system of point quotients has surjective transition maps. Thus the image of $`H^1`$ in the ordinary Kummer quotient $`\mathrm{Ш}[p^a]`$ is precisely the $`p^a`$-torsion of its divisible part. Equivalently $`H^2[p^a]\simeq A_{\rm fin}[p^a]`$, equivariantly for $`c`$. Here finiteness of the ordinary $`p`$-Selmer group gives cofiniteness of the $`p`$-primary groups. The central model over $`\mathbb Z/p^m`$ is the derived reduction of this one.

Pair a class with the conjugate of a second via the Weil pairing and compact cup. This is $`A`$-bilinear since conjugation inverts $`\chi`$. The Kummer conditions are exact orthogonal complements by local duality. The moving places have zero local complexes. Poitou–Tate duality gives a perfect graded skew pairing of shift $`-3`$ on the complex. The pairing is preserved by simultaneous conjugation with $`\iota`$ acting on the result, by invariance of the sum of the local invariants. These assertions can first be checked after reduction to $`\mathbb F_p`$ for perfectness, with the cup homotopies transferred over $`A`$ for the sign.

More explicitly, use the semilinear conjugation map $`C`$ on a minimal model. Since $`C^2`$ is homotopic to identity it is identity on the residue fiber. Replacing $`C`$ by $`C(C^2)^{-1/2}`$ gives an involution homotopic to it. The series terminates in the nilpotent ideal, and the correction is a multiple of $`C^2-1`$ by a chain map. Average the pairing with its conjugate and antisymmetrize, using $`2\in A^\times`$. Perfectness survives because the original symmetries hold on the residue fiber. Lifting eigenbases by the two projectors gives bases on which $`C`$ acts by the indicated signs and $`\iota`$. In dual bases the differential is an alternating matrix $`J`$ of size $`d=d_++d_-`$, since the chain identity gives
$`P(x,\partial y)=-P(y,\partial x)`$. If the signs of coordinates $`i,j`$ are $`\delta_i,\delta_j`$, then
```math
J_{ij}(-\mathbf z)=\delta_i\delta_j J_{ij}(\mathbf z).
 \tag{3}
```
At zero use alternating Smith bases on each sign separately. The nonzero blocks are $`p^{m_{\delta,i}}\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)`$, reduced modulo $`p^m`$. The remaining slots number $`\rho_+,\rho_-`$. This follows by splitting off a pair of least valuation repeatedly. Equivalently one can first do this over $`\mathbb Z_p`$, then identify the central models. Equalities of elementary divisors at exponent $`m`$ only require their truncations there.

For odd $`d`$, let $`W`$ be the column with components $`(-1)^{i+1}\operatorname{Pf}(J_{\widehat i})`$. Then $`JW=0`$. Each coefficient of $`W`$ through degree $`k`$ is divisible by $`p^{\min(m,\nu(k))}`$. In a matching term of a Pfaffian delete its omitted vertex and count the $`b_\delta`$ constant blocks used in sign $`\delta`$. Any remaining edge within a sign costs at least two degrees by (3), and one between signs costs at least one. The total degree is therefore at least $`d_\delta-2b_\delta-1`$ for each sign. Hence $`b_\delta\ge h_\delta(k)`$, giving (1). Below degree $`R_0-1`$ one sign has too few constant blocks. The even case is handled in §4.

## 3. Adding primes to control the first two differentials

Write $`J_1,J_2`$ for the linear and quadratic forms of $`J\bmod p`$. Its constant term is zero. Identify its central degree-one fiber with $`V=\operatorname{Sel}_p(E/K)`$. We need the following finite choices of further tame primes, with the same depth bound. Each new logarithm is trivial at the old support, including the old moving primes. Setting the new variables to zero gives the old complex by inflation and acyclicity. The central bases are kept fixed.

* The span of the linear forms $`J_1(b)`$ contains every mixed-sign alternating matrix.
* Fix a nonzero old direction $`a`$, allowing a finite extension of $`\mathbb F_p`$. On $`W_a=\ker J_1(a)`$ one can prescribe the span of the mixed coefficients $`J_2(a,b)`$ for new directions with $`J_1(b)=0`$. Here $`J_2(a,b)`$ means the coefficient of $`uv`$ on $`ua+vb`$. These restrictions span all alternating forms within each sign of $`W_a`$.

We give the argument since a test which only obstructs the existence of a lift does not automatically compute the quadratic coefficient.

### Choice of Frobenius and the logarithm

Put $`n=m+\lfloor\log_p D\rfloor`$ and $`G=\bar\rho_{E,p}(G_K)`$. Its commutator subgroup $`G'`$ has a nonidentity element of order prime to $`p`$. Otherwise it would be a $`p`$-group, and its nonzero subspace of fixed vectors would be $`G`$-stable, forcing $`G`$ abelian by irreducibility. Absolute irreducibility in dimension two excludes this. Such an element has determinant one and no eigenvalue one. Lift it to a product of commutators in $`G_K`$. This fixes all roots of unity. Raising it to the power $`p^n`$ kills its translations on $`p^n`$-th roots of elements of $`K`$, retaining the absence of eigenvalue one. Use the resulting $`\gamma`$ for the new primes. Thus $`q\equiv1\bmod p^n`$ and $`p\nmid\#E(\mathbb F_q)`$.

Here it suffices to fix radicals of finitely many elements. Choose ideals representing invariant-factor generators of the class group, the principal relations for their orders, and the relations expressing the old support ideals in this basis. At a new split prime the kernel of
$`\operatorname{Pic}(\mathcal O_q)\to\operatorname{Cl}(K)`$
is $`(\mathcal O_K/q)^\times/(\mathbb Z/q)^\times\simeq\mathbb F_q^\times`$ by the unit assumption. Use a discrete character of order $`p^n`$ on this quotient. If the generators of the listed principal relations and their conjugates are $`p^n`$-th powers at the prime, every relation maps to zero. Assigning zero to the chosen ideal lifts thus defines the required character on the whole group. It is anticyclotomic since conjugation on the ring class group is inversion.

Let $`J_0=G_{K(E[p],\mu_{p^n})}`$. For a basis of $`V`$, the tuple of cocycle evaluations on $`J_0`$ is surjective onto $`E[p]^d`$. We verify injectivity of restriction on classes. If $`p\nmid\#G`$, the kernel of the joint image of the residual and cyclotomic actions mapping to $`G`$ is central and acts trivially on $`E[p]`$. Its homomorphisms to $`E[p]`$ fixed by $`G`$ vanish, as does $`H^1(G,E[p])`$ by averaging. If $`p\mid\#G`$, the group contains a transvection. A conjugate has a different fixed line by irreducibility. In the basis of these lines, powers of the two transvections give all upper and lower elementary matrices since the ground field is prime. Thus $`G`$ contains $`-I_2`$. A lift of this scalar has cyclotomic coordinate $`1\bmod p`$, so its $`p^{n-1}`$-th power gives the central element $`(-I_2,1)`$ of the joint image. It kills first cohomology of the joint image by the central element argument.

In either case inflation–restriction gives the required injection. The Selmer group injects into unrestricted cohomology because the local degree-zero quotients vanish. The evaluation image is a submodule, and a proper submodule of the sum of copies of this absolutely simple plane would give a nonzero scalar relation among the evaluations. This proves surjectivity. Elements $`\xi,\eta\in J_0`$ with prescribed evaluations may also be adjusted by old moving inertia to have trivial old tame characters. These adjustments preserve the evaluations because the central classes are unramified at the good moving primes.

Below compare $`\gamma`$ with $`\gamma k_0`$, where $`k_0`$ is a commutator in $`J_0`$. Its action on the radicals is trivial since the translation group over the cyclotomic field is abelian. The same residual and old scalar data are preserved. Every cochain used below takes values in a finite ring, and the chosen representatives are continuous. Thus the required tables factor through a finite quotient. Chebotarev supplies distinct split primes and choices of places with those Frobenius values. One can use the normal closure over $`\mathbb Q`$ to specify a degree-one prime of $`K`$ and its conjugate. The generator of each new logarithm is scaled by a unit to normalize the local residue cup at its first place.

### Calculation of the matrix

The following computation uses either ordinary residual classes or old lifts over $`B=\mathbb F_{p^f}[u]/u^2`$ in a direction $`a`$. Take $`x,y`$ in the central kernel of that direction in the latter case, with lifts to old classes over $`B`$. Set $`d'=cy`$ in the inverse scalar twist, applying conjugation to the lift. The scalar cochain $`x\cup d'`$ has a primitive $`U`$ satisfying $`\partial U=x\cup d'`$. Indeed the cup is locally zero in cohomology by Kummer orthogonality and acyclicity. Localization on scalar $`H^2`$ with coefficients $`\mu_p`$ is injective. The dual kernel test by Poitou–Tate is an unramified class-group character trivial on the chosen generators. Tensor with $`B`$ for the constant scalar twist. This proves existence of $`U`$, with choices bilinear on the finite list of classes in use.

Let $`\lambda`$ be the new logarithm reduced modulo $`p`$. The first obstruction in its direction is represented by $`\lambda\cup x`$, up to a common sign, with zero old local corrections. At a new place write $`x=\partial A_0`$, $`d'=\partial B_0`$ on the unramified quotient. The operator $`M_x(\gamma)-1`$ is invertible, and $`A_0=(M_x(\gamma)-1)^{-1}x(\gamma)`$. The analogous formula gives $`B_0`$. Pair the obstruction with $`d'`$ in the compact cup. In the compact cone with differential $`(a,b)\mapsto(\partial a,\operatorname{res}a-\partial b)`$, the global entry is $`(\lambda\cup x)\cup d'`$, the new local entry $`(\lambda\cup x)\cup B_0`$. Subtracting the boundary of $`(-\lambda\cup U,0)`$ leaves just
```math
\lambda\cup(U+x\cup B_0)\ \sim\
       \lambda\cup(U-A_0\cup d')
```
at the new places, using $`\partial(A_0\cup B_0)=x\cup B_0+A_0\cup d'`$.
The second factor is an unramified scalar cocycle. The local invariant is its Frobenius value in the chosen root basis up to the common sign. The other place contributes the negative of the conjugate evaluation in the transported basis. Contributions at other fresh primes vanish because both inputs there are unramified. This calculation pairs the differential itself. On a minimal model at the central fiber it is the linear coefficient. For a mixed coefficient the same calculation over $`B`$, on lifts along $`a`$, gives the restriction of $`J_2(a,b)`$ when $`J_1(b)=0`$. Terms from changing those lifts vanish by $`J_1(b)=0`$. Basis changes contribute terms of $`J_1(a)`$ on the two kernel slots, also zero.

Write $`e(\cdot,\cdot)`$ for the Weil pairing in the chosen root basis. For $`k_0=[\xi,\eta]`$ and ordinary residual classes, the change of primitive at the first place is
```math
S(x,d')=-e(x(\xi),d'(\eta))+e(x(\eta),d'(\xi)).
```
Indeed on the trivial-action subgroup both degree-one evaluations are additive, and the displayed change follows by evaluating $`\partial U=x\cup d'`$ on the two orders of the product. Neither degree-one evaluation changes on replacing $`\gamma`$ by $`\gamma k_0`$. The difference after the conjugate subtraction is $`S(x,cy)-S(cx,y)`$. The form $`S`$ is symmetric, and evaluations supported in two individual slots give the elementary mixed entries with multiplier $`\pm2`$. This gives the first assertion.

For the second assertion take old inertia $`\sigma`$ with logarithm $`a(\sigma)\ne0`$ in the indicated direction. Put $`\kappa=[\sigma,\xi]`$, $`k_0=[\kappa,\eta]`$. Permitted inertia here fixes $`E[p]`$ and $`\mu_{p^n}`$. The degree-one lifts satisfy
```math
x(\kappa)=u\,a(\sigma)x_0(\xi),\qquad
  d'(\kappa)=-u\,a(\sigma)d'_0(\xi),
```
where zero subscripts denote central classes. Both vanish on $`k_0`$. The change of primitive now has coefficient
```math
a(\sigma) T(x_0,d'_0),\quad
   T(x,y)=-e(x(\xi),y(\eta))-e(x(\eta),y(\xi)).
```
Conjugation reverses the old logarithm as well as the new one, so with both places this gives
```math
a(\sigma)\big(T(x,cy)+T(cx,y)\big).                        \tag{4}
```
The corresponding difference of the two new tangent directions has zero linear matrix on the entire residual fiber, since $`x_0(\kappa)=d'_0(\kappa)=0`$. The alternating forms in (4) span all same-sign alternating entries, again using the individual evaluations. Their restrictions give the second assertion. Both constructions work with finitely many choices simultaneously by taking their union and setting unused variables to zero.

## 4. A primitive residual vector and the loss of two degrees

Enlarge first so that $`J_1`$ spans all mixed matrices. Write $`h=\max(d_+,d_-)`$, $`l_0=\min(d_+,d_-)`$. Consider first the case of odd $`d`$, so $`h-l_0`$ is odd. In the polynomial ring over $`\mathbb F_p`$, let $`P`$ be the degree $`h-1`$ part of $`W\bmod p`$. All lower degrees vanish by the matching argument, since the residual constant term is zero. This degree is available as a polynomial in $`J_1,J_2`$ even if $`h-1>D`$.

On the open set where the mixed block has full rank $`l_0`$, the kernel $`W_a`$ is in the larger sign, of dimension $`h-l_0`$. The vector $`P(a)`$ is, up to an invertible pivot factor and a basis change, the vector of signed submaximal Pfaffians of $`J_2(a)|_{W_a}`$. To see this, split off the $`l_0`$ mixed pairs in $`J(ta)`$. Each costs degree one and every remaining pair costs two. Clearing off-diagonal quadratic terms against a linear pivot affects the remaining block only at degree three or higher. In particular the indicated vector is nonzero exactly at nullity one of this restricted alternating form.

One can arrange $`P\ne0`$ and make its entries relatively prime. For the first assertion choose a nonzero point of full mixed rank over $`\overline{\mathbb F}_p`$. If $`l_0=0`$ one may start with a spare variable. The kernel varies as a vector bundle on a neighborhood with a fixed invertible minor. The map to alternating forms on this kernel, in a trivialization depending only on the mixed block, is a submersion at the chosen point after §3's enlargement. Indeed the new directions preserve the mixed block and give all derivatives of the restricted form by (4). Hence the open condition of nullity one occurs. In dimension one it holds identically.

For coprimality, factor the gcd of the nonzero entries on the current space over $`\overline{\mathbb F}_p`$. On each irreducible hypersurface factor choose a nonzero point of full mixed rank. The rank-deficient mixed locus has codimension $`h-l_0+1\ge2`$ if $`l_0>0`$, and is empty otherwise. Include two spare variables if needed before choosing the points. At these finitely many points add the submersion directions again. The points are defined over finite extensions. On an odd-dimensional space of dimension $`b\ge3`$, the locus of alternating forms with nullity at least three has codimension three. Indeed choosing a 3-plane in the radical and a form on the quotient gives dimension $`3(b-3)+(b-3)(b-4)/2`$, attained for radical exactly three. Thus the common zero set of the enlarged $`P`$ contains no hypersurface through any chosen point, by the full-rank Jacobian criterion there. Any common positive-degree homogeneous factor would restrict to a nonzero positive-degree factor on the old space since some old entry is nonzero. It would vanish at a chosen point, a contradiction. The leading-vector identification under specialization is unaffected by changes of minimal bases inducing the identity at the center. This proves the desired coprimality.

Here is the finite consequence. For every $`Z`$ with $`JZ=0`$ over $`A`$ we have
```math
Z=gW \pmod {I^{k+1}}
                            \quad\text{for some }g\in A.          \tag{5}
```
First work modulo $`p`$. Suppose $`Z_j`$ is the first nonzero homogeneous part of $`Z`$, and $`j\le D-2`$. Then
```math
J_1 Z_j=0,\qquad J_2 Z_j=-J_1 Z_{j+1}.
```
Over the rational function field this puts $`Z_j`$ in the one-dimensional radical of the second form restricted to the kernel of the first. Thus $`Z_j`$ is a scalar multiple of $`P`$. Coprimality makes the scalar a polynomial, homogeneous of degree $`j-h+1`$. If this degree is negative there is no such nonzero $`Z_j`$. Otherwise subtract this polynomial times $`W`$ and repeat. This proves the assertion modulo $`p`$ through degree $`D-2`$. Lift the polynomial multipliers, truncate through $`D-2`$, and divide the remaining difference by $`p`$. It is a kernel vector modulo $`p^{m-1}`$ through that degree. Repetition loses two degrees at each step, ending at $`D-2m=k`$, as claimed. When $`D=2`$, only the residual equalities in degrees one and two are needed.

If $`d`$ is even, use the same full mixed rank open set. The restricted second form now has even size. The submersion argument achieves an invertible second form over the function field, with the empty form allowed. The two displayed equations force $`Z_j=0`$. With no multiple to subtract, the same lifting argument gives $`Z=0`$ through degree $`k`$. This includes $`d=0`$.

The two-degree loss per step can be necessary even for an alternating matrix. For $`J=(p+x^2)\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)`$, the vector with first component $`\sum_{i=0}^{m-1}(-p)^i x^{2(m-1-i)}`$ and second component zero is in the kernel modulo $`(p^m,x^{2m})`$. Its constant coefficient is nonzero modulo $`p^m`$. A bound using just degrees through $`2m-1`$ would therefore fail at $`k=0`$.

## 5. Passing to actual points

The weighted Kummer corestriction of $`P_s`$ gives a class in degree one of this complex. At each fixed place the character is trivial, and the local sum is a sum of Kummer traces. To see this at the integral level, first trace $`P_s`$ to the subfield cut out by the $`\lambda_j`$. Each fixed place splits completely in that field, so in a local coset basis the Kummer classes are ordinary point classes, with all torsion retained. Shapiro and substitution of the character give the asserted class. On restriction back to $`H_s`$, the resulting unrestricted class is the unnormalized sum of conjugates with weights $`\chi(\sigma)`$, by the corestriction formula. In particular its $`\mathbf u^\alpha`$ coefficient is the ordinary Kummer class of $`Y_{\alpha,s}`$ modulo $`p^m`$.

On the enlarged tuple, (5) and §2 give the required divisibility of all coefficient coordinates through degree $`k`$. Whenever the indicated exponent is positive, reduction to modulus $`p^{\min(m,\nu(k))}`$ kills the class. By restriction and Kummer injectivity this proves (2) on the enlarged tuple. Conversely, vanishing of all the point classes implies vanishing in the minimal model through the same degree and modulus. Indeed the local degree-zero quotients vanish and restriction on unrestricted classes is injective. Indeed $`E[p](H_s)=0`$ since $`H_s/K`$ is abelian and a nonzero invariant vector would force the absolutely irreducible plane to factor through an abelian group. This applies also to the finite coefficient module after restriction, where the character is trivial. In a model in degrees one and two there are no degree-one boundaries.

To remove a new prime $`q`$, set its variable to zero. The Hecke trace relation at a descending split isogeny multiplies the old weighted point by
```math
a_q-\chi_{\rm old}(\operatorname{Frob}_q)
                     -\chi_{\rm old}(\operatorname{Frob}_q)^{-1}.
```
Indeed the two horizontal isogenies are precisely the translations subtracted from the full Hecke correspondence. Cusp translations of finite order are harmless as $`E[p](H_{sq})=0`$. The multiplier is a unit at the augmentation modulo $`p`$, since $`a_q-2\equiv-\#E(\mathbb F_q)\ne0\bmod p`$. A change of starting point in the orbit contributes a group-like unit as well. Division by $`p^j`$ for points of $`E(H_s)`$ descends from $`H_{sq}`$ since the lift, if it exists, is unique in the absence of $`p`$-torsion. Therefore (2) descends one prime at a time. This finishes the proposed proof of the finite test.

## 6. Exact content for the integral Pfaffians

For §§6–7 assume $`\mathrm{Ш}(E/K)[p^\infty]`$ finite and the point ranks $`r=\rho_+\ge2`$, $`\rho_-=\epsilon\in\{0,1\}`$ with $`r+\epsilon`$ odd. One can arrange that the lower bound in §2 is attained for $`W`$ at all $`k\ge r-1`$, with valuations truncated at $`m`$ in a finite model. It suffices to treat $`k\le h-1`$, because the content at $`h-1`$ is zero. Take
$`b_\delta=h_\delta(k)`$, keep the $`b_\delta`$ cheapest constant blocks of each sign and leave
$`D_\delta=d_\delta-2b_\delta`$ vertices of that sign. The $`D_\delta`$ have opposite parities. Omit one vertex of the larger set, pair each remaining vertex of the smaller set with a vertex of the larger set, and pair the rest within the larger set. The degree cost is $`k'=\max(D_+,D_-)-1\le k`$. Use a separate difference direction from §3 for each mixed edge with its prescribed elementary entry. Denote the variables by $`x_j`$.

For each same-sign edge, successively choose two difference directions $`u_i',v_i'`$ whose residual linear forms are zero. The first uses two primes with identical central test data, and the second uses the iterated commutator of §3 with inertia in the first direction. The mixed coefficient of $`u_i'v_i'`$ is the desired elementary alternating entry. The mixed coefficients of $`v_i'`$ with the earlier $`u_j',v_j'`$, $`j<i`$, vanish: this same inertia has logarithm zero in each earlier direction, so (4) gives zero on the full residual space. All these are linear substitutions in the sign-adapted $`z`$ coordinates. No value of a pure quadratic term is needed.

In the coefficient of
```math
\prod_j x_j\,\prod_i u_i'v_i'
```
divide first by $`p^{\nu(k)}`$ and reduce modulo $`p`$, assuming $`\nu(k)<m`$. Any surviving term uses exactly the minimal number of constant blocks in each sign, all of minimum total cost. The remaining degree budget forces one linear edge for every vertex of the smaller set and quadratic edges on the remaining vertices of the larger set. All $`x_j`$ are therefore consumed linearly. Descending from the last $`v_i'`$, its only available partner is $`u_i'`$. Thus all nonconstant edges are forced. Only the chosen constant blocks can cover the remaining vertices, even if some valuations tie. The resulting coefficient is a unit in the chosen omitted coordinate and zero in the others after this division and reduction. This proves sharpness. The finitely many tests can be combined by specialization. For $`k=r-1`$ all plus torsion blocks were used, and the omitted coordinate may be any of the $`r`$ free plus coordinates. In this degree the normalized leading vector coefficients span the full plus point lattice, since they lie in the kernel of the integral constant differential and their reductions contain a basis. The last statement is for an integral power-series model, or its compatible specializations of sufficiently large precision.

## 7. Conditional equality for point moments

Here the extra arithmetic hypothesis enters. Take a compatible sequence of tuples of increasing precision, retaining the finitely many tests of §6 and using fixed orientations. Such tests only require the indicated residual cochains and at most two character degrees. At every later stage one can redo the finite prime prescriptions. Pass to a subsequence on which the marked models, maps, points and Frobenius data stabilize at each fixed precision as in the October paper §3. Denote the resulting ring by $`R=\mathbb Z_p[[\mathbf u]]`$ and keep $`J,W`$ as above. Require the marked Kummer localization and undepleted interpolation of [`heegner.md`](heegner.md) §2. For the strict determinant require the integral comparison (B) of [`odd-prime.md`](odd-prime.md) §1, for this tuple, with the unused directions removed by (13). These are explicit hypotheses. The October theorem is stated at low Selmer corank. This argument does not verify the proposed higher-rank extension of the analytic comparison.

For clarity, the Frobenius choices in §3 can accommodate the nonzero auxiliary characters of October §4. Work in $`G_L`$ for its auxiliary biquadratic field $`L`$, assuming $`L`$ disjoint from the residual field. The residual image is unchanged and restriction of classes from $`K`$ remains injective by the prime-to-$`p`$ index. A lift in the commutator subgroup of a fixed nonidentity prime-to-$`p`$ element as above can be raised to exponents divisible by $`p^n`$ and congruent to one modulo that element's order. It fixes the required radicals at every finite step and retains a unit local determinant. To add the nontorsion weight and genuine exponents, take a residual-trivial element fixing all cyclotomic roots on which these abelian characters have nontorsion values, as in the auxiliary tuple argument. Multiply by its conjugate under an element of $`G_L`$ acting by inversion on the $`p`$-power roots. Such an element exists since $`p`$ splits in $`L`$. The translations on radicals of $`L`$ cancel and the two character values square. The old auxiliary inertia adjustments of October §4 use the same operation and leave the fixed character values unchanged. In the difference tests one may use $`\xi,\eta`$ over $`L`$ fixing the required roots. Their commutators preserve the abelian data. The two new primes in a difference need agree only on the specified residual and old coefficient tests.

Write $`Z`$ for the unnormalized weighted point class of §5 in the limiting complex. Multiplication by $`J`$ kills both $`Z`$ and $`W`$. Over the fraction field the rank is $`d-1`$, since a Pfaffian is nonzero. Thus $`Z=gW`$ there. The claim under the additional hypotheses is
```math
g\in \left(c_E\prod_{\ell} c_\ell(E)\right)R^\times ,
                                                                  \tag{6}
```
where $`c_E`$ is the modular differential multiplier. In particular no auxiliary torsion-lattice index occurs here. We kept the integral $`d`$-dimensional alternating model, including every nonunit Smith block.

To check (6), set $`\tau_q=v_p(\#E(\mathbb Q_q)[p^\infty])`$ and
$`\log_w E(\mathbb Q_p)=p^l\mathbb Z_p`$ in the minimal differential. Represent the map to the free local Kummer line by the row
$`\lambda=p^{-l}\log_w`$, using the free generator with logarithm $`p^l`$.
Then $`\lambda W\ne0`$ by the last assertion of §6 and nonzero logarithm on a nontorsion rational point. With $`S^\circ`$ the rational primes in the fixed support away from $`p`$, the strict/full differential determinant is
```math
L_w \ \sim_R\
           p^{2\tau_p+2\sum_{q\in S^\circ}\tau_q}\,(\lambda W)^2 ,
                                                                  \tag{7}
```
where $`\sim_R`$ means equal up to an integral unit.

Here are details of the integral lattice comparison. Ignoring local torsion momentarily, taking the fiber at $`w`$ adds the row $`\lambda`$ to $`J`$. Relaxing the other place adds its dual column, by the adjoint localization triangle. Up to a sign and columns of $`J`$ this column is $`\lambda^{\mathsf t}`$. The entry in the bottom right can be arbitrary. The determinant is up to sign $`(\lambda W)^2`$ by $`{\rm adj}(J)=WW^{\mathsf t}`$ and $`\det J=0`$.

For the torsion correction put $`U=U_f[-1]\oplus T[-1]`$ for the local Kummer complex at $`w`$, with $`U_f=R`$ and $`T`$ the local torsion tensored with $`R`$ over $`\mathbb Z_p`$. The quotient for the conjugate place is its derived dual shifted by $`-2`$, thus $`U_f^*[-1]\oplus T^\dagger[-2]`$, with $`T^\dagger=\operatorname{Ext}^1_R(T,R)`$. First pull the relaxation triangle back to the free summand of this quotient. The discarded quotient $`T^\dagger[-2]`$ contributes $`+\tau_p`$ to the original differential determinant valuation at $`(p)`$. Next replace the strict fiber by the fiber to just $`U_f[-1]`$, pushing the triangle out along this map. The cone of the replacement is $`T[-1]`$, contributing $`-\tau_p`$ to the new valuation. Thus the original valuation exceeds the free calculation by $`2\tau_p`$. These comparisons use the alternating sum of cohomology lengths with degree two positive at each height-one DVR. All torsion just listed is supported at $`(p)`$. Finally relaxing the constant conditions away from $`p`$ adds a degree-two module of length $`\tau_q`$ at each of the two places above $`q`$, by compact local duality. The moving complexes are already acyclic. This proves (7). There is no separate logarithm-kernel index because the row $`\lambda`$ has not been made primitive by division.

Let $`P_q(1)=L_q(E,1)^{-1}`$ be the inverse local Euler value. At the active slice the fixed support characters are trivial. The required interpolation and integral unit relations are
```math
b_w^0=\frac{P_p(1)}{c_E}\,p^l\lambda Z,\qquad
 L_w\ \sim\ (b_w^0)^2\prod_{q\in S^\circ}P_q(1)^2 ,
```
allowing orientation units and a faithful integral coefficient extension for the second identity. The local Haar identities of October §3 give
```math
\tau_q=v_p(c_q(E)P_q(1))\quad(q\ne p),\qquad
 \tau_p-l=v_p(c_p(E)P_p(1)).
```
Substitute $`Z=gW`$ and cancel $`(\lambda W)^2`$ in (7). We obtain
$`(g/(c_E\prod c_q(E)))^2\in R^\times`$
by descent of the unit identity. Normality gives (6). This calculation uses the bounded integral relation over the series ring. An identity only over $`\mathbb Q_p[[\mathbf u]]`$ would not suffice.

Let $`b_k`$ be the eventual minimum $`p`$-divisibility of the actual points $`Y_{\alpha,s}`$ for $`|\alpha|\le k`$ along this retained sequence. It is the largest common exponent of divisibility in $`E(H_s)`$ at sufficiently deep stages, for each fixed $`k\ge r-1`$. By the equivalence in §5 and stabilization modulo the exponent in question and one higher, §§6–7 give
```math
b_k=v_p\!\left(c_E\prod_\ell c_\ell(E)\right)+\nu(k).
                                                                  \tag{8}
```
Multiplication of a vector by a series unit preserves its coefficient ideal through every degree. In particular the common modular factor and the entire minus contribution disappear from the following differences:
```math
\boxed{\displaystyle
     \mathrm{Ш}(E/\mathbb Q)[p^\infty]\simeq
        \bigoplus_{j\ge0}\left(
          \mathbb Z/p^{\,b_{r+2j}-b_{r+2j+1}}\mathbb Z\right)^2 .} \tag{9}
```
Indeed $`h_-`$ is unchanged across each indicated pair of degrees, whereas $`h_+`$ falls by one until it reaches zero. The exponents in (9) are the plus elementary exponents in decreasing order, followed by zeros. This conditional statement concerns selected tuples. The lower bound (2) is the assertion for arbitrary tuples subject to §1.

For example, when $`r=2`$ and the plus exponents are $`1,3`$ and the minus exponent is $`2`$, the sequence $`\nu(1),\ldots,\nu(5)`$ is $`6,4,1,1,0`$. The two differences recover $`3,1`$, even though the first nonzero degree includes the minus factor.

## 8. Checks and scope

An exhaustive check of the matching calculation used $`2\le r\le5`$, each sign list of length zero, one or two with entries in $`\{1,2,4\}`$ including repetitions, and every degree cutoff from zero through $`\max(d_+,d_-)+1`$. For each omitted coordinate it enumerated pairings recursively by matching the first unused vertex with each possible partner. It allowed a constant edge with its indicated valuation on the Smith blocks, a degree-one edge across signs and degree-two edges within signs. Across 400 profiles and 3,451 cutoffs, the minimum valuation from this enumeration agreed with (1), including infinity below $`r-1`$. The differences gave the plus list in reverse order. This checks the combinatorics only.

For (5) I also checked 162 finite kernel projections directly. With two variables $`x,y`$, the following are the nonzero upper triangular entries of the alternating test matrices.

| Size | Entries $`ij\mapsto J_{ij}`$ |
|---|---|
| 3 | $`12\mapsto p+xy,\ 13\mapsto x,\ 23\mapsto y`$ |
| 3 | $`12\mapsto p+xy,\ 13\mapsto x^2,\ 23\mapsto y^2`$ |
| 5 | $`12\mapsto p,\ 34\mapsto p^2+xy,\ 15\mapsto x,\ 25\mapsto y,\ 13\mapsto y^2,\ 24\mapsto x^2`$ |
| 5 | $`12\mapsto p,\ 45\mapsto p^2,\ 14\mapsto x,\ 25\mapsto x,\ 24\mapsto y,\ 35\mapsto y`$ |
| 2 | $`12\mapsto p+x^2`$ |
| 4 | $`12\mapsto p^2,\ 34\mapsto p,\ 13\mapsto x,\ 24\mapsto y`$ |

For $`p=3,5,7`$, $`m=1,2,3`$ and $`k=0,1,2`$, use multiplication matrices through degree $`k+2m`$ modulo $`p^m`$. Divide the size of the kernel by that of the kernel restricted to inputs supported above degree $`k`$. This gives the size of the projection through degree $`k`$. It agreed with the size of the image of multiplication by the signed Pfaffian column through degree $`k`$, or one for the even matrices. I computed image sizes by unit pivots followed by division of the remaining block by $`p`$ and reduction of the modulus, and checked that counting routine against full enumeration on 80 small matrices. The largest jet matrix had size 225. These finite checks do not test the Galois constructions or (6).

The source conventions are those of the October 7 low-Selmer-corank manuscript at commit `da599f2cecbc41da346df8a6f7af76ef37f27771`, §§2–4, 6 and 9–10. The first and second cup tests build on [`mixed.md`](mixed.md) §§2–4. The coprimality argument adapts [`heegner.md`](heegner.md) §4 to the full residual Selmer space, including the two torsion lists. For comparison with a strict presentation and its point-lattice index see [`integral-jets.md`](integral-jets.md) §4. A proof of strong BSD would still have to connect this arithmetic information to $`L^{(r)}(E,1)/(r!\,\Omega_E\operatorname{Reg}_E)`$ with its precise normalization.
