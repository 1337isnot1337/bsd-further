# A second-order calculation for the anticyclotomic Selmer determinant

> The [odd-prime extension](odd-prime.md) proposes a parity adjustment. Its use of the October argument in higher rank is conditional.

Proof attempt, December 19, 2026. The result below is conditional on the arithmetic and finite-model inputs specified here. The new step is a mixed second derivative. It supplies alternating forms on a subspace where all first derivatives pair to zero. The calculation concerns a Selmer determinant. It does not identify the complex leading coefficient of an elliptic curve.

## Statement and inputs

Fix an odd prime $`p`$ and $`E/\mathbb Q`$ of rank $`r\ge2`$. Put $`a=r\bmod 2`$. Use the auxiliary fields of §1 of

[`selmer.md`](selmer.md)

Thus $`K`$ is imaginary quadratic, $`p=w\bar w`$, $`L/K`$ is the auxiliary quadratic extension, and the eigenspaces of complex conjugation $`c`$ on $`M=E(K)\otimes\mathbb Q_p`$ have dimensions $`r,1-a`$ for signs $`+,-`$, respectively. Assume finite $`\mathrm{Ш}(E/K)[p^\infty]`$. For existence one can use the rank, finiteness and twist-density inputs there. In particular retain all the splitting and disjointness conditions, including the exclusion of the CM field from $`L`$ when applicable.

Use the following parts of OpenAI, *Exact Birch–Swinnerton-Dyer Formula from Low Selmer Corank*, October 7, 2026, at commit `da599f2cecbc41da346df8a6f7af76ef37f27771`. The local section sources are in

[exact-low / build/sections](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections)

* §3, lines 44–209, for the marked finite models, their specialization, cup products, localization and exact duality. We use the finite cochain identities with two nilpotent parameters below.
* §4, lines 24–152 and 308–417, for admissible moving split primes, the compatible radical prescriptions, and the mixed residue–inertia invariant with a specified root basis. We use the ability to enlarge an existing tuple at increasing finite precision while retaining marked cochains.
* §4, lines 219–241 and 264–303, for scalar localization and the alternating pairing on the strict complex. We give the parity and order argument directly. In particular we do not assume acyclicity of the central strict complex.
* The Tate image facts used in §6, lines 42–49, together with the existence of a nonidentity scalar in the image over $`L`$. For a non-CM curve use openness, and for a CM curve use the open image in the Cartan over the CM compositum.

In the proof a section reference with line numbers refers to that October paper. The old support includes both $`p`$-places, the bad places and split representatives generating the $`p`$-part of the class group as required there. Start with a tuple supplying the prescribed independent Frobenius exponent rows. The new columns can have zero entries at that support without spoiling row independence. Enlarge the tuple by genuinely new primes at each use of the test. At the origin each added local complex is acyclic, so inflation identifies the old model on setting the new variables to zero in the completed rational calculation.

Let $`C_w`$ be strict at $`w`$, full at $`\bar w`$, with the full non-$`p`$ conditions of §4. Set the genuine anticyclotomic variable to zero. Complete at the origin of the moving tame variables after inverting $`p`$. Let $`H`$ be the differential of a minimal two-term model in degrees 1 and 2, with the targets identified by conjugate duality. The determinant $`L_w`$ of the original differential differs from $`\det H`$ by a unit of this completed local ring.

**Claim.** After adjoining finitely many admissible tame variables, there is a line through zero of integral direction, parameterized by $`z`$, on which
```math
\operatorname{ord}_z\det H=2r-2.
```
This is also the least order possible on any such line. If the separate comparison $`U_w L_w=V_w(b_w^0)^2 D_{\rm loc}`$ of §2 of the Selmer note holds with the indicated units and $`D_{\rm loc}(0)\ne0`$, then $`\operatorname{ord}_z b_w^0=r-1`$ on the constructed line. That comparison is not used to prove the determinant claim.

## 1. The central space and the first-order bound

At the origin the all-Kummer complex has rational cohomology $`M,M^*`$ in degrees 1 and 2 by finiteness and duality. Replacing the finite condition at $`w`$ by zero cuts $`M`$ by the surjective local logarithm. Enlarging the opposite condition to full quotients $`M^*`$ by the adjoint line, since the dual boundary is injective. This is the pair of triangles in §3, lines 437–445. At a fixed non-$`p`$ place the rational local complex is acyclic by the vanishing of local invariants for the Tate module and its dual, and Euler characteristic zero. At a moving place the limiting Frobenius on the Tate plane has determinant 1 and has no eigenvalue 1. This makes both the unramified and the singular local complexes acyclic. These acyclic complexes remain contractible in the completed local model by perfectness. Thus
```math
X=H^1(C_w(0))=\ker(\log_w:M\to\mathbb Q_p),\qquad
 H^2(C_w(0))=X^*,\qquad m=\dim X=r-a.
```
Here and below cohomology at zero is rational. The logarithm is nonzero on each nonzero sign space since it has torsion kernel on actual local points. Consequently $`X\to M^+`$ is injective, and $`X^+=X\cap M^+`$ has dimension $`r-1`$.

The alternating pairing of §4 applies throughout this completion. With minimal bases the perfect pairing between degrees 1 and 2 is an isomorphism, and the chain identity makes $`H`$ alternating. For every anticyclotomic tangent logarithm $`\lambda`$ its first derivative vanishes as a pairing on $`X^+\times X^+`$. Indeed, both arguments are strict at both $`p`$-places by conjugation. For $`x,y\in X^+`$, pair the global obstruction $`\lambda\cup x`$ with the compact class of $`cy=y`$. This gives the same pairing by forgetting the strict condition on the obstruction and using the two strict conditions on the dual argument. The compact class is unique since all local $`H^0`$ vanish. Conjugation preserves the invariant sum, fixes the arguments and negates $`\lambda`$. The value is therefore zero.

For odd $`r`$ the whole first derivative is zero. For even $`r`$ its rank is at most two, since $`X^+`$ has codimension one. If the first derivative on a line has rank $`h`$, the determinant has order at least $`h+2(m-h)`$, by using a basis with the last $`m-h`$ rows in its radical. This proves the lower bound $`2r-2`$ for both parities.

## 2. The actual obstruction pairing

We will need an equality of bilinear forms. The implication from existence of a lift to vanishing of a test alone would not suffice.

Work over $`A=\mathbb Q_p`$ or $`A=\mathbb Q_p[u]/(u^2)`$ with $`u`$ an old tame parameter. Take old strict classes $`x,d`$ for the character and its inverse, respectively, with opposite strict conditions. Write $`\partial`$ for the cochain differential. Their scalar cup has a primitive $`\partial U=x\cup d`$. At each $`p`$-place one class is strict, and at all other finite places the old local complex is acyclic. Scalar localization is injective as in §4, since the scalar Tate twist is constant in $`u`$, so the scalar diagram just tensors with $`A`$. Take the representatives and primitives bilinearly on the finite lists under consideration.

Add a new tame logarithm $`\lambda`$ zero on the old support. Work to first order in the new variable $`v`$, keeping $`uv`$. With character convention $`1+v\lambda`$, the unchanged cochain lift has differential with $`v`$-coefficient $`\lambda\cup x`$ and zero strict-place correction. At a new place $`x,d,U`$ are inflated from unramified cochains. Write $`x=\partial A_0`$, $`d=\partial B_0`$ there with
```math
A_0=(M_x(\gamma)-1)^{-1}x(\gamma)
```
for Frobenius $`\gamma`$ and the old coefficient action $`M_x`$. Both inverses exist since the residue operators are invertible at zero.

Use the compact cone differential $`(a,b)\mapsto(\partial a,\operatorname{res}a-\partial b)`$. Pairing the obstruction with $`d`$ gives the global entry $`(\lambda\cup x)\cup d`$ and the new local entries $`(\lambda\cup x)\cup B_0`$. The old entries vanish because the new logarithm vanishes there. Subtract the boundary of $`(-\lambda\cup U,0)`$. The global entry becomes zero and the local entries become
```math
\lambda\cup (U+x\cup B_0)
       \ \equiv\ \lambda\cup(U-A_0\cup d).
```
Indeed $`\partial(A_0\cup B_0)=x\cup B_0+A_0\cup d`$. The remaining parenthesis is an unramified scalar cocycle. By the local residue formula in §4 the pairing is, up to one common sign, the Frobenius value of $`U-A_0\cup d`$ at one split place minus that at its conjugate. Use transported root bases and normalize each new inertia logarithm to take value 1 in the first basis. Under other generator choices the known nonzero factors can be absorbed into the tangent vectors. This computes the Bockstein pairing itself. A linear combination of new directions gives the corresponding sum since at the other new places the extra logarithm is unramified.

**Finite precision.** The preceding argument is in marked diagrams, and need not use a single infinite Galois character ramified at infinitely many primes. For each finite list of old classes, primitives, local trivializations and cochain equations, clear fixed powers of $`p`$ in the old models, including the scalar primitive equations. Choose the new Frobenius limits with a fixed nonzero central residue determinant, so their needed inverse denominators are bounded. Perform the cochain identities first modulo $`(p^b,u^2,v^2)`$ at sufficiently deep stages, keeping both $`u`$ and $`v`$ and their product. A cyclic character of order divisible by $`p^b`$ admits this first-order specialization since $`(1+u)^{p^b}=1`$ there, and likewise for $`v`$. The old marked inclusions into cochains and their homotopies give representatives satisfying the cleared identities at that precision. Every extra prescription uses only finitely many such cochain values. Continuity makes these finite Galois conditions. Choose the primes with representatives in the indicated Frobenius conjugacy classes and compatible places. The radical precision making the new character trivial on old support includes the current old moving primes. The new cochains are obtained by inflation of the old ones on setting $`v=0`$. Take the marked limits and then invert the fixed denominators. This is the first-order procedure of §4, lines 383–417, applied with the extra old square-zero parameter. It uses the marked-operations input of §3, including preservation of the compact cup and invariant maps.

## 3. First-order directions

Let $`V=V_pE`$ and $`J=\ker(G_L\to\mathrm{GL}(V))`$. The evaluations of a basis of $`M`$ on $`J`$ span $`V^{\dim M}`$. Restriction to $`G_L`$ is injective by corestriction. A central scalar different from one kills first cohomology of the image on $`V`$ by the central element argument. Inflation–restriction then gives injectivity on $`J`$. The span of the evaluations there is a submodule. Absolute simplicity over $`G_L`$ with scalar endomorphisms shows a proper submodule would give a scalar linear relation among the evaluations. This contradicts injectivity.

In the first-order test over $`\mathbb Q_p`$, compare an admissible Frobenius $`\gamma`$ with $`\gamma[\alpha,\beta]`$ for $`\alpha,\beta\in J`$, using $`[g,h]=ghg^{-1}h^{-1}`$. Their Tate and abelian data agree. The commutator also fixes the prescribed radicals since translations over the cyclotomic tower commute. Both degree-one evaluations vanish on this commutator. Writing $`e`$ for the Weil pairing in the chosen root basis, the primitive changes by
```math
S(x,d)=-e(x(\alpha),d(\beta))+e(x(\beta),d(\alpha)).
```
This follows by evaluating $`\partial U=x\cup d`$ on the trivial-action subgroup. The local correction is unchanged. Here $`\gamma`$ fixes the roots in the limit. The symmetric forms $`S`$ span all symmetric forms on $`M`$ by the evaluation span and bilinearity in the two tuples. For $`d=cy`$ the conjugate subtraction gives $`S(x,cy)-S(cx,y)`$.

If $`r`$ is even, choose $`0\ne x\in X^+`$ and $`y\in X`$ with $`y^-\ne0`$. The value $`-2S(x,y^-)`$ can be made nonzero. Thus at least one of a finite list of new single directions has rank two by §1. Take it as $`u`$. If $`r`$ is odd, take any one admissible moving prime as $`u`$. In both cases write the old matrix as
```math
H(u,0)=uA_1+u^2A_2+O(u^3),\qquad W=\ker A_1.
```
All unused directions are set to zero. The even-dimensional space $`W`$ is exactly the space whose elements lift to $`\mathbb Q_p[u]/u^2`$, by applying the displayed differential. The opposite conjugate classes lift as well.

## 4. A mixed derivative from an iterated commutator

Choose lifts of a basis of $`W`$ to old classes $`x`$ over $`\mathbb Q_p[u]/u^2`$ and use the conjugate lifts $`d=cy`$ in the inverse twist. Use subscripts 0 for reductions modulo $`u`$. At each stage take inertia $`\sigma`$ at the old moving prime for $`u`$ with old logarithm 1. This inertia fixes $`L`$, the Tate module and the roots of unity. Take a finite spanning list of central evaluation tuples from §3. At each precision adjust the corresponding $`\alpha,\beta\in J`$ by old moving inertias to make their old tame character exponents zero. Each inertia surjects onto its own cyclic quotient and is trivial on the others. The adjustments preserve the central evaluations, since these Kummer classes are unramified at the moving good primes. At zero their representatives on the old support may differ from inflated central representatives by a coboundary, which vanishes on $`J`$.

Put $`\kappa=[\sigma,\alpha]`$ and $`k=[\kappa,\beta]`$. For a crossed homomorphism, evaluation at $`\kappa`$ is the action of $`\sigma-1`$ on its value at $`\alpha`$ because $`\alpha`$ acts trivially. Hence
```math
x(\kappa)=u x_0(\alpha),\qquad d(\kappa)=-u d_0(\alpha).
```
Both $`\kappa,\beta`$ act trivially, so $`x(k)=d(k)=0`$. Compare new directions with Frobenius limits represented by $`\gamma k`$ and $`\gamma`$. As before all required Tate, radical and abelian data agree, including the old exponents. Choose $`\gamma`$ with §4's conditions for a new prime, keeping the old arithmetic data fixed. The primitive changes by
```math
U(k)=-e(x(\kappa),d(\beta))+e(x(\beta),d(\kappa))
      =uT(x_0,d_0),
```
where
```math
T(s,t)=-e(s(\alpha),t(\beta))-e(s(\beta),t(\alpha)).
```
The local correction does not change. At the conjugate place the old inertia logarithm is $`-1`$ in the transported basis. After subtracting the two place contributions the change of pairing is therefore
```math
u\{T(x_0,cy_0)+T(cx_0,y_0)\}.                   \tag{1}
```
The plus sign comes from the two separate sign changes of the old and the new logarithms.

The forms $`T`$ are alternating. They span all alternating forms on $`M`$, since elementary forms on two distinct slots are obtained by bilinearity from evaluation tuples supported in the two slots with nonzero Weil pairing. In (1) the mixed-sign blocks cancel, and the minus-minus block vanishes because $`\dim M^-\le1`$. The remaining form is twice the plus-plus block restricted via the injection $`X\to M^+`$. Such restrictions span every alternating form on $`W`$.

For each pair of new directions take their normalized difference. Its first-order matrix at the origin is zero on **all** of $`X`$. Indeed the same commutator calculation over $`\mathbb Q_p`$ gives $`x_0(\kappa)=d_0(\kappa)=0`$ for all central classes, whether or not they lift along $`u`$. Finitely many pairs suffice by finite dimension. Each can be realized with the old prescriptions using §2's precision argument. Their joint first derivative in the new variables is linear, so no mutual prescriptions between the new primes are needed.

## 5. Choice of a line

Write $`v`$ for any linear combination of the new differences. With the old model identified on setting $`v=0`$, write
```math
H(u,v)=uA_1+u^2A_2+uvC+v^2B_2+O((u,v)^3).
```
There is no term linear in $`v`$ by §4. On the lifts of $`W`$ over the dual numbers the $`v`$-Bockstein pairing is $`u C|_W`$. Corrections of order $`u`$ in either lift multiply a zero constant derivative. The same applies to a change of the pairing or of the bases. Terms from differentiating a change of basis against the old differential vanish on both lifted arguments. Consequently the possible $`C|_W`$ span all alternating forms on $`W`$, by (1).

Let $`W'=\operatorname{rad}(A_2|_W)`$. This space has even dimension. Choose $`v`$ so $`C|_{W'}`$ is nonsingular and clear denominators in that choice. Empty determinants are 1. In a basis adapted to $`W'`$, the determinant of the restricted form
```math
(A_2+tC+t^2 B_2)|_W
```
has lowest coefficient at $`t^{\dim W'}`$ equal to
```math
\det(A_2\text{ on }W/W')\,\det(C|_{W'})\ne0 .
```
Indeed the rows in $`W'`$ all contribute a factor $`t`$, and the constant upper-right block is zero. This step prevents an uncontrolled $`t^2 B_2`$ term from cancelling the desired contribution. Choose an integral $`t`$ avoiding the finitely many roots.

On the line $`(u,v)=(z,tz)`$, choose a basis adapted to $`W`$. Factoring $`z`$ from the first $`m-\dim W`$ rows and $`z^2`$ from the remaining rows gives a block triangular matrix at zero. Its determinant there is
```math
\det(A_1\text{ on }X/W)\,\det((A_2+tC+t^2B_2)|_W)\ne0 .
```
Thus the order is $`m+\dim W`$. For even $`r`$ this equals $`r+(r-2)`$, and for odd $`r`$ it equals $`(r-1)+(r-1)`$. This proves the claim under the stated inputs.

For $`r=2`$ the second block is empty and the earlier first-order calculation is recovered. For $`r=3`$ the first block is empty and an alternating plane must appear at degree two. The argument says nothing about the order on the genuine one-variable anticyclotomic tower alone, where the auxiliary directions are absent. It also leaves the real comparison of §5 of the Selmer note open.

**Check of the signs.** In a separate finite calculation, take tuples $`(b,x,d,U)`$ with scalar action $`b=1+s u`$, dual action $`b^{-1}`$ and multiplication
```math
(b,x,d,U)(b',x',d',U')
  =(bb',x+bx',d+b^{-1}d',U+U'-e(x,b^{-1}d')).
```
The formula for the commutator $`k`$ of §4 of this note agreed with direct multiplication in 6,214 instances over $`\mathbb F_p[u]/u^2`$ for $`p=3,5,7`$, including both $`s=1`$ and $`s=-1`$ for the inertia element. This checks the cochain sign calculation only. There has been no formal verification of the marked arithmetic construction.
