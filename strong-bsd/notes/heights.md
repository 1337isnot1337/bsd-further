# Which periods would a higher derivative have to contain?

This deduction uses an **additional paper hypothesis**, the period orbit bound in the December monodromy paper. It is a constraint on a putative proof, and does not prove strong BSD. In particular we do not assume that a logarithmic Mellin derivative is a period of an algebraic variety.

## Statement

Take a finite list of pairwise nonisogenous elliptic curves $`E_a/\mathbb Q`$, where isogenies are over $`\mathbb Q`$. On each choose points $`P_{a1},\ldots,P_{ar_a}\in E_a(\mathbb Q)`$ independent modulo torsion. Write $`B_a`$ for the Néron–Tate bilinear form with diagonal the full canonical $`x`$-height, as in the October 7 formula.

Let $`F`$ be generated over $`\overline{\mathbb Q}`$ by $`2\pi i`$, logarithms of positive rational numbers, the periods and quasiperiods of the listed curves, and the following additional periods on each curve.

* Integrals of algebraic differentials of the first kind along paths between rational points.
* Absolute-cycle periods of algebraic differentials of the third kind on the curve punctured at two rational points.

Only algebraic de Rham classes and integral or rational Betti cycles are meant. Any finite subset of these periods will suffice at a time.

**Claim under the orbit bound.** The collection
```math
\left\{B_a(P_{ai},P_{aj}):\,a,\ 1\le i\le j\le r_a\right\}
```
is algebraically independent over $`F`$. In particular the nonempty full regulators of pairwise nonisogenous curves are algebraically independent over the corresponding field. The conclusion concerns entries for independent points. It does not extend to arbitrary redundant lists of points.

## 1. A height as a relative period up to lower terms

Work first on one curve, writing $`P_i=P_{ai}`$. Put $`U_i=E\setminus\{O,P_i\}`$. Choose a rational $`X`$ such that $`X`$ and all $`X+P_j`$ lie in every $`U_i`$. The group is infinite whenever there is something to prove, and only finitely many choices are forbidden. Take an algebraic differential $`\alpha_i`$ defined over $`\mathbb Q`$ with simple poles at $`P_i,O`$ of residues $`1,-1`$, and no other poles. Existence follows from the residue sequence. Let $`\omega`$ be a rational invariant differential. There is a unique complex number $`z_i`$ such that $`\alpha_i+z_i\omega`$ has purely imaginary periods. Indeed the two real equations on an elliptic period basis have nonsingular matrix, since the ratio of the two periods of $`\omega`$ is nonreal. The small loop already has purely imaginary period. The equations use only elements of $`F`$, since the conjugates are integrals over conjugate cycles. Thus $`z_i,\overline{z_i}\in F`$.

For a path $`b_j`$ in $`U_i`$ from $`X`$ to $`X+P_j`$, let $`l_{ij}=\int_{b_j}\alpha_i`$. The local Néron function for the degree-zero divisor $`(P_i)-(O)`$ at the real place, evaluated on $`(X+P_j)-(X)`$, is
```math
-\Re\int_{b_j}(\alpha_i+z_i\omega).
```
In fact the negative real integral is single valued up to a constant, has the required logarithmic singularities, and is harmonic off the divisor. These properties determine the difference of values. At finite primes, the pairings are rational multiples of $`\log p`$, by local intersection theory with vertical correction on a regular model. Only finitely many are nonzero. Equivalently use the difference of the local canonical heights of four points. Their global sum for the origin divisor, with $`\widehat h=B/2`$ on the diagonal, is
```math
\widehat h(X+P_j-P_i)-\widehat h(X+P_j)
       -\widehat h(X-P_i)+\widehat h(X)=-B(P_i,P_j).
```
Consequently
```math
B(P_i,P_j)=\tfrac12(l_{ij}+\overline{l_{ij}})+b_{ij},\qquad b_{ij}\in F.\tag{1}
```
Here $`\overline{l_{ij}}`$ is itself the integral of the same rational differential along the conjugate path. Both paths have the same boundary because their endpoints are rational. Their difference is an absolute cycle of $`U_i`$. In particular
```math
B(P_i,P_j)-l_{ij}\in F .\tag{2}
```
The distinction between conjugating the path and conjugating a point of a complex monodromy orbit matters. Equation (2) is an equality of actual period expressions before varying the matrix.

## 2. The Kummer translations are independent

Use $`V_a=T_2E_a\otimes_{\mathbb Z_2}\mathbb Q_2`$, $`K`$ the kernel of the joint Galois representation on all $`V_a`$, and $`\Gamma`$ its image. The Weil pairing shows that $`K`$ acts trivially on the Tate line. The image of the simultaneous Kummer map
```math
K\longrightarrow\bigoplus_a V_a^{r_a},\qquad
 \sigma\longmapsto (\kappa_{ai}(\sigma))_{a,i}
```
spans the whole right side over $`\mathbb Q_2`$.

Here are the inputs for this assertion. Faltings's semisimplicity and isogeny theorems make the $`V_a`$ simple and pairwise nonisomorphic as $`\Gamma`$-modules, with scalar endomorphisms. Indeed $`\operatorname{End}_{\mathbb Q}E_a=\mathbb Z`$ even in the geometric CM case. Bogomolov's homothety theorem for the product abelian variety supplies a common central scalar $`u\ne1`$ in the dyadic image. Hence $`H^1(\Gamma,V_a)=0`$, since for a cocycle $`c`$ commutation with $`u`$ gives $`(u-1)c(g)=(g-1)c(u)`$. By inflation–restriction the Kummer classes remain linearly independent on $`K`$, since the Kummer map from $`E_a(\mathbb Q)\otimes\mathbb Q_2`$ is injective. The span in question is a submodule by cocycle equivariance. If proper, some nonzero map to a simple factor kills it. Such a map is a scalar linear combination of projections for one $`a`$, contradicting the independence just established.

## 3. The central commutator

Use the relative homology of the pair
```math
W_{ij}=H_1(U_i,\{X,X+P_j\};\mathbb Q_2)
```
in Betti coordinates with dyadic comparison. Its three successive pieces, from bottom to top, are a small loop $`\mathbb Q_2(1)`$, the ordinary $`V=V_a`$, and the one-dimensional boundary space with chosen generator $`[X+P_j]-[X]`$. On a splitting of this filtration an element $`\sigma\in K`$ acts by
```math
\begin{pmatrix}
  1 & u_i(\sigma) & *\\
  0 & 1 & v_j(\sigma)\\
  0 & 0 & 1
 \end{pmatrix}.
```
The column $`v_j`$ is the Kummer translation of $`P_j`$. Indeed filling the punctures gives the path extension in $`E`$, where lifting a path after translating its start to $`O`$ through the covers $`[2^n]`$ records successive division points of $`P_j`$. The row $`u_i`$ is the pairing with the Kummer translation of $`P_i`$, up to the common sign of the duality conventions. To see this, the lower two pieces form $`H_1(U_i)`$. By Poincaré duality this is $`H^1(E,\{O,P_i\})(1)`$, dual with twist to the path extension for $`P_i`$. Its row is therefore the negative dual translation, with $`V`$ identified with $`V^\vee(1)`$ by the Weil form $`e`$. These assertions on $`K`$ are independent of the chosen splittings.

The commutator of $`\sigma,\tau\in K`$ has only the top-right off-diagonal entry. Writing $`x_i=\kappa_{ai}(\sigma)`$, $`y_i=\kappa_{ai}(\tau)`$, that entry is up to sign
```math
e(x_i,y_j)+e(x_j,y_i).\tag{3}
```
This is symmetric, including the factor two on the diagonal. The joint span over all curves and pairs $`i\le j`$ is full. By bilinearity and §2 one may test (3) on vectors supported in a single slot of $`x`$ and a single slot of $`y`$, choosing their Weil pairing nonzero. This isolates exactly the desired coordinate. The diagonal factor is nonzero over $`\mathbb Q_2`$.

## 4. Applying the extra hypothesis

A purported polynomial relation after clearing denominators uses only finitely many periods. Form a direct sum of the cohomologies of the above smooth open curves relative to the indicated disjoint pairs of points and the additional systems needed for the coefficients in $`F`$. A logarithm of $`a>0`$, $`a\in\mathbb Q\setminus\{1\}`$, for example, uses the path from 1 to $`a`$ on $`\mathbb G_m`$ with differential $`dz/z`$. A pair of distinct points on a smooth curve is a smooth, possibly disconnected divisor. No conjectural motive for a derivative of an $`L`$-function is being inserted.

On the auxiliary systems for $`F`$, commutators from $`K`$ act trivially. Pure pieces are fixed, and in a two-step system the action on each piece is trivial and the remaining translations commute. On the relative systems for $`l_{ij}`$ the commutators are translations from the boundary to the small loop. A subgroup of a vector group in characteristic zero has Zariski closure its linear span. Hence over $`\mathbb Q_2`$ the connected monodromy contains the full vector group of simultaneous independent translations in (3), fixing the coefficient systems. The choices of loop and boundary in Betti homology are rational. The inclusion of this rational vector group in the connected group descends by the rationality assertion of the orbit theorem, and thus holds over $`\mathbb C`$. Equivalently one may use dual cohomology matrices, with the inverse transpose action.

The orbit theorem preserves every algebraic polynomial relation on the inverse comparison matrix under these translations. Each $`l_{ij}`$ changes by an independently arbitrary complex multiple of $`2\pi i`$, the small-loop integral. All coefficients in (2) are fixed. A nonzero polynomial in the proposed height entries cannot vanish after every translation, which proves the claim. The determinant of a generic symmetric matrix is nonconstant, and these matrices for different curves use disjoint variables. This gives the regulator assertion.

## Consequence for strong BSD

Let $`E/\mathbb Q`$ have rank at least two. Suppose one tries to recover $`C_E/\Omega_E`$ by algebraic operations on elliptic periods, logarithms of positive rational numbers and the normalized leading terms of finitely many rational elliptic curves of ranks zero and one. In rank one the October input makes each such term a rational multiple of a single point height. Curves isogenous to one another may be grouped using isogeny invariance of heights up to the degree. None is isogenous to $`E`$. Under the period orbit hypothesis, **if strong BSD is true for $`E`$, the proposed recovery is impossible**. Its predicted value is a nonzero rational multiple of a determinant transcendental over this coefficient field. This also applies to any finite collection of auxiliary rank-one twists. It does not rule out analytic limits or a construction using genuinely new relative periods.

The computations in this note do not prove that $`C_E/\Omega_E`$ is a period, that it has the monodromy in (3), or that its ratio to the regulator is rational. Those would require additional arguments.

The orbit theorem and permitted systems are in lines 3210–3225 and 3363–3389 of [Monodromy / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex). The height convention is in lines 27–44 of [exact-low / build/sections/01-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/01-introduction.tex). This is an unformalized deduction from that separate orbit theorem together with classical duality, Kummer theory, the homothety and isogeny theorems and the Néron height decomposition.

## 5. A larger coefficient field

For a single $`E`$, retain the hypothesis on period orbits. The following extension distinguishes height data on the rational points from height data on the other isotypic components, including when $`E`$ has complex multiplication.

Write $`A=\operatorname{End}^0_{\overline{\mathbb Q}} E`$, and let $`L=\mathbb Q`$ in the non-CM case and $`L`$ be the CM field otherwise. Let $`T/\mathbb Q`$ be any finite Galois extension containing $`L`$. Put
```math
W=E(T)\otimes\mathbb Q,\qquad W_0=\ker(\operatorname{Tr}_{T/L}:W\to E(L)\otimes\mathbb Q).
```
Then
```math
W=A\cdot E(\mathbb Q)\oplus W_0 .
```
Indeed, in the CM case the action on invariant differentials identifies the endomorphism field of definition with $`L`$. A nonzero purely imaginary endomorphism interchanges the two eigenspaces of complex conjugation on $`E(L)\otimes\mathbb Q`$ invertibly. Thus a rational free basis is an $`A`$-basis there. Averaging over $`\operatorname{Gal}(T/L)`$ is an $`A`$-linear projection with kernel $`W_0`$. This kernel is stable under the full Galois group since $`L/\mathbb Q`$ is Galois.

**Enlargement.** In the independence assertion for the rational basis, one may adjoin to the coefficient field all of the following numbers.

* Absolute Néron–Tate pairings of points of $`W_0`$, for all $`T`$ as above.
* Periods of $`H^1`$ of abelian varieties over number fields, integrals of first-kind differentials on smooth projective curves between algebraic points, absolute periods of third-kind differentials on such curves with the poles removed, and logarithms of nonzero algebraic numbers.

For the proof take a finite list. Enlarge $`T`$ to include all fields of definition, conjugates, punctures and endpoints. This preserves the trace-zero condition. Include the Tate modules of the auxiliary abelian varieties and Jacobians in the product defining $`K`$, now over $`T`$. The same homothety argument works. Complete the rational basis to an $`A`$-basis of $`W`$ with the remaining elements in $`W_0`$, scaling to actual points. Their joint Kummer span on $`K`$ is full. In fact a proper submodule of $`V^m`$ for $`m`$ basis elements, by semisimplicity, is annihilated by a nonzero equivariant map $`V^m\to V`$, even when $`V`$ is reducible. Its coefficients belong to $`A\otimes\mathbb Q_2`$ by Faltings. Kummer injectivity and independence over this algebra rule out that map. The argument uses $`E(T)\otimes\mathbb Q_2`$ as a free $`A\otimes\mathbb Q_2`$-module and does not require the latter algebra to be a field.

Include relative systems as in §1 for all pairs of auxiliary points and all their conjugates. Heights on $`W_0`$ can be computed by averaging the local construction over embeddings of $`T`$. In the complex terms retain both a relative path integral and its conjugate, using the conjugate system for the latter. Unlike (2), their difference need not be an absolute period. The normalized differentials still use only absolute periods and their conjugates, and finite terms use rational multiples of logarithms of primes. The choices of auxiliary $`X`$ can be made over the rationals in positive rank, avoiding finitely many points.

In the span of commutators take the two Kummer arguments supported in rational slots only. This is legitimate by bilinearity of the simultaneous commutator formula. Both arguments then vanish on every point of $`W_0`$ and every conjugate thereof, by functoriality under endomorphisms. Hence the commutators so obtained fix all those relative periods. They also fix the extra pure and two-step systems. Passing to the connected orbit as in §4 proves the enlargement. Taking unions is legitimate since a polynomial relation involves only finitely many numbers.

## 6. What the Heegner difference quotients measure

Assume $`r\ge2`$. Let $`K'`$ be an imaginary quadratic field of discriminant less than $`-4`$ in which every prime of $`N`$ splits. Use classical Heegner points $`y_n`$ in the ring class fields $`K'_n`$, mapped to $`E`$ by a parametrization taking the cusp at infinity to zero. Take $`n`$ squarefree supported on inert primes away from the level and discriminant. The norm relations give, modulo torsion,
```math
\operatorname{Tr}_{K'_n/K'}y_n
 =\left(\prod_{\ell\mid n}a_\ell\right)\operatorname{Tr}_{K'_1/K'}y_1=0.
```
Indeed a nontorsion point on the right at conductor one would imply rank one over $`K'`$ by Kolyvagin's theorem. Already this proves orthogonality to $`E(K')`$ for the height pairing.

In the CM case every prime ramified in $`L`$ divides the conductor of $`E`$. At a good prime the inertia action on the prime-to-residue-characteristic Tate module is trivial, hence also trivial on geometric endomorphisms by their faithful action on that module. Such a ramified prime therefore splits in $`K'`$ and is unramified in $`K'_n/K'`$. In particular $`K'_n`$ cannot contain $`L`$, so $`K'_n\cap L=\mathbb Q`$. The trace of $`y_n`$ down to $`L`$ from $`K'_n L`$ is thus its trace from $`K'_n`$ to $`\mathbb Q`$, which vanishes modulo torsion. In either case the points and all their conjugates lie in the spaces $`W_0`$ of §5.

Here is an explicit finite difference calculation. Write $`h=[K'_1:K']`$, take one such inert prime $`\ell`$, and let $`\sigma`$ generate the cyclic group of $`K'_\ell/K'_1`$ of order $`\ell+1`$. For a character $`\Psi`$ of $`\mathcal G=\operatorname{Gal}(K'_\ell/K')`$ put $`P_\Psi=\sum_{g\in\mathcal G}\Psi(g)^{-1}g y_\ell`$. In the group of points tensored with $`\mathbb C`$ one has
```math
Z_\ell=\sum_{i=0}^{\ell} i\sigma^i y_\ell-\frac{\ell a_\ell}{2}y_1
 =\frac1h\sum_{\Psi(\sigma)\ne1}\frac{P_\Psi}{\Psi(\sigma)-1}.
```
Indeed the sum of $`i w^i`$ for $`0\le i\le\ell`$ is $`(\ell+1)/(w-1)`$ for nontrivial $`(\ell+1)`$-st roots $`w`$, and $`\ell(\ell+1)/2`$ for $`w=1`$. Apply the character projections $`P_\Psi/(h(\ell+1))`$ and the norm relation. Orthogonality for the Hermitian extension gives
```math
B(Z_\ell,Z_\ell)=h^{-2}\sum_{\Psi(\sigma)\ne1}
                 \frac{B(P_\Psi,P_\Psi)}{|\Psi(\sigma)-1|^2}.
```
The identity uses no uniformity assumption on the local constants in twisted Gross–Zagier formulas.

Orthogonality of the underlying points alone would not preclude a numerical coincidence between determinants. Under the additional orbit hypothesis, §5 excludes even an **algebraic relation** of the rational regulator over the field obtained by adjoining all these Heegner heights to the listed lower periods. Thus if strong BSD holds, no finite algebraic expression in those data computes $`C_E/\Omega_E`$. This does not exclude a limit of real numbers, or a comparison using division by integers followed by a lift involving a rational point. The latter operation can introduce the very height periods missing from $`W_0`$.
