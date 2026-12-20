# A vector of leading Heegner classes and the size of its lifts

Calculation, December 19, 2026. The principal conclusion is a conditional identity in the rational $`p`$-adic point space. It gives a scalar whose valuation can be determined under a separate comparison. The archimedean size of a lift of a residue class does not supply that comparison.

## 1. Hypotheses and conclusions

Use the fields, odd prime, splitting hypotheses, finiteness, sign decomposition $`M=M^+\oplus M^-`$ and marked arithmetic inputs of

[`mixed.md`](mixed.md)

In particular $`\dim M^+=r\ge2,\ \dim M^-=1-(r\bmod 2)`$, and $`n=\dim M`$ is odd. We use the mixed obstruction computation there as a conditional input. The additional section references below are to the October 7 low-corank paper, commit `da599f2cecbc41da346df8a6f7af76ef37f27771`, in

[exact-low / build/sections](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections)

Use §3, lines 168–209, 437–482, for duality, localization triangles and Kummer complements, §4, lines 264–303, for the alternating sign, and §6, lines 78–103, 196–368, for the CM orbit and primitive identities (9)–(13). The last reference includes the ordinary canonical level construction when the elliptic target has bad reduction at $`p`$.

Keep only **active** tame directions whose logarithms vanish at all the fixed places, including both places over $`p`$, at each working precision. Such directions occur in the proof of the mixed calculation. When $`r`$ is odd choose a fresh such prime for the initial direction there. Keep independent auxiliary columns for the exponent hypotheses of the October paper, then set those columns and the genuine anticyclotomic variable to zero. Trace away the unused columns by (13). Each contributes its nonzero central factor $`\operatorname{tr}\gamma_j-2`$ to the point series and its square up to units to the determinant. We work with these columns removed. Write
```math
R=\mathbb Q_p[[u_1,\ldots,u_e]],\qquad
 F=\prod_{j\ {\rm active}}(\operatorname{tr}\gamma_j-2)\ne0.
```
Everything below is at the characteristic-zero origin. No assertion is made about arbitrary specializations of the $`p`$-local Kummer condition off this slice.

Let $`J`$ denote the minimal alternating differential with Kummer conditions at both $`p`$-places. Choose degree-one bases at zero from a full free point basis over $`\mathbb Z_p`$, and the conjugate-dual bases in degree two. Write $`P(J)`$ for the column with entries $`(-1)^{i+1}\operatorname{Pf}(J_{\widehat i})`$, deleting row and column $`i`$. Use $`Z`$ for the weighted global Kummer class of the full Heegner orbit, with unnormalized trace and no $`p`$-Euler factor. The convention for both characters is chosen so its logarithm at $`w`$ uses the weights in the undepleted CM series of §6. Inverting the character in both definitions only changes the parameter coordinates.

**Claim under the preceding inputs.** After finitely many enlargements of the tuple there is $`g\in R`$ with
```math
Z=F g\,P(J),\qquad
              [Z]_{r-1}=F g(0)\,[P(J)]_{r-1}.                  \tag{1}
```
Here brackets select the homogeneous part of the stated total degree. The first nonzero part of $`P(J)`$ has degree $`r-1`$, lies in $`M^+`$, and its coefficients span $`M^+`$. Parts of lower degree in $`Z`$ vanish. This much permits $`g(0)=0`$.

**Additional assumption for nonvanishing and the valuation.** Assume the integral unit comparison and the central volume calculation (*) of §§2–3 of

[`selmer.md`](selmer.md)

for the enlarged tuples. Only with these additional assumptions do we conclude
```math
g(0)\ne0,\qquad
         2v_p(g(0))=v_p\left(
          \frac{c_E^2\prod_\ell c_\ell(E)^2\,\#\mathrm{Ш}(E/K)}
               {\# E(K)_{\rm tors}^2}\right).                    \tag{2}
```
The scalar uses a chosen basis, orientation and trace. The result does not identify it as a rational number or assert equality of scalars at different primes.

## 2. The Kummer complex and the point class

At either place over $`p`$ the local representation on this slice is constant. Its Kummer complex is obtained by tensoring the fixed one with $`R`$. The local cup on the two Kummer lines is zero by finite Kummer orthogonality, with the nullhomotopy and exact complement of §3, lines 451–466. The conjugate place carries the opposite character. At all other finite places in the diagrams the rational local complex is contractible in this completion, as in the mixed calculation. Thus the conjugate self-duality applies with Kummer conditions at both places. The induced coefficient pairing is $`e(a,b')+e(b,a')`$, where $`e`$ is the alternating Weil pairing. Its compact cup is graded skew of shift $`-3`$. Antisymmetrizing gives a perfect pairing on the minimal model, and the chain identity $`P(x,\partial y)=-P(y,\partial x)`$ makes its differential skew with zero diagonal. This argument uses the constancy of both local characters at $`p`$. At zero the cohomology is $`M,M^*`$ in degrees 1 and 2, with zero other cohomology, by finite Sha and duality. Hence $`J`$ has size $`n`$ and $`J(0)=0`$.

For the point class, at a finite stage of squarefree conductor $`s`$ take the image of the conductor-$`s`$ CM point under the modular parametrization. Trace first to the field cut out by the active characters. Under Shapiro the Kummer class gives the group-ring class over $`K`$ whose restriction is the sum of the conjugate point classes with the corresponding group weights. The local terms at $`p`$ are Kummer since the two places split completely in this field. At a fixed Artin precision $`(p^b,(\mathbf u)^j)`$ the group-ring maps exist for all sufficiently deep stages, since $`(1+u_i)^{p^h}\equiv1`$ there for sufficiently large $`h`$. Take the marked limits of these classes. Concretely, choose representatives in the finite free models at the stages, with the local Kummer lifts and comparison homotopies, and pass to the compatible reductions of their coordinates. One can use increasing working precision and the same ultrafilter as for the models. Nullhomotopies on the local finite lines and cochain boundaries survive by the marked-operations input. After inverting $`p`$ and completing, this gives $`Z\in\ker J`$. The local representatives are determined by their logarithms after inverting $`p`$. No inverse of a growing group order occurs here.

Represent logarithmic localization at $`w`$ by a row $`\ell`$ on degree one, with $`\ell(0)=\log_w`$. The exact primitive $`F_0=P_p(V_p)c_E^{-1}\log_{\omega_E}\varphi`$ of §6 (9) gives
```math
b_w^0=\frac{P_p(1)}{c_E}\,\ell Z .           \tag{3}
```
Indeed at genuine parameter zero the disk measure is evaluated at its center. On the conductor-$`s`$ centers the canonical $`p`$-quotient translates the ideal class by the oriented prime over $`p`$. Its weight is one by the active prescription. This applies to the square of the quotient as well. Thus the Euler polynomial evaluates at 1. Here $`P_p(1)=L_p(E,1)^{-1}`$. All conjugates are summed once. A change of initial point by an orbit translation amounts to a group-like factor with constant 1. Torsion cusp corrections have zero logarithm.

## 3. Passage to strict conditions

First make $`w`$ strict, retaining the finite condition at $`\bar w`$. The fiber of localization to the $`w`$-line has differential $`\binom{J}{\ell}`$. Next make $`\bar w`$ full. Its added singular line is dual to the $`w`$-Kummer line. By adjointness the boundary projected to the old degree-two term is represented by $`\ell^t`$ up to sign and a column in the image of $`J`$. A column operation removes the latter. In compatible local bases the resulting matrix therefore has the form
```math
\begin{pmatrix}J&\pm\ell^t\\ \ell&c\end{pmatrix}.
```
The last entry need not be calculated. Since $`n`$ is odd, $`\det J=0`$ and $`\operatorname{adj}(J)=P(J)P(J)^t`$. Both identities follow by Pfaffian expansion, or by reduction of a generic alternating matrix to paired blocks and a last zero row. Thus the determinant of the displayed matrix is $`\pm(\ell P(J))^2`$.

To track the central normalization choose the point basis $`Q_i`$ adapted to the logarithm by an invertible integral change of basis. Put $`a_0=\log_w Q_1`$, so $`\ell(0)=(a_0,0,\ldots,0)`$. The pivot on $`Q_1`$ and the added coordinate has determinant $`\pm a_0^2`$ at zero. The remaining central bases are $`Q_2,\dots,Q_n`$ and their conjugate duals, since the two localization maps at zero just remove the first primal and dual coordinates. Thus on any line where the strict determinant is nonzero, its first coefficient $`\Delta`$ in the minimal bases of (*) satisfies
```math
v_p(\Delta)=2v_p\bigl(\operatorname{lc}(\ell P(J))/a_0\bigr),
                                                                    \tag{4}
```
where $`\operatorname{lc}`$ denotes the first nonzero coefficient on that line. Changes of the full free basis have determinant a $`p`$-adic unit. This accounts for the possible valuation of $`a_0`$, even at bad reduction.

## 4. The leading Pfaffians

Write $`J=J_1+J_2+\cdots`$ in homogeneous parts and use a basis separated by conjugation, possible integrally for odd $`p`$. The first form has only cross-sign entries. Indeed the tame logarithms are anticyclotomic, the local finite lines are unchanged, and conjugating the global obstruction pairing negates it on equal-sign arguments. The same compact cup computation as in §2 of the mixed note applies. At the $`p`$-places the scalar primitive now exists by Kummer isotropy, and the local obstruction and its chosen finite-place correction are zero since the logarithm of the deformation is zero there.

If $`r`$ is odd then $`J_1=0`$, and a Pfaffian minor of size $`r-1`$ has degree at least $`r-1`$. If $`r`$ is even, $`J_1`$ pairs $`M^+`$ with one minus line, so a matching in a Pfaffian can use at most one linear entry. The minimum degree is again $`r-1`$. Deleting the minus line in this case gives degree at least $`r`$. Write $`P_*=[P(J)]_{r-1}`$. We have $`P_*\in M^+[\mathbf u]`$. The mixed determinant result and §3 show $`\ell(0)P_*\ne0`$ as a polynomial.

In even rank the first-order commutator tests of §3 of the mixed note on all of $`M`$ give every cross-sign form, by taking differences. Use enough directions that the linear map from the space of directions to $`(M^+)^*`$ given by this column is surjective. For odd rank start with at least two active variables as well. Retain an old tuple on which $`P_*`$ is nonzero.

Take an old direction $`a\ne0`$ where $`J_1(a)`$ has maximal rank (zero for odd $`r`$, two for even $`r`$). Put $`W_a=\ker J_1(a)`$. This is $`M^+`$ for odd $`r`$ and a hyperplane of $`M^+`$ for even $`r`$. Its dimension is odd. In a basis adapted to the first form, $`P_*(a)`$ is the Pfaffian vector of $`J_2(a)|_{W_a}`$ up to the nonzero factor from the first paired block and the basis change. This follows by selecting the linear pair first when it is present. In particular the vector vanishes exactly when that restricted alternating matrix has nullity at least three.

For this $`a`$, further pairs of fresh variables supply tangent differences $`v`$ with
```math
J_1(v)=0,\qquad
         (\partial_v J_2)(a)|_{W_a}
               \text{ spanning }\bigwedge^2 W_a^*.               \tag{5}
```
To see this, lift the elements of $`W_a`$ over the old dual numbers in direction $`a`$. Apply §4 of the mixed note to their full Kummer complex, with the local justification above. Take inertia at any old prime whose coefficient in $`a`$ is nonzero. In the iterated commutator calculation $`u`$ is multiplied by that nonzero coefficient. The forms in (1) of the mixed note restrict to twice arbitrary alternating forms on $`W_a\subset M^+`$. The use of directions over a finite extension of $`\mathbb Q_p`$ is harmless here. Choose cochains in a fixed scalar basis, clear denominators and mark the finite list of coefficients in the same arithmetic rings. All new primes are still obtained by ordinary finite Chebotarev prescriptions. Only the resulting tangent combinations need extension coefficients.

**Coprimality.** Factor the gcd of the nonzero old components of $`P_*`$ over $`\overline{\mathbb Q}_p`$. For each irreducible factor choose a nonzero zero $`a`$ with $`J_1(a)`$ maximal. Such a point exists since the excluded linear space has codimension at least two. For these finitely many points adjoin all the tests in (5). On specializing the added variables to zero, inflation identifies the old complex, with the same central bases. A change of the minimal bases that is the identity at zero leaves the leading Pfaffian vector unchanged.

At each chosen $`a`$, $`W`$ varies as a vector bundle in the open set where the first rank is maximal. Trivialize it using a fixed nonzero minor. The map to alternating forms $`b\mapsto J_2(b)|_{W_b}`$ is a submersion at $`a`$, since the directions in (5) leave $`J_1`$ unchanged. On odd-dimensional spaces of dimension at least three the locus of nullity at least three has codimension three. In dimension $`d`$ its largest stratum is obtained by choosing a 3-plane, of parameter dimension $`3(d-3)`$, and a nondegenerate alternating form on the quotient, of dimension $`(d-3)(d-4)/2`$. Larger radicals have smaller strata. For $`d=1`$ the locus is empty. Thus the common vanishing locus of the enlarged $`P_*`$ cannot contain a hypersurface through $`a`$, by the local coordinate criterion for a submersion.

Any common nonconstant homogeneous factor in the enlarged space would restrict to a nonzero positive-degree common factor on the old space, because some old component is nonzero. It would therefore vanish at one of the chosen points. This contradicts the preceding local dimension calculation. The leading components are consequently coprime. Any common nonunit series divisor of $`P(J)`$ would give a positive-degree common homogeneous divisor by taking lowest forms. Hence $`P(J)`$ is primitive in the factorial ring $`R`$.

**Span.** Choose an old $`a`$ with $`P_*(a)\ne0`$ and maximal first rank. On $`W_a`$ the second form has one-dimensional kernel generated by $`P_*(a)`$. In the directions (5) differentiate the equation
```math
(J_2|_{W_a})P_*=0
```
along the affine subspace where $`J_1`$ is constant. Applied to a fixed nonzero kernel vector, arbitrary alternating forms give every functional annihilating that vector. Thus the derivatives of $`P_*`$ span $`W_a`$ modulo the kernel. The vector itself supplies the kernel. For even $`r`$ use two such $`a`$ with distinct hyperplanes, possible by surjectivity of the first column and nonvanishing on a Zariski open set. The two hyperplanes span $`M^+`$. Enlarge once more for this finite set of tests. Coprimality persists by specialization. This proves the coefficient span.

## 5. The proportionality and its normalization

Over the fraction field, $`J`$ has rank $`n-1`$ because some Pfaffian minor is nonzero, and $`JP(J)=0`$. Since $`JZ=0`$, we have $`Z=hP(J)`$ over that field. Primitivity forces $`h\in R`$ by unique factorization. Set $`g=h/F`$. This proves (1) without a nonvanishing assumption on $`g`$.

On the line in the mixed calculation, $`\ell P(J)`$ has order $`r-1`$. Under the separate unit hypothesis, $`b_w^0`$ has that same order, so (3) gives $`g(0)\ne0`$. If $`b`$ denotes its first coefficient, then
```math
b=\frac{P_p(1)}{c_E}\,F g(0)\,\operatorname{lc}(\ell P(J)).
```
Substitution into (*) and (4) gives (2). In rank two, in an ordered basis of signs $`+,+,-`$, if $`(s_1,s_2)^t`$ is the upper-right column of $`J_1`$, the vector after removing $`F`$ is $`g(0)(s_2,-s_1,0)^t`$. Thus the same scalar works for every tangent direction in the tuple. A raw slope in a single column can be computed after removing all the others by (13). The derivative of each extra Euler multiplier has zero contribution since the unweighted trace at zero is torsion.

## 6. A finite trace identity in rank two

For the rest of the note take $`r=2`$. Consider just one active prime $`q`$, with cyclic quotient $`H/K`$ of degree $`m=p^b`$ generated by $`\sigma`$. It splits completely at $`p`$ and at all the bad places. At the two places over $`q`$ it is totally ramified by the inertia prescription. Take the trace $`Y^{\rm raw}`$ of the conductor-$`q`$ Heegner point to $`H`$, and put $`Y=\tau Y^{\rm raw}`$, with $`\tau=\#E(K)_{\rm tors}`$. Its full trace is zero, by the conductor trace relation and the torsion of the conductor-one trace from the simple Gross–Zagier derivative formula with vanishing derivative. Let
```math
D_m=\sum_{j=0}^{m-1}j\sigma^j,\qquad
              N_m=\sum_{j=0}^{m-1}\sigma^j.
```
At stages with $`q\to1`$ and $`a_q\to\operatorname{tr}\gamma\ne2`$ $`p`$-adically, the valuations of $`\#E(\mathbb F_q)=q+1-a_q`$ are bounded, say by $`k`$.

The cyclic cocycle with value $`Y`$ on $`\sigma`$ inflates to a class in $`H^1(K,E)`$. At unramified good places it is locally trivial. Indeed the residue cocycle is trivial by Lang's theorem and inflation–restriction over a finite field. The formal kernel also has vanishing first cohomology by the successive additive residue modules in an unramified extension, lifting compatible solutions by compactness. The split places contribute nothing. At the two ramified good places over $`q`$, multiplication by $`m`$ on the formal kernel is invertible, so the local obstruction is killed by $`p^k`$ by reduction. Consequently
```math
d=p^k\exp\mathrm{Ш}(E/K)[p^\infty]
```
kills the global class. Inflation–restriction is injective on the cyclic cohomology, so there is $`U\in E(H)`$ with $`(\sigma-1)U=dY`$, unique up to $`E(K)`$. The identity $`(\sigma-1)D_m=m-N_m`$ now gives
```math
dD_mY=mU+P,\qquad P=-N_mU\in E(K).
```
The residue of $`P`$ modulo $`mE(K)`$ is canonical for this choice of $`d,Y,\sigma`$. Reduction at the chosen split $`p`$-place gives $`\log_w P\equiv d\log_w(D_mY)\pmod{m\log E(\mathbb Q_p)}`$. This is the local moment appearing in (3), with the explicit scales $`d,\tau`$. It also follows directly by expanding the weights $`(1+u)^j`$ to first order modulo $`m`$. Changing representatives by multiples of $`m`$ does not change this congruence.

Write $`H_{\rm abs}`$ for the absolute canonical height in the convention of the October paper. The identity $`N_m D_m Y=0`$ makes $`D_mY`$ orthogonal to every point of $`E(K)`$. Thus
```math
\boxed{\displaystyle
  \min_{P'\in P+mE(K)} H_{\rm abs}(P')
     =m^2\min_{U'\in U+E(K)} H_{\rm abs}(U')-
         d^2 H_{\rm abs}(D_mY).}                                  \tag{6}
```
The projection to the nontrivial characters determines the term being subtracted. It cannot see the $`E(K)`$ component of $`U`$.

## 7. Two different height scales

Suppose the additional comparison is available for the enlarged rank-two tests below. Then there are sequences in which the second term in (6) dominates the minimum on the left.

Choose the single-column first-order tests of §3 of the mixed note with Frobenius candidates fixing the radicals of all base elements. The compatibility argument in the October paper §4, lines 112–152 and 308–335, allows this while retaining limiting Tate determinant 1, no eigenvalue 1 and the independent fixed character conditions. Equivalently use the common Lie quotient argument there on the whole radical extension. Its translations are acted on by the cyclotomic character, while every abelian Lie quotient on the determinant-one Tate and fixed character side is acted on trivially after a finite extension. This rules out a positive-dimensional intersection. The commutators used to vary the first derivative still fix those radicals. At a finite stage impose only the finite list of radical conditions making the cyclic quotient split at all fixed places and all good places of norm at most a growing bound, avoiding those places for $`q`$ itself. For split pairs use the ideal class generators and the principal relations as in §4. For conjugation-fixed prime ideals the odd-order anticyclotomic logarithm vanishes.

At least one of the single columns in the rank-two first-order test has nonzero strict determinant coefficient after restricting to that column. Under the comparison, (3) and the trace factors give a nonzero limiting $`\log_w D_mY`$ in that column. Where the limits are ultrafilter limits, take a subsequence on which its valuation is fixed and the splitting bound and character depth both tend to infinity. If $`Y`$ has stabilizer of order $`h`$ in the cyclic group, grouping the sum defining $`D_m`$ gives $`D_mY=hD_{m/h}Y`$ modulo torsion since $`hN_{m/h}Y=0`$. The local log of $`D_{m/h}Y`$ lies in the fixed lattice $`\log E(\mathbb Q_p)`$. Thus $`h`$, a power of $`p`$, is bounded. The number $`D`$ of distinct $`K`$-conjugates of $`x(Y)`$ is at least $`m/(2h)`$, so tends to infinity.

In fact $`H_{\rm abs}(Y)\to\infty`$. For a finite place $`v`$ of $`K`$ split completely in $`H`$, let $`q_v`$ be its residue cardinality. In any completion above $`v`$, the $`D`$ conjugates reduce into at most $`q_v+1`$ classes on the projective line. Among ordered distinct pairs the fraction reducing together is at least
```math
\max\left(0,\frac{D/(q_v+1)-1}{D-1}\right).
```
Each such pair contributes at least $`\log q_v`$ to the nonnegative local projective proximity function with valuation normalized by the residue cardinality. Indeed in primitive local coordinates the determinant of a colliding pair is divisible by a uniformizer. By the product formula, summing these finite proximities for a pair and dividing by the field degree is bounded by the sum of its two absolute logarithmic heights plus $`\log 2`$, using the triangle inequality at infinity. Average over the pairs. For any fixed finite set $`S`$ eventually splitting we obtain
```math
2h_x(Y)+\log 2\ \ge\
 \frac1{[K:\mathbb Q]}\sum_{v\in S}
    \log q_v\max\left(0,\frac{D/(q_v+1)-1}{D-1}\right).
```
First let $`D\to\infty`$ and then enlarge $`S`$. The sum of $`\log q_v/(q_v+1)`$ diverges, for example by the pole of the Dedekind zeta function. The canonical and naive absolute heights differ by a fixed bounded amount.

On the complexification of the free point space extend the height inner product as a Hermitian form. Write $`Y_\chi`$ for the orthogonal character projections, each with the factor $`1/m`$. Parseval and the group-ring identity give
```math
H_{\rm abs}(D_mY)
       =m^2\sum_{\chi\ne1}
         \frac{\|Y_\chi\|^2}{|\chi(\sigma)-1|^2}
       \ \ge\ \frac{m^2}4 H_{\rm abs}(Y).
```
The missing trivial projection of $`Y`$ is zero. In contrast, if $`\rho`$ is the covering radius of the fixed free lattice of $`E(K)`$ in its real height metric, the minimum in (6) is at most $`m^2\rho^2`$. The quotient of that minimum by $`d^2H_{\rm abs}(D_mY)`$ tends to zero. Recovering the minimum through (6) would require an absolute error $`o(m^2)`$ in the difference to obtain its normalized limit. A relative error tending to zero in each large term alone need not suffice.

## 8. What an equidistribution argument preserves

For a fixed free lattice $`\Lambda`$ with its height norm, the minimum in a class $`P+m\Lambda`$, divided by $`m^2`$, is the squared distance of $`P/m`$ to the lattice on the real torus. Uniform averaging over all residues tends to the torus integral of this continuous function. The same limit holds for uniform averaging over the image of any fixed finite-index sublattice $`\Lambda'`$ modulo $`m`$. For each fixed nontrivial Fourier character of the torus, its average over the image vanishes once its nonzero value on some element of $`\Lambda'`$ in integer coordinates is no longer divisible by $`m`$. Trigonometric approximation gives the assertion.

Thus even perfect uniform distribution on a subgroup of fixed index gives the same normalized average as on the full lattice. It loses a fixed index in the generating columns, including one caused by multiplying them by a fixed nonzero integer. This observation is conditional on how one samples the residues. It asserts no distribution theorem for varying Heegner points. An unnormalized count or a second measurement could retain the index. Neither (6) nor the preceding estimates provide the required identity between those data and the complex leading coefficient.

## 9. Prescribing a bounded lift in rank two

There is also a positive result about the part of the height missed by Parseval. Use the additional hypothesis of (2). Work modulo torsion in the fixed point lattice $`\Lambda_K=E(K)/E(K)_{\rm tors}`$, and put $`\Lambda_{\mathbb Q}=E(\mathbb Q)/E(\mathbb Q)_{\rm tors}`$. One can recover the heights on a fixed finite-index sublattice of $`\Lambda_{\mathbb Q}`$ by exact differences.

For a single active column $`i`$ write $`Z_i`$ for the point series with the other conductors traced away and their Euler multipliers removed. Thus $`[Z_i]_1`$ is understood as its linear coefficient, with the parameter omitted. By the trace relation and (1), two columns can be chosen so these vectors span $`M^+`$. Take the same $`d`$ for both by increasing $`k`$ if necessary.

We check that the trace residues of §6 converge in $`\Lambda_K\otimes\mathbb Z_p`$ along the marked limits to
```math
d\tau [Z_i]_1.                       \tag{7}
```
Use cyclic degree $`m=p^b`$, and let $`A_b=(\mathbb Z/m)[u]/u^2`$ with the character action of that column. The group-ring Kummer class of $`dY`$ projected to $`E[m]\otimes A_b`$ has zero constant class since $`N_m Y=0`$. By the long exact sequence for the ideal $`(u)`$ it comes from a class $`x_b\in H^1(K,E[m])`$ under multiplication by $`u`$. On restriction to $`H`$ the character is trivial and the coefficient sequence splits. Hence $`x_b|_H`$ is the Kummer class of $`dD_mY`$, which equals the class of $`P`$ there. The difference $`x_b-\delta_m P`$ therefore comes by inflation from $`H^1(\operatorname{Gal}(H/K),E(H)[m])`$. It is killed by a fixed power of $`p`$ since $`E(H)[p^\infty]`$ embeds into $`E(\mathbb Q_p)[p^\infty]`$ at the split place. The same bound removes the ambiguity of $`x_b`$. The restricted-support version uses cochains unramified outside the indicated places, and its degree-one map to absolute cohomology is injective by inflation.

To pass to the limit, use the marked cochain inclusion for multiplication by $`u`$ together with these Kummer classes and the fixed-lattice representatives of $`P`$. At fixed smaller precision the classes $`\delta_m P`$ reduce to the classes of $`P`$ modulo that smaller power, so the compact limit is the Kummer image of the lattice limit. After inverting $`p`$ the bounded ambiguity disappears. At the rational origin multiplication by $`u`$ on degree-one classes into the dual-number complex is injective since global $`H^0`$ vanishes. The class obtained there is precisely the linear coefficient of the series with zero constant class. This proves (7) with the unnormalized weights of §2. A simultaneous inversion of the chosen generator and logarithm just reverses the corresponding coordinate.

There is no required rate of convergence in (7). For each desired $`m=p^b`$ first choose simultaneous stages of higher depth at which (7) is correct modulo $`m`$ for both columns. Pass in each cyclic extension from degree $`p^B`$, $`B\ge b`$, to its subfield of degree $`m`$, replacing $`Y,U`$ by their relative traces. The equation $`(\sigma-1)U=dY`$ descends and the full trace of $`U`$ stays the same. Thus the desired precision holds for the smaller cyclic groups themselves.

Because the two limit vectors span $`M^+`$, their $`\mathbb Z_p`$-span contains $`p^a(\Lambda_{\mathbb Q}\otimes\mathbb Z_p)`$ for some fixed $`a\ge0`$. Given $`P_0\in p^a\Lambda_{\mathbb Q}`$, take integers $`n_i`$ such that $`\sum n_i P_i=P_0+m Q`$ in $`\Lambda_K`$. Work in the compositum of the two selected fields. They are linearly disjoint over $`K`$, since one is totally ramified at its new prime while the other is unramified there. The two trace-zero terms $`D_mY_i`$ are orthogonal by averaging over the first cyclic factor. So
```math
H_{\rm abs}(P_0)
  =m^2 H_{\rm abs}\!\left(\sum_i n_iU_i+Q\right)
       -d^2\sum_i n_i^2 H_{\rm abs}(D_mY_i).                       \tag{8}
```
For fixed $`P_0`$ and sufficiently large $`m`$ it is the unique shortest representative in the free lattice, since every nonzero vector of $`m\Lambda_K`$ has length at least $`m`$ times the positive minimum length of $`\Lambda_K`$. Polarization of (8) recovers the height pairing on this sublattice. This construction uses data on the coboundary solutions $`U_i`$ and rational translates $`Q`$. No formula here evaluates their absolute height from the nontrivial character projections. In particular (8) supplies no independent evaluation of the complex leading coefficient.

**Checks.** Exact integer calculations checked $`JP(J)=0`$, the adjugate identity and the bordered determinant for 40 alternating matrices of sizes 3, 5, 7 and 9. These calculations test the linear algebra only. The marked arithmetic arguments and the enlarged tuple hypotheses have not been formally verified.
