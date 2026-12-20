# Higher rank in the October Selmer argument

> The [odd-prime extension](odd-prime.md) proposes a parity adjustment. Its use of the October argument in higher rank is conditional.

This is a proposed extension of parts of the argument, conditional on the cited arithmetic inputs. It gives an odd-prime calculation of the arithmetic side and a rank-two first-order test. It does **not** identify the complex leading term. The extension has not been formally checked.

References below use the section and equation numbers of OpenAI, *Exact Birch–Swinnerton-Dyer Formula from Low Selmer Corank*, October 7, 2026, at commit `da599f2cecbc41da346df8a6f7af76ef37f27771`. Local source directory

[exact-low / build/sections](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections)

## 1. A twist reduces the number of unknown factors

Assume rank equality, finite Sha, the October twist-density input (§2), and the low-corank theorem. Let the rational rank be $`r\ge2`$, and set $`a=r\bmod 2`$. For any odd $`p`$, the proof of the compatible auxiliary fields lemma in §2 (lines 115–184) goes through with the ranks of the three twists $`E^D,E^{D'},E^{DD'}`$ equal to $`1-a,1-a,a`$. The signs determine these choices after avoiding the density-zero exceptional sets. Retain all splitting and disjointness conditions. Thus for $`K=\mathbb Q(\sqrt D)`$ the ranks over $`K`$ of $`E,E^{D'}`$ are $`n=r+1-a`$ and 1. Here $`n`$ is odd and at least three.

Write $`A=\operatorname{Res}_{K/\mathbb Q}E_K`$, $`t_K=|E(K)_{\rm tors}|`$, and use §2's $`A_E,c_E`$ for the complex area and modular differential multiplier. Let $`R_A`$ be the determinant of twice the absolute Poincaré pairing on a basis of the full free point group over $`K`$. In particular the factor from the field degree is $`2^n`$. Set
```math
Y_K=\frac{\sqrt{|D|}\,c_E^2}{A_E R_A}
       \frac{L^{(n)}(E/K,1)}{n!},\qquad
 T_K=\frac{c_E^2\prod_\ell c_\ell(E)^2\,|\mathrm{Ш}(E/K)|}{t_K^2}.
```
The period and component computations in §2, lines 285–304, are rank independent. Cassels–Milne compatibility for products and restriction of scalars gives $`Y_K/T_K=\delta(E)\delta(E^D)=\delta(E)`$, where $`\delta`$ is the actual leading coefficient divided by the predicted one. The last equality uses low-corank BSD on the twist. There is no binomial coefficient because the Taylor coefficients already include factorials. In the simple-zero case Gross–Zagier makes $`Y_K`$ a squared index in the free lattice. Here the Heegner trace has zero height and is torsion, so that step is unavailable.

## 2. Parity survives although acyclicity fails

Use the strict-at-$`w`$, full-at-$`\bar w`$ complex $`C_w`$ of §4 for $`p=w\bar w`$. At the characteristic-zero origin, write $`M=E(K)\otimes\mathbb Q_p`$ and $`X=\ker(\log_w:M\to\mathbb Q_p)`$. Then
```math
H^1(C_w(0))_{\mathbb Q_p}=X,\quad
 H^2(C_w(0))_{\mathbb Q_p}\simeq X^*,\quad \dim X=n-1.
```
Indeed the all-Kummer spaces are $`M,M^*`$ by finite Sha and conjugate duality. The two localization triangles of §3, lines 437–445, first take the kernel of the surjection to the local line, then quotient $`M^*`$ by the adjoint line. Localization is nonzero because a nontorsion point has nonzero local logarithm. The non-$`p`$ places are rationally acyclic, including the moving places by the invertible limiting Frobenius-minus-one condition.

This repairs the particular use of central rank one in §4, lines 243–306. At $`t=0`$, over $`\mathbb Z_p[[\mathbf u]]`$, localize first at $`(\mathbf u)`$. The fiber is the characteristic-zero origin. The non-$`p`$ complexes are contractible here by perfectness and the preceding acyclicity. The conjugate cup argument of §4 now gives an alternating minimal two-term differential. Its nullity over the fraction field has the same parity as $`n-1`$, hence is even. Next localize the original model at $`(p)`$. The residual non-$`p`$ acyclicity is §4, lines 206–213. Apply the same alternating argument over this DVR, whose fraction field is the very same field. The residual nullity is even. This is what is needed to choose nonsingular alternating obstruction matrices at lines 501–518. The companion retains its simple zero. The argument for the absolutely simple residual plane requires no generic acyclicity as input. The character constituents use the separate square test in §4.

The rank-one assertion in §6, lines 820–843, is made **at high characters with the artificial variables retained**. Its proof uses residual concentration and primitivity there, and does not require rank one at the origin. In what follows take as a separate hypothesis the extension of the integral comparison and interpolation identities of §§6–9 to the tuples above,
```math
B_w=U_w L_w=V_w(b_w^0)^2D_{\rm loc},\qquad U_w,V_w\text{ integral units}.
```
Here $`L_w`$ is the differential determinant, $`b_w^0`$ the undepleted CM series of §6, and $`D_{\rm loc}(0)=\prod_{q\in S^\circ} P_q(1)^2`$, with $`P_q(1)=L_q(E,1)^{-1}`$. The parity repair addresses a specific rank dependence, not a complete re-verification of the theta and switching constructions.

## 3. Exact determinant calculation with a nonzero kernel

Assume also the residual concentration conclusion §4 (1b). Choose a line through zero in the true and artificial variables on which $`L_w`$ is nonzero as a power series. Such integral directions exist by avoiding the zero locus of the first nonzero homogeneous polynomial. Write $`z`$ for the line parameter. Keep all moving factors, including those from variables identically zero on the line. Put $`F=\prod_j(\operatorname{tr}\gamma_j-2)`$ for the product of the limiting trace factors in §6 (13). None is zero.

Choose a basis $`Q_1,\ldots,Q_n`$ of the free point lattice tensored with $`\mathbb Z_p`$ adapted to the logarithm, with $`Q_2,\ldots,Q_n`$ a basis of its kernel. Set $`h=v_p(\log_w Q_1)`$. In the specialized complex over $`\mathbb Q_p[[z]]`$, cancel the blocks invertible at zero. Use $`Q_2,\ldots,Q_n`$ and their conjugate-dual basis on the residual terms in degrees one and two. The resulting $`(n-1)\times(n-1)`$ differential $`H(z)`$ has zero constant term. Let $`\Delta`$ denote the first nonzero coefficient of $`\det H(z)`$, and $`b`$ the first nonzero coefficient of $`b_w^0(z)`$. Then
```math
\operatorname{ord}_z b_w^0=\tfrac12\operatorname{ord}_z\det H\ \ge (n-1)/2,
 \qquad
 v_p(T_K)=2v_p\!\left(\frac{c_E b}{F P_p(1)\log_w Q_1}\right)-v_p(\Delta). \tag{*}
```
This includes singular first-order pairings. No assertion of nondegeneracy along the genuine anticyclotomic line is needed.

To check the formula, denote by $`d_0`$ the valuation of the inverse determinant tensor at zero in the specified cohomology bases. Write $`\tau_g=v_p(t_K)`$, $`s_K=v_p|\mathrm{Ш}(E/K)|`$, $`\tau_q=v_p|E(\mathbb Q_q)[p^\infty]|`$, and $`\log E(\mathbb Q_p)=p^l\mathbb Z_p`$. The all-Kummer tensor has valuation $`2\tau_g-s_K`$ by §3, lines 522–534, applied to the full exterior basis. The two triangles remove $`Q_1`$ and its dual coordinate. Each subtracts $`h-l+\tau_p`$, leaving the kernel and its dual untouched. The full non-$`p`$ conditions subtract $`2\sum_{q\in S^\circ}\tau_q`$. The moving singular triangles subtract $`2v_p(F)`$ by §6 (13), using their determinant lines even when the central global determinant vanishes. Thus
```math
d_0=2\tau_g-s_K-2(h-l+\tau_p)-2\sum_{q\in S^\circ}\tau_q-2v_p(F).
```
By Schur elimination, the first nonzero coefficient of $`L_w`$ has valuation $`v_p(\Delta)-d_0`$. Indeed, the canceled blocks contribute the determinant of the acyclic part at zero, with the change to the indicated cohomology bases included. This is the reciprocal coordinate of that tensor by §3's inverse-determinant convention. Further changes of lifts equal the identity at zero and do not change the leading coefficient. Equating to $`2v_p(b)+2\sum_{q\in S^\circ}v_p(P_q(1))`$ and using §3's Haar identities proves (*). At $`n=1`$, $`\Delta=1`$ and (12)–(13) recover §10 (23).

## 4. Rank two gives a first-order test

Here $`n=3`$ and $`M=M^+\oplus M^-`$ under conjugation $`c`$, of dimensions 2 and 1. Then $`X\cap M^+`$ is a line and $`X\cap M^-=0`$. I claim the §4 tame direction method, with its marked first-order test, gives a line with $`\det H'(0)\ne0`$ in this case.

Take the old field test at the characteristic-zero origin and require each new tame logarithm to be zero at the old finite support. The radical prescription of §4, lines 81–151, permits zero entries there, keeping other tuple columns for the necessary independent exponents. Work directly with the central Kummer classes. An opposite class for $`y\in X`$ is $`cy`$. For $`x,y\in X`$, the scalar cup of $`x,cy`$ is locally zero since one factor is strict at each $`p`$-place and the non-$`p`$ rational local spaces vanish. It has a global primitive by the Brauer local-global injection on the fixed support. The first-order test of §4, lines 336–417, applies with these fixed classes, by clearing fixed denominators. A class lifting to order two must annihilate its test matrix on the left.

Let $`J=\ker(G_L\to\operatorname{GL}(V_p E))`$, where $`L`$ is the auxiliary biquadratic field. Evaluations of a basis of $`M`$ on $`J`$ span $`(V_p E)^3`$. Indeed restriction to $`G_L`$ is injective over $`\mathbb Q_p`$ by corestriction. The Tate image contains a nonidentity scalar homothety by the open image theorem or the CM open image in the Cartan over the CM field. Thus its first cohomology on $`V_p E`$ vanishes by the central scalar argument. Restriction to $`J`$ stays injective. The representation over $`G_L`$ is absolutely simple (§6, lines 42–49), so a proper submodule of this direct sum would impose a scalar linear relation among the three evaluations.

As in §4, lines 465–498, change an admissible Frobenius $`\gamma`$ to $`\gamma[v,w]`$ with $`v,w\in J`$. This preserves the Tate, abelian character and radical conditions, since the radical translations commute over the cyclotomic tower. Additive class evaluations on the commutator vanish. The primitive change at the first place is
```math
S(x,d)=-e(x(v),d(w))+e(x(w),d(v)),
```
up to the common sign, where $`e`$ is the Weil form in a root basis. These are symmetric forms in $`x,d`$. Their linear span is all symmetric forms on $`M`$ by the preceding evaluation span and bilinearity, using one pair of slots at a time. The conjugate place uses the transported root basis and opposite logarithm. Thus the changes on $`X`$ span the restrictions of
```math
(x,y)\longmapsto S(x,cy)-S(cx,y).
```
This point matters because the two scalar twists coincide at the origin. The full independence argument for opposite twists at the noncentral tests cannot simply be repeated.

Choose nonzero $`x\in X\cap M^+`$, and $`y\in X`$ with $`y^-\ne0`$. The displayed value is $`-2S(x,y^-)`$, which can be made nonzero. An alternating form on a plane with this entry is nonsingular. Finitely many Frobenius tests suffice for the span and Chebotarev realizes them to increasing precision as in §4. Take an integral linear combination of the directions with nonsingular test, clearing a common scalar denominator. Mixed new-prime terms vanish at first order by unramifiedness there. No nonzero class lifts, hence $`H'(0)`$ is injective and therefore invertible. This gives $`\Delta=\det H'(0)`$ and $`b=(b_w^0)'(0)`$ under the comparison hypothesis.

This argument does not produce a full-rank matrix in larger ranks with the same twist choice. The displayed commutator forms then have rank at most two, and are zero if $`M^-=0`$.

## 5. Missing equality

Formula (*) computes the arithmetic valuation. To conclude, one would still need a comparison **independent of Sha** that proves $`Y_K`$ is positive rational and that $`v_p(Y_K)`$ equals the derivative expression on the right of (*) for every odd prime. One also needs the two-primary comparison. The fields can vary with the prime because $`Y_K/T_K=\delta(E)`$ is independent of them. Even a proof of the unit hypothesis alone cannot supply this archimedean input. An arbitrary identification of coefficient fields would not establish rationality or the required height normalization.

## 6. An arbitrary-rank dyadic comparison for the non-CM case

**Duality convention.** For ordinary classes over $`\mathbb Q`$ use the Poitou–Tate pairing normalized by the local invariant maps. If one restricts both rational classes to $`\mathbb Q(i)`$ after inverting 2, their total trace pairing there must be divided by 2 to recover this normalization, by corestriction after restriction. This adjustment applies to simultaneous restriction of both classes. For induced coefficients the Shapiro pairing already uses corestriction-compatible trace. At 2 the singular coordinate dual to a Kummer point $`P`$ therefore pairs as $`\pm\alpha\log_{\omega_E}(P)`$ for dual exponential $`\alpha\omega_E`$. These are the conventions of the October 6 paper, §3, lines 111–113 and 336.

This separate calculation uses OpenAI, *The two-primary Birch–Swinnerton-Dyer formula in Selmer corank at most one*, October 6, 2026, at the same commit. Local source directory

[The / build/sections](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-two-primary-Birch-Swinnerton-Dyer-formula-in-Selmer-corank-at-most-one-October-6-2026/build/sections)

Unlike the odd-prime calculation, this one can use a unit statement whose stated hypotheses already permit arbitrary rank. Accept that paper's integral and finite-model lemmas and the same rank, finiteness and density inputs as above. Let $`E`$ now denote the non-CM quotient $`E'`$ chosen in its §4, line 20, of positive rank $`r`$. Replacing the original curve by this isogenous quotient preserves the BSD discrepancy. Pick a positive fundamental twist prime to $`2N`$ of rank zero or one by density. Its discrepancy is one. By §7, lines 87–105, the positive determinant $`U`$ of (L1) is an integral unit on the original branch for every permitted completion with one prescribed admissible sequence. No corank assumption is used for that transfer.

**Claim.** There is a single prescribed sequence of good primes $`r_i`$, with even residue characters $`\lambda_i`$ of unbounded dyadic order trivial on the fixed support, for which the ordinary Selmer Bockstein $`B_1`$ is invertible over $`\mathbb Q_2`$. Use a full free point basis in degree one and the dual basis in degree two. Let $`Z(v)`$ be the limit of the dual exponential coordinate of the smoothed class for just that sequence, in the minimal differential, retaining the fixed omissions and with generator $`1+v`$. The orientation may be inverted consistently. Write $`g`$ for the limiting Tate Frobenius, $`e=2-\operatorname{tr}(g)`$, $`P_q=L_q(E,1)^{-1}`$, $`c_\infty=\#\pi_0 E(\mathbb R)`$, and $`\Delta_0`$ for the smoothing at the trivial character in (K4). Then
```math
\operatorname{ord}_v Z=r,\qquad
 v_2\!\left(\frac{[v^r] Z}{\Delta_0 e\,c_\infty
            (\prod_{q\in S_f} P_q)\det B_1}\right)
 = v_2\!\left(\frac{|\mathrm{Ш}(E/\mathbb Q)|\prod_q c_q(E)}
                        {|E(\mathbb Q)_{\rm tors}|^2}\right). \tag{**}
```
Here $`S_f`$ is the fixed finite support of §5. Neither the existence nor the interpretation of $`Z`$ requires a nonvanishing companion of opposite sign. Its finite-character period law is (K4), not a formula for the complex $`r`$th derivative.

**One prime suffices.** Let $`x_1,\ldots,x_r`$ be Kummer classes of a full free point basis and $`\beta_i`$ their polarizations. Take rational cochains $`k_{ij}`$ with $`dk_{ij}=-\beta_i\cup x_j`$. The proof in §7, lines 124–152, applies pairwise by local Kummer orthogonality. Choose the finite normal field and radical extension as in §6, lines 165–172, including the fixed twist, residual splitting field and the radicals needed to kill every fixed place and smoothing prime. At the joint kernel of this extension and the Tate representation, evaluations of all $`x_i`$ span the direct sum of $`r`$ Tate planes. Indeed §6, lines 188–208, detects every nonzero linear combination, and simplicity with scalar endomorphisms gives the assertion by projection to a simple quotient.

Choose a determinant-one Frobenius candidate over this extension with trace different from $`\pm2`$ as in §6. For a lift of $`\sum_i a_i\beta_i`$ to the Selmer deformation modulo $`v^2`$, the argument of §7, lines 243–345, cupped separately against each $`x_j`$, requires $`a^t M(g)=0`$, where
```math
M_{ij}(g)=k_{ij}(g)-\beta_i(g)g_T(g_T-1)^{-1}x_j(g).
```
Here $`g_T`$ denotes the Tate action. The same fixed denominator clearing works on the finite list of basis cochains. Supplementary moving primes have unramified logarithm and give zero as in §7, lines 310–326. At 2 the lifted derivative is locally finite and hence orthogonal to every $`x_j`$. This argument only needs the implication from lifting to these equations.

Multiplication by commutators in the joint kernel changes this matrix by the symmetric forms of §4 above, now with no conjugate subtraction. They span all symmetric matrices by the same two-slot argument. Diagonal entries include the factor 2, which is nonzero over $`\mathbb Q_2`$. For a finite spanning list of changes $`S_j`$, the polynomial $`\det(M(g)+\sum_j m_j S_j)`$ is nonzero, since its top homogeneous part is nonzero. Choose nonnegative integers $`m_j`$ avoiding its zero set. Products of the corresponding commutator powers realize this sum at **one** Frobenius candidate, because their degree-one evaluations vanish and their primitive evaluations add. They preserve all the splitting and radical conditions. Chebotarev at increasing precision gives a prescribed sequence as in §6, lines 225–238, satisfying §5, lines 34–39. Complete the tuple using §5. The only class that can lift is zero. The minimal Selmer differential $`B(v)`$ over $`\mathbb Q_2[[v]]`$ is square of size $`r`$, by finite Sha and rational duality. Thus $`B_1=B'(0)`$ is invertible. In particular $`\det B(v)`$ starts with $`v^r\det B_1`$. This determinant is that of the actual Bockstein. No identification with the test matrix up to dyadic units was made.

**Integral normalization.** Write $`Z_{\rm all}`$ for the series before removing supplementary primes. The generic local triangle of §7, lines 350–374, now gives $`0=-r+\operatorname{ord}_v Z_{\rm all}`$, since the Selmer differential has order $`r`$. To compute the unit factor at the center put $`s=v_2|\mathrm{Ш}|`$, $`\tau_g=v_2|E(\mathbb Q)_{\rm tors}|`$, $`\tau_q=v_2|E(\mathbb Q_q)[2^\infty]|`$, $`\log E(\mathbb Q_2)=2^b\mathbb Z_2`$, and $`\rho_i=\operatorname{length}H^i(\mathbb R,T)`$ for $`i=1,2`$. Adapt a free dyadic basis $`Q_1,\ldots,Q_r`$ to the localization map, with $`h=v_2(\log Q_1)`$ finite and the rest in its kernel. These basis changes affect determinant valuations by zero.

At each central stage the singular lattice $`J_2`$ injects into the dual of the divisible-coefficient Selmer group with projection onto the first free coordinate of valuation $`h-b`$. Thus ordinary global degree one is compact Mordell–Weil, with torsion length $`\tau_g`$. The degree-two free rational basis comes from the last $`r-1`$ dual coordinates. In this basis the degree-two lattice, counting both torsion and the index of this specified free sublattice, has length contribution
```math
s+h-b+\rho_2+\sum_{q\in S'_f}\tau_q-\tau_g ,
```
where $`S'_f`$ includes all moving primes. This follows by quotienting the exact Poitou–Tate sequence of §5, lines 514–525, by lifts of those $`r-1`$ basis vectors before taking lengths. The dual Selmer contribution is $`s+h-b`$, and the local degree-two kernel contributes the remaining sum. In the positive complex add the real invariant basis and the correction $`-\rho_1+\rho_2`$ as in §5, lines 529–541. The central tensor consequently has valuation
```math
2\tau_g-s-(h-b)-\sum_{q\in S'_f}\tau_q-\rho_1.
```
In the rational Selmer triangle, the singular vector with dual-exponential coordinate one maps to $`(\log Q_1) Q_1^*`$. Hence the tensor of the full Selmer basis and its dual, this singular vector and the real basis has valuation higher by $`h`$. All these lengths and indices stay bounded at the stages by the trace constraints. The free bases can be tracked by inflated point cocycles and the duality pairing. Equivalently the finite-index embeddings from the fixed-support problem have bounded cokernel by the moving localization triangles. Thus fixed nonzero minors survive the marked limit, as in §5, lines 549–551.

Cancel the pivot blocks at zero. The leading coordinate of the raw determinant now has valuation
```math
v_2\left(\frac{[v^r]Z_{\rm all}}{\det B_1}\right)
        +2\tau_g-s+b-\sum_{q\in S'_f}\tau_q-\rho_1.
```
The reciprocal determinant occurs because the acyclic generic Selmer element $`1`$ is the inverse of the differential determinant times the central basis tensor. By (L1) and the unit transfer this equals $`v_2\Delta_0`$, since the fixed $`D_q/P_q`$ equal one at zero. Use §3, lines 350–358, to evaluate the Haar and real factors. Each supplementary prime contributes its central Euler factor to the leading coefficient by §7, lines 378–388, and the same valuation to its local length. Cancel those factors, retaining the distinguished prime's $`e`$. This proves (**).

For this non-CM quotient the missing dyadic step can therefore be isolated as a comparison between $`L^{(r)}(E,1)/(r!\Omega_E\operatorname{Reg}_E)`$ and the left-hand quotient of (**). The first expression must first be shown rational. Formula (**) is an equality about the arithmetic side, not that comparison.
