# Check of the arithmetic of the two pencils

**PROVED** means re-derived here using the named classical tools. **CONDITIONAL** records additional hypotheses, **UNVERIFIED** a check not made, **WRONG** a false interpretation, and **OPEN** a missing comparison. The source key uses SHA-256 prefixes.

* AT = [`adelic-translations.md`](adelic-translations.md) (c4138285)
* IB = [`incidence-braid.md`](incidence-braid.md) (8a298e39)
* RB = [`reflection-boundary.md`](reflection-boundary.md) (ea6011b7)
* Context from [`PROGRESS.md`](PROGRESS.md) and [`LEDGER.md`](LEDGER.md), R2.1.

**Verdict. PROVED** for the finite pairing and the phase, including the even-level obstruction, and for the arithmetic Gaussian. Section 4 gives an explicit theta quaternion on a quartic of 571a1 and a second quartic producing a shift of invariant $`1/2`$ supported at 5. **CONDITIONAL (b)** for the scalar amplitude equality with the full Sha correction under the hypotheses below. **OPEN** for an analytic operator implementing the transform. An operator identity on all test vectors is stronger than the one scalar comparison. The finite normalization comes from the chosen Hilbert space and Fourier rule.

## 1. AT (1), (2) and the theta group

**PROVED.** Write $`A=\mathrm{Ш}(E/\mathbb Q)`$, $`S_n=\operatorname{Sel}_n(E)`$, $`L_{n,v}=\delta_n E(\mathbb Q_v)`$. In the Kummer rows
```math
0\longrightarrow E(\mathbb Q)/nE(\mathbb Q)\longrightarrow S_n
          \longrightarrow A[n]\longrightarrow0
```
the vertical maps from $`m^2`$ to $`m`$ are the natural quotient, multiplication by $`m`$ on the coefficient module, and multiplication by $`m`$ on $`A`$, respectively. The first is onto, so taking cokernels proves
```math
Q_m=S_m/[m]S_{m^2}=A[m]/mA[m^2]=A[m]/(A[m]\cap mA).
```
The last equality holds since $`ma\in A[m]`$ implies $`m^2a=0`$. Finiteness of the Selmer groups suffices. The divisible part drops out. More precisely the primary component of $`A`$ at $`\ell`$ is a sum of finitely many Prüfer groups and a finite group, by dualizing a discrete primary torsion group with finite subgroup killed by $`\ell`$ and using compact Nakayama over $`\mathbb Z_\ell`$. For $`\ell^k\parallel m`$, a finite cyclic summand of order $`\ell^s`$ contributes a cyclic group of order
```math
\ell^{\min(k,s)-\max(0,\min(2k,s)-k)}
 =\ell^{\max(0,\min(s,2k-s))}.
```
In particular even a reduced summand with $`s\ge2k`$ is invisible at this level. If $`mA=0`$, $`Q_m=A`$. These assertions require no December input.

**PROVED. AT (4)–(5).** Use the class of $`\sigma o-o`$ for an origin and $`\delta_n R=\sigma W-W`$ for $`nW=R`$. With maps on total spaces over translation and the right map acting first, a theta lift over $`(a+b\tau)/n`$ has multiplier $`\exp(-2\pi i b z)`$ for the odd theta bundle to power $`n`$. Indeed its ratios at shifts $`1,\tau`$ are $`1,\exp(-2\pi i b\tau)`$, precisely the translated automorphy ratios. Composing both ways with a lift over $`(c+d\tau)/n`$ gives commutator $`\exp(2\pi i(ad-bc)/n)`$. This is perfect alternating and proves $`e_{m^2}(iU,V)=e_m(U,mV)`$, $`i`$ the inclusion. Tensor powers and comparison over $`\mathbb C`$ verify the algebraic identity in characteristic zero.

The central boundary $`q_n(c)`$ is the obstruction to coherent descent of $`\mathcal O(n[0])`$ under the twisted action. The contact points $`o`$ with $`n[o]\sim D`$ form the torsor of class $`c`$. If the underlying curve is split, a rational point rigidifies invariant line bundles, killing the obstruction. Thus $`q_n=0`$ on Kummer classes and globally on Selmer classes by Brauer–Hasse–Noether. Multiplying cochain lifts in the theta extension adds one commutator to the sum of their boundaries. Its class is $`d\cup_n c=c\cup_n d`$ by graded commutativity and the alternating coefficient pairing. This proves the quadratic identity (5). The identity does not justify division by 2.

The sum of all points of $`E[m]`$ is zero even when $`m`$ is even, since the four 2-torsion points sum to zero. Hence $`[m]^*\mathcal O([0])\simeq \mathcal O(m^2[0])`$ over the ground field by degree and Abel sum. Deck translations act identically on the pulled-back fibers downstairs, giving a Galois-equivariant splitting $`s:E[m]\to\mathcal G_{m^2}`$ over $`i`$. Thus $`q_{m^2}(i\rho)=0`$ even for a non-Kummer $`\rho`$.

## 2. AT (6)–(8), sign and the homogeneous-space definition

**PROVED.** I use local Tate duality for the Kummer images, finite Poitou–Tate with the self-dual Kummer conditions (Tate modification at the real place), the perfect pairing of $`\mathrm{Ш}^1(E[m])`$ with $`\mathrm{Ш}^2(E[m])`$ via $`e_m`$, and $`H^3(\mathbb Q,\overline{\mathbb Q}^{\,*})=0`$. Here $`\mathrm{Ш}^j`$ for a finite module is the localization kernel. In particular
```math
H^1(\mathbb Q,E[n])\longrightarrow\bigoplus_v H^1(\mathbb Q_v,E[n])/L_{n,v}
 \longrightarrow S_n^\vee
```
is exact in the middle. Almost everywhere the Kummer condition is unramified.

For $`\alpha,\eta\in S_m`$ choose cocycles. Lift $`\alpha`$ to a continuous 1-cochain $`z`$ in $`E[m^2]`$, $`dz=iD_2`$. Lift locally to Kummer cocycles $`z_v^0`$ by lifting the same local point and correcting a coboundary. Define $`i\rho_v=z_v-z_v^0`$, so $`d\rho_v=D_{2,v}`$. Choose $`d\epsilon=-\eta\cup_m D_2`$. The cochain
```math
\eta_v\cup_m\rho_v-\epsilon_v
```
is closed by the degree-one product rule. Its sum of local invariants is AT (7). Only finitely many terms contribute, by unramified choices with unit values. A different $`\epsilon`$ adds a global Brauer class. A different $`z_v^0`$ changes $`\rho_v`$ by a Kummer class by its zero Weil–Châtelet image. Replacing $`z`$ by $`z+it`$ adds $`\eta\cup_m t`$ to $`\epsilon`$ and $`t_v`$ to $`\rho_v`$. Adding a lifted coboundary or a level-$`m^2`$ Selmer cocycle to both lifts changes nothing. For $`\eta\mapsto\eta+dw`$ use $`\epsilon-w\cup_m D_2`$, changing the local expression by $`d(w\cup_m\rho_v)`$. Thus the pairing is well defined, bilinear by adding choices and zero on $`[m]S_{m^2}`$ in the first argument.

**PROVED, including even $`m`$.** Lift $`z_\sigma`$ to theta elements $`h_\sigma`$ and set
```math
h_\sigma\,{}^\sigma h_\tau=\Delta_{\sigma,\tau}s(D_{2,\sigma,\tau})h_{\sigma\tau}.
```
In the right-associated triple product moving $`h_\sigma`$ past the translated splitting contributes $`e_m(\alpha_\sigma,{}^\sigma D_{2,\tau,\upsilon})`$. Comparing the two associations gives $`d\Delta=-\alpha\cup_m D_2`$ in additive scalar notation. Locally $`q_{m^2}(z_v^0)=0`$, so lift $`z_v^0`$ to a genuine theta cocycle $`h_v^0`$. Substitute $`s(\rho_{v,\sigma})h^0_{v,\sigma}`$ for $`h_\sigma`$ up to scalars. The splitting contributes $`s(d\rho_v)`$, and the commutator gives $`\Delta_v=\alpha_v\cup_m\rho_v`$ modulo coboundaries. Thus $`\epsilon=\Delta`$ proves zero on the diagonal. Bilinearity now gives skew symmetry and descent in the second argument too. This is an elliptic-curve proof of alternation. It does not use an assertion for arbitrary principally polarized abelian varieties.

**PROVED, including nonliftable inputs.** If the row annihilates $`S_m`$, first take $`\eta\in\mathrm{Ш}^1(E[m])`$, $`\eta_v=dw_v`$. The sum becomes $`-\sum\operatorname{inv}_v(\epsilon_v+w_v\cup_m D_{2,v})`$. This is up to overall sign the Poitou–Tate trace against $`[D_2]`$. In the compact-support cone $`d(a,b)=(da,\operatorname{loc}a-db)`$, cup $`(\eta,w_v)`$ with $`D_2`$ and add $`d(\epsilon,0)`$ to see the local representatives. Perfection forces $`[D_2]=0`$, precisely the obstruction to a global cocycle lift. Conversely such a lift makes this test zero. Once $`z`$ is closed take $`\epsilon=0`$. Then the classes $`\rho_v\bmod L_{m,v}`$ annihilate $`S_m`$ if the whole row vanishes. By (6) they come from a global $`\gamma\in H^1(\mathbb Q,E[m])`$. Subtracting $`i\gamma`$ puts $`z`$ in $`S_{m^2}`$, proving perfection on the finite quotient. In the liftable case the answer is exactly
```math
P_m(\alpha,\eta)=\sum_v\operatorname{inv}_v(\eta_v\cup_m\rho_v).
```
**WRONG** to assume (8) for an arbitrary $`\alpha`$ without checking the obstruction. A cochain lift is always available, a cocycle lift requires the preceding test.

**PROVED. Explicit sign dictionary.** Define the homogeneous-space pairing by summing evaluations on the torsor $`X_\alpha`$ of a Brauer class with prescribed Hochschild–Serre edge in $`H^1(\mathbb Q,\operatorname{Pic}\bar X_\alpha)`$, using the positive sum and the base-first cup convention. Write $`j(R)=\mathcal O([R]-[0])`$ on the Jacobian. Then AT (7) takes the second argument via
```math
\phi_{\mathcal O([0])}(R)=t_R^*\mathcal O([0])\otimes\mathcal O([0])^{-1}=j(-R).
```
It is the restriction of this Cassels–Tate pairing to $`A[m]`$, factored by its radical. With a positive sum and second argument via $`j(R)`$ instead its sign is reversed. This specifies the convention independently of names used for the Albanese–Picard or Weil-pairing presentations.

Here is the edge check. Over the generic point $`P`$ of $`X_\alpha`$ choose $`o`$ with cocycle $`\alpha`$ and $`W`$ with $`mW=P-o`$. On the étale fundamental group use
```math
\Lambda_\sigma=\sigma W-W+z_\sigma\in E[m],\qquad
 d\Lambda=D_2,\qquad \mathscr H=\eta\cup_m\Lambda-\epsilon.
```
Indeed $`m(\sigma W-W)=-\alpha_\sigma`$. These cochains can be computed in finite étale covers after a finite constant extension defining the origins, coefficients and torsion, since the division map is étale. Thus the closed scalar cochain gives a class on $`X_\alpha`$ by étale descent. At a local point take $`W`$ over that point. Then $`-(\sigma W-W)`$ is a level-$`m^2`$ Kummer cocycle lifting $`\alpha_v`$ since $`m^2W=m(P-o)`$ is rational locally. This computes (7) directly by the homogeneous-space evaluation. On the geometric group $`\Lambda`$ is the division torsor. Pushing it out by $`U\mapsto e_m(U,R)`$ gives $`j(R)`$. For example on the complex torus, $`R=(a+b\tau)/m`$, the associated line has automorphy factors $`\zeta_m^{-b},\zeta_m^a`$ at $`1,\tau`$ by changing the local division point in the associated bundle. Changing trivialization by $`\exp(2\pi i b z/m)`$ makes these $`1,\exp(2\pi i R)`$, those of the theta quotient with divisor $`[R]-[0]`$. In $`\eta\cup_m\Lambda`$ the character is $`U\mapsto e_m(\eta_\sigma,U)`$, its inverse. The edge is therefore $`-j(\eta)`$. Equivalently in the base-first filtration the mixed cochain is the character of the geometric division cocycle in that order, with $`\epsilon`$ purely on the base. The ambiguity from constant Brauer classes has zero sum. This calculation also explains why the useful homogeneous-space representative is the **difference** of evaluations in (3).

## 3. RB §10, AT (9)–(17) and concentration

**PROVED. RB image bound.** Write $`\mathcal H`$ for the adelic Galois image. In the non-CM case use Serre's adelic open image theorem. In the CM case use the main theorem of complex multiplication giving openness over the endomorphism field in the product of the unit groups of the CM order. At each $`\ell`$ these give a central scalar $`s_\ell I\ne I`$ with identity in the other coordinates, with $`s_\ell=-1`$ possible for all large primes. Put $`e_\ell=v_\ell(s_\ell-1)`$. The closed $`\mathbb Z_\ell`$-span of the image contains $`\ell^{c_\ell}M_2(\mathbb Z_\ell)`$ for some $`c_\ell`$, zero for all large $`\ell`$. Indeed it is an algebra, and in the non-CM case subtract the identity in a principal congruence subgroup. For CM the torus separates two eigenlines after scalar extension and conjugation over $`\mathbb Q`$ interchanges them. The idempotents and off-diagonal units span all matrices. This proves full dimension over $`\mathbb Q_\ell`$, and the identical argument modulo large $`\ell`$ with the full Cartan gives the integral assertion by Nakayama. Thus $`B_E=\prod_\ell\ell^{e_\ell+c_\ell}`$ exists. It need not be minimal. In particular this product is even, since a 2-adic unit is odd. The sharper $`B=1`$ at level two below is a separate level-specific choice.

For $`T\subset S_m`$, $`V=E[m]`$, $`J=\ker(G_{\mathbb Q}\to\operatorname{Aut}V)`$, evaluation is a homomorphism from $`J`$ into $`W=\operatorname{Hom}(T,V)`$ since $`J`$ acts trivially. Its image $`Y`$ is stable under the elliptic action by conjugation. Its common kernel $`N`$ in $`T`$ consists of classes inflated from the finite image. For these the identity
```math
(s_\ell-1)c(g)=(g-1)c(s_\ell)
```
kills their primary parts by $`\ell^{e_\ell}`$. For $`\ell^k\parallel m`$, the two coordinate projections of $`Y_\ell`$ generate $`N_\ell^\perp`$ by finite duality, containing $`\ell^{e_\ell}T_\ell^\vee`$. Apply the four scaled matrix units to place either projection in either component. This gives $`B_E W\subset Y`$, proving AT (9), including composite levels. At $`m=2`$ with image $`S_3`$, the normal order-three subgroup acts without invariants and has zero positive cohomology by averaging. Thus $`H^1(S_3,V)=0`$. The transvections and their products span the full matrix algebra in characteristic two, proving (9) with $`B=1`$ at this level.

**PROVED. RB (24)–(25).** Put $`d=(m,B_E)`$. On each cyclic summand of $`T`$, restriction to $`T[d]`$ is onto in the Hom groups and has kernel $`B_E W`$. Restriction therefore reduces $`|Y|`$ by $`(|T|/|T[d]|)^2`$. Chebotarev conditional on splitting in the division field gives uniform image for the identity-event count, since contact at all labels means zero evaluation. This gives $`\delta_m(T)=\delta_m(T[d])(|T[d]|/|T|)^2`$. Divide the formulas for $`A_m=E(\mathbb Q)/m`$ and $`S_m`$, using $`S_m[d]/A_m[d]=A[d]`$ by inclusion of degree-$`d`$ Kummer lifts. This gives exactly the positive square root in (24).

For $`\ell\nmid B_E`$ all Hom coordinates occur. The indicator for a cyclic subgroup $`C`$ is the indicator of the annihilator in both coordinates. Its finite Fourier support is $`C\times C`$, nonzero there. Testing a putative relation at a generator of a maximal contributing subgroup paired with zero isolates its coefficient. The functions are thus independent, one for each cyclic subgroup. The full residual matrix algebra excludes rational $`\ell`$-torsion. The cohomology exact sequence for inclusion of $`E[\ell^{k-1}]`$ gives injection and image the kernel of multiplication by $`\ell^{k-1}`$ at level $`\ell^k`$, using also injectivity from $`E[\ell]`$. Local Selmer conditions agree by testing the unchanged Weil–Châtelet class. Each new cyclic subgroup thus contributes $`\varphi(\ell^k)`$ new generators. This proves (25), including the level-two special case with the separate image argument.

**PROVED. AT (2), (10)–(14).** For any admissible $`B`$, the radical of $`P_m(Bx,y)`$ on either side is $`Q_m[B]`$ by perfection. Hence $`G=Q_m/Q_m[B]`$ has a perfect alternating form $`b`$. Split off a maximal-order element of order $`a`$ and a partner pairing to $`1/a`$, project orthogonally off their span and repeat. This gives the isometry (10) with $`\prod E[a_j]`$ and compatible Weil orientations. Each coordinate $`v_j:S_m\to E[a_j]`$ kills $`S_m[B]`$, hence factors initially as a map on $`B S_m`$ by $`B\xi\mapsto v_j(\xi)`$. Extend to $`S_m`$ by character extension in each coordinate of $`E[m]`$, possible since the exponent divides $`m`$. Thus $`v_j\in B\operatorname{Hom}(S_m,E[m])`$. Chebotarev in the finite joint cocycle image realizes the coordinates at distinct split good primes away from $`m`$ and any fixed exceptional set. A choice of place fixes the representative of arithmetic Frobenius. This proves (11).

Use the uniformizer character $`\chi_p`$ on the $`m`$-th root of $`p`$, with values in $`\mathbb Z/m`$ using the fixed $`\zeta_m`$. For unramified $`u`$ at a split prime the cup against $`\chi_p R`$ is the unramified cyclic character first and uniformizer second, with invariant $`\lambda_m e_m(u(\mathrm{Fr}_p),R)`$ in the arithmetic-Frobenius convention. Choosing $`[m/a_j]R_j=-v_j(x)`$ gives
```math
\lambda_m e_m(v_j(\eta),R_j)
 =\lambda_{a_j}e_{a_j}(v_j(\eta),-v_j(x))
 =\lambda_{a_j}e_{a_j}(v_j(x),v_j(\eta)).
```
This is (12)–(13), independent of the chosen preimage. In particular the sign matters for odd order. The local tuple $`\rho_{p_j}=\chi_{p_j}R_j`$, zero elsewhere, defines exactly $`b(x,\cdot)`$, which vanishes on $`[m]S_{m^2}`$. Thus $`i\rho`$ annihilates $`S_{m^2}`$ by (4). Poitou–Tate at level $`m^2`$ supplies a global cocycle class $`z`$ congruent to $`i\rho_v`$ modulo local Kummer everywhere. Then $`[m]z\in S_m`$, and (8) and perfection identify its class with $`Bx`$ in $`Q_m`$. Adjust by $`S_{m^2}`$ for a prescribed representative. This supplies an actual lift for the needed rows without assuming all inputs lift.

Both individual obstructions of the local summands of $`z`$ vanish by the splitting and Kummer vanishing. Polarization gives $`q_{m^2}(z_v)=([m]z_v)\cup_m\rho_v`$. At $`p_j`$ its invariant pairs $`v_j(x)`$ with $`Bv_j(x)`$, hence is zero separately. This proves (14) and global descent of the auxiliary bundle. A nonzero row has at least one non-Kummer residue, since otherwise its entire character is trivial. The auxiliary curve need not be locally soluble. The degree-$`m`$ torsors in (3) are locally soluble.

**PROVED. AT (15)–(17) and (3).** Twist multiplication by $`m`$ by $`z`$ and $`\alpha=mz`$, obtaining $`\pi:Y\to X`$. The fiber class $`\lambda=[\pi]`$ has value $`\lambda(P)`$ with Weil–Châtelet image $`[Y]`$, since the fiber includes equivariantly into $`Y`$. Adding an $`m`$-division point of $`T`$ to a fiber gives $`\lambda(P+T)=\lambda(P)+\delta_m T`$. For $`\mathcal B=q_m(\lambda)`$ the central boundary on the étale site, polarization and Kummer isotropy give
```math
\operatorname{inv}_v(\mathcal B(P+T)-\mathcal B(P))
  =\operatorname{inv}_v(\delta_m T\cup_m\lambda(P))
  =\operatorname{inv}_v(\delta_m T\cup_m\rho_v).
```
Here $`\lambda(P)-\rho_v`$ is Kummer by equality of Weil–Châtelet images. For the second torsor $`Z`$ of class $`\eta`$ and its descended degree-$`m`$ bundle $`D`$, a contact point $`o`$ gives the division point $`o-Q`$ of $`t(Q)=D-m[Q]`$. This is an equality of torsors after pullback, not just of individual values. Thus for $`f(P,Q)=P+t(Q)`$,
```math
f^*\lambda=p_X^*\lambda+\eta,\qquad
 f^*\mathcal B-p_X^*\mathcal B=p_X^*(\lambda\cup_m\eta)
```
since $`q_m(\eta)=0`$. The polarization computation uses the same commutator on an étale trivializing cover. The class on $`X`$ here is precisely the homogeneous-space class of §2, because $`z`$ is closed, $`\epsilon=0`$, and the two degree-one factors commute in cohomology with the alternating coefficient pairing. Consequently the evaluation sum is $`P_m(\alpha,\eta)=b(x,y)`$ for **all** adelic points. The sign for inverse translation is reversed. A fixed rational $`T`$ instead gives zero sum since $`\delta_m T`$ maps to zero in (1). No assertion about analytic continuation enters this argument.

**PROVED. AT §5.** When $`2[X]=0`$, $`\operatorname{Pic}^2 X`$ is split and a rational class descends by local points and Brauer injectivity. Two pencils of degree two with classes $`D_1,D_1+t(Q)`$ compose their residual-point involutions to $`P+t(Q)`$. For $`t(Q)\ne0`$ they separate points and tangents since a common pair or common doubled point would give equal divisor classes. Properness gives a closed embedding. At $`t=0`$ the composition is still defined but the pencils coincide. For the relative bundle, the obstruction on $`E`$ to a universal degree-zero bundle on $`X\times E`$ is geometrically zero with edge $`\pm[X]`$ by changing the origin in the Poincaré bundle. Pullback by $`t`$ acts by $`[-m]`$ on $`\operatorname{Pic}^0`$, killing the edge. The resulting constant Brauer class vanishes locally because both torsors have points there, hence globally. This proves relative descent. For $`m>2`$ the analogous residual maps compose on divisor classes, with no uniqueness of effective residual divisors. An odd-period nontrivial torsor cannot carry a rational degree-two pencil.

## 4. Explicit instance of AT (3) on 571a1

**PROVED, with reproducible arithmetic checks.** This example uses the level-specific $`m=2,B=1`$. I used PARI 2.19.1 through Python for discovery and independent arithmetic. In particular ell2cover supplied the quartics and covering maps and ellrank returned $`[0,0,2,[]]`$. Neither program's Selmer conclusion is a premise of the verification below.

### 4.1 The covers

Use $`E:y^2+y=x^3-x^2-929x-10595`$, or $`Y^2=g(x)=x^3-x^2-929x-42379/4`$, $`Y=y+1/2`$. The minimal discriminant is $`-571`$, the sole bad fiber $`I_1`$. Take the smooth projective completions with the hyperelliptic degree-two bundles $`D_X,D_Z`$ of the following curves.
```math
\begin{array}{ll}
 X:w^2=f_X(u)=-4u^4+60u^3-232u^2+52u-3,\\
 Z:w^2=f_Z(u)=-11u^4+68u^3-52u^2-164u-64.
\end{array}
```
Both polynomial discriminants are $`-2^8\cdot571`$. Away from 2 and 571 smooth reduction, the Hasse bound and Hensel give local points. At 2 take $`u=1`$ on both (odd values $`-127,-223`$ congruent to 1 modulo 8). At 571 take $`u=0,2`$ respectively (values $`-3,-232`$, nonzero squares modulo 571). At infinity take $`2/17,37/10`$ respectively (values $`293/83521,1469/10000`$). Thus both are everywhere locally soluble.

For either curve the morphism to $`E`$ is $`(x,Y)=(n(u)/w^2,j(u)/w^3)`$ with
```math
\begin{aligned}
 n_X&=69u^4-1036u^3+4006u^2-898u+52,\\
 j_X&=-u^6+8u^5-5u^4+5u^3-15u^2+23u-5/2,\\
 n_Z&=190u^4-1174u^3+898u^2+2832u+1105,\\
 j_Z&=3u^6/2-u^5-10u^4-25u^3-5u^2-6u-7.
\end{aligned}
```
Direct polynomial multiplication gives $`j^2=n^3-n^2 f-929nf^2-42379 f^3/4`$ and both resultants $`\operatorname{Res}(f,n)=571^2`$. The four branch points are precisely the preimages of $`O`$, with double poles of $`x`$, so the maps have degree four. With any branch origin those four points are the full 2-torsion, because the hyperelliptic involution is negation. The morphisms factor through doubling and an isomorphism, giving the indicated Jacobian. Sign of the isomorphism does not affect the 2-classes.

Put
```math
K=\mathbb Q(a),\quad a^3-a^2+11a+9=0,\quad
 \theta=(15a^2-26a+115)/4,\quad \xi=69+4\theta,\quad \eta=190+11\theta .
```
The cubic is irreducible by the rational root test and has nonsquare discriminant $`-9136`$. Substitution gives $`g(\theta)=0`$. Thus the mod-2 image is $`S_3`$. In $`H^1(\mathbb Q,E[2])`$ use the kernel of the square-class norm from $`K`$. Indeed $`E[2]`$ is the product-one sign triples via the three Weil pairings, and the norm has a diagonal splitting. Standard 2-Kummer descent in these coordinates is $`P\mapsto x(P)-\theta`$. One can see this over each root by taking a square root of $`x(2W)-\theta`$ normalized at $`O`$, as in §5 below. The contact classes are $`\xi,\eta`$, respectively. Explicitly,
```math
\begin{aligned}
 n_X-\theta f_X &=\xi\left(u^2+\tfrac{-a^2+2a-13}{2}u+\tfrac{1-a}{2}\right)^2,\\
 n_Z-\theta f_Z &=\eta\left(u^2+\tfrac{-a^2+a-8}{3}u+\tfrac{-a^2+4a-11}{6}\right)^2 .
\end{aligned}
```
These identities calculate the classes over the generic point where the Kummer preimage differs by a contact point. Restriction of a constant class is injective there by geometric integrality. The norms are $`1,9/4`$. At 5 the three roots $`a=1,2,3\bmod5`$ give residues $`\xi=(3,2,1),\ \eta=(1,2,3)`$. Their nonsquare patterns are $`110,011`$, independent.

### 4.2 An explicit quaternion on $`X`$

**PROVED.** Work in $`K(X)`$, and take
```math
\begin{aligned}
 h&=-38-2\theta,\quad l=(-a^2+2a-13)/4,\quad c=(a^2+1)/2,\\
 s_0&=(7a^2-28a+101)/10,\quad s_1=(9a^2-16a+57)/10,\\
 V&=2u^2-15u-h/2,\qquad W=u+l,\\
 L&=c\big(\xi W-s_0 V-s_1 w\big).
\end{aligned}
```
All constants can be checked by reducing cubics. In particular $`s_0^2+s_1^2=\xi`$ and $`V^2+w^2=\xi W^2`$ on $`X`$. In the embedding with coordinates $`u^2,u,1,w`$ the latter is a rank-three quadric. The expression $`L`$ is its tangent plane at the ruling with $`(V,w,W)=(s_0,s_1,1)`$. Indeed the product with $`c(\xi W+s_0 V+s_1w)`$ is $`c^2(s_1 V-s_0 w)^2`$.

Let $`L_i`$ be the three conjugates. The conic of rulings cuts out a pencil $`H_i`$ on $`X`$, the tangent plane cutting twice a fiber, so $`2H_i\sim2D_X`$. The vertex is off $`X`$ since a vertex on the intersection of the quadrics would give a singular point. The three cones and the original cone $`u^2\cdot1=u\cdot u`$ are distinct. A pencil with square the embedding bundle determines its cone uniquely by the image of the symmetric square of its two-dimensional section space, so $`H_i-D_X`$ are the three nonzero points $`R_i`$ of $`E[2]`$. Their labelling by $`\theta_i`$ is the unique equivariant one since $`S_3`$ has trivial centralizer in the permutations of the three roots.

In square classes let
```math
\lambda=L\,N_{K(X)/\mathbb Q(X)}L.
```
This has square norm. Component $`i`$ in square classes is $`L_j L_k`$ for the complementary pair, with half-divisor class $`R_j+R_k=R_i`$. To see the divisor statement on the affine chart divide the linear form by the section with divisor $`2D_X`$. Each divisor is even. Consequently the sign-triple torsor extends étale over $`X`$ by locally dividing out the even orders. Geometrically its three nontrivial character covers correspond to all three nonzero 2-torsion line bundles. Hence it is the multiplication-by-two torsor with the Weil labelling. Equivalently the connected degree-four cover has exponent-two deck group, and its three quadratic subcovers determine the labelling. This supplies the auxiliary $`Y\to X`$ without solving a global 4-Selmer problem. Choosing an origin above a contact point gives a cocycle valued in $`E[4]`$ lifting the class of $`X`$.

For $`M=L`$ set
```math
t_i(M)=\operatorname{Tr}_{K(X)/\mathbb Q(X)}(M a^i/g'(\theta)),\quad
 H_M=(t_{i+j}(M))_{0\le i,j\le2},\quad
 d_1=t_0,\quad d_2=t_0t_2-t_1^2,\quad d_3=\det H_M.
```
An explicit quaternion over $`\mathbb Q(X)`$ for AT (3) is
```math
\boxed{\mathcal B=(-d_2,\,-d_1d_3/d_2).}
```
The same rule with $`M=L\eta`$ evaluates the translate by $`D_Z-2[Q_v]`$. If a pivot vanishes, use another basis or the extended Brauer class.

Here is the identification with $`q_2(\lambda)`$. The untwisted conic $`\operatorname{Tr}(z^2/g'(\theta))=0`$ is the projective line of the degree-two pencil on $`E`$. Over the roots its Veronese coordinates are
```math
z_i=(x-\theta_i)^2-g'(\theta_i).
```
Indeed $`\sum_i z_i^2/g'(\theta_i)=0`$ by reduction modulo $`g`$ and extraction of the quadratic coefficient by Lagrange interpolation. The three quadratics are independent by Vandermonde. The zero pair of coordinate $`i`$ consists of the images of halves of $`R_i`$, since $`x(P+R_i)=\theta_i+g'(\theta_i)/(x(P)-\theta_i)`$. Thus translations by $`E[2]`$ act by diagonal signs projectively. This action is faithful, and the identification with sign triples modulo scalars is the unique $`S_3`$-equivariant one, hence the Weil identification. Twisting by $`\lambda`$ gives the conic with Gram matrix $`H_L`$, since the norm factor is common to the three entries and squares can be removed. Its Brauer class is the boundary of the theta lift of this projective representation. Dualizing the pencil makes no difference for a class of order dividing 2. Diagonalizing gives coefficients $`d_1,d_2/d_1,d_3/d_2`$, proving the quaternion formula. This also proves unramifiedness on the curve from the global étale construction. Multiplying $`L`$ by $`\eta`$ twists by precisely the additional Kummer class, independently of $`Q_v`$ by (15). No numerical group law on a torsor with a fictitious rational origin is needed.

### 4.3 Local verification and the sum

**PROVED.** Write $`b_0=(a^2-2a+7)/2`$, $`\varpi=3+b_0`$. The basis $`1,a,b_0`$ has discriminant $`-2284`$, and $`\varpi`$ satisfies the Eisenstein equation $`x^3-8x^2+4x-2=0`$ at 2. This proves maximality there, and the discriminant proves it elsewhere. In particular 2 is totally ramified. The only odd denominators in the tangent coefficients can be above 5. The following checks fix the local support.

* At odd primes outside $`5,571`$, $`\xi,c`$ are units (norms 1 and 25). Use integral primitive homogeneous coordinates for the quartic. At each prime of $`K`$, $`V,w,W`$ cannot all reduce to zero, since $`\operatorname{Norm}(2l^2+15l-h/2)=571/2`$, and at infinity $`V`$ is a unit. If the tangent value vanishes modulo the prime, then $`W`$ is a unit. Otherwise $`V^2+w^2=0`$ and $`s_0 V+s_1 w=0`$ force $`V=w=0`$ since $`s_0^2+s_1^2=\xi`$ is a unit. The opposite tangent value is therefore a unit. The product identity gives even valuation for $`L`$ in that case as well. Homogenizing only changes square factors. Thus $`\lambda(P)`$ is unramified, hence Kummer at these good primes. Use continuity at an actual zero.
* At 571 take $`u=0,w\equiv219\bmod571`$. The two primes over 571 have $`a=218,177`$, of ramification indices $`1,2`$. The tangent values are units at both, so the sign-triple class is unramified. Indeed via the split norm sequence restriction to inertia can be checked on each factor by Shapiro. Here the local Kummer group equals the unramified subgroup. The component group is trivial and multiplication by 2 on the connected special fiber is onto over the algebraic closure and étale, so every local point can be divided over the maximal unramified field. The groups have equal size since $`|H^1_{\rm nr}(\mathbb Q_p,E[2])|=|E[2](\mathbb Q_p)|=|E(\mathbb Q_p)/2|`$ at odd $`p`$.
* At 2 choose $`u=1,w=\sqrt{-127}\equiv193\bmod256`$. Put $`L_0=L(1,193)`$. With $`v_\varpi(2)=3`$, direct substitution gives
```math
v_\varpi(L_0)=-2,\qquad
 v_\varpi(\varpi^8 L_0 N(L_0)\xi-b_0^2)=7.
```
Replacing 193 by the actual root preserves this congruence, since $`c,s_1`$ are units and the relative change in $`L_0`$ has valuation at least 26, also sufficient under the norm. Hensel with $`7>2v_\varpi(2)`$ shows $`\lambda(P)`$ has square class $`\xi`$, hence is Kummer. The assertion at 571 and 2 extends to all $`P`$ by (15). At the real place the single real component gives $`E(\mathbb R)/2=0`$ and $`H^1(\mathbb R,E[2])=0`$ (conjugation swaps two roots).
* At 5 use $`u=3,w^2=-639,w\equiv1\bmod5`$. In order $`a=1,2,3\bmod5`$ the valuations of $`L`$ are $`0,0,1`$. One direct check is that $`c`$ has valuation 1 at roots 2 and 3, and the poles of $`s_0,s_1`$ occur only at root 2. At that root the two numerators divided by 2 are units and their combination with $`V,w`$ has nonzero residue after multiplying by 5. At roots 1 and 3 the unscaled tangent is a unit. Thus the valuation parities of $`\lambda`$ are $`110`$, giving exactly the Frobenius vector of $`\xi`$ as tame direction. The unramified vector of $`\eta`$ is $`011`$. Their dot product is 1 modulo 2, which is the alternating Weil pairing in product-one sign coordinates. Equivalently the local cup is the sum of Hilbert symbols on the three components. The only odd valuation of $`L`$ pairs with the nonsquare 3 at root 3, and the scalar norm contributes nothing since $`N\eta`$ is square. Its invariant is $`1/2`$.

The other local differences vanish by Kummer isotropy. Thus for every choice of adelic points
```math
\sum_v\operatorname{inv}_v
       \big(\mathcal B(P_v+D_Z-2[Q_v])-\mathcal B(P_v)\big)=1/2.
```
At 5 the vector $`110`$ pairs trivially with itself. Thus this construction also has the separate vanishing in (14). At this stage (8) identifies the sum with $`P_2(\xi,\eta)`$ without any prior assumption about the size of Sha.

### 4.4 Direct evaluations at several points

**PROVED by the preceding local argument. Numerical cross-check by the quaternion itself.** I used PARI square roots to precision $`O(p^{50})`$, lifted to integers, computed the five traces by exact arithmetic in the cubic field, then called hilbert on the two rational diagonalization parameters. Each row below gives the ordered signs at $`L,L\eta`$. For reproducibility a parameter is encoded as $`(v,u)`$ for $`p^v`$ times a unit congruent to $`u`$ modulo $`p`$ for odd $`p`$, modulo 8 at 2. A minus sign means invariant $`1/2`$. The ordinate column gives its residue modulo $`p`$ or modulo 256 at 2.

| $`p`$ | $`u_X`$ | $`w_X`$ | parameters at $`L`$ | parameters at $`L\eta`$ | signs |
|---:|---:|---:|---|---|---|
|2|1|193|(4,5), (6,3)|(5,7), (−1,1)|+, +|
|2|1|63|(4,3), (5,7)|(3,5), (1,3)|+, +|
|571|0|219|(0,418), (0,14)|(0,200), (0,483)|+, +|
|571|3|149|(0,357), (0,461)|(0,414), (0,557)|+, +|
|5|2|2|(1,2), (4,3)|(1,2), (4,1)|−, +|
|5|2|3|(1,2), (2,3)|(1,1), (2,1)|−, +|
|5|3|1|(0,1), (1,1)|(0,2), (1,2)|+, −|
|5|4|3|(1,2), (2,1)|(1,2), (2,2)|+, −|

I checked both roots at $`u=1,3,5`$ for 2, $`u=0,3,10`$ for 571 and $`u=2,3,4`$ for 5, 18 evaluations of the pair in total. On $`Z`$ one may use the local choices in §4.1 and $`u_Z=0,w_Z^2=-64`$ at 5. I evaluated the translated class by the proved twist rule $`L\mapsto L\eta`$, without computing affine coordinates of $`P+t(Q)`$. The variation of the individual signs at 5 is real. Their quotient is always $`-1`$. For example at $`u_X=3,w_X\equiv1`$ the first parameters have unit square class 1 in the first slot. The translated parameters give the nonsquare 2 against an element of valuation 1. This is an immediate hand check.

### 4.5 Size of the finite space

**PROVED.** In this example one can bound the whole 2-Selmer group without accepting a rank program. Any Selmer square class in $`K`$ has even valuations at all odd primes, by the unramified argument above including 571. At 2 the single prime has residue degree one, so the square norm forces even valuation there too. Thus the group maps to $`\operatorname{Cl}(K)[2]`$ by taking half the divisor, with kernel in the unit square classes of square norm. These have order two by Dirichlet's unit theorem (one real place, one complex pair, and $`-1`$ has negative norm).

The Minkowski bound is $`(4/\pi)(6/27)\sqrt{2284}<14`$. The following accounts for every prime ideal of norm at most 13. The prime over 2 is principal by $`N\varpi=2`$. At 3 there is a degree-one prime $`P_3`$ at $`a=0`$ and its degree-two complement. At 5 write $`P_{5,j}`$ for $`a=j`$, $`j=1,2,3`$. At 7 the only degree-one prime $`P_7`$ has $`a=2`$. At 11 and 13 the cubic is irreducible by reduction. These factorizations follow by testing roots, since the index of the power basis is 2. Now $`Na=-9`$ gives $`P_3^2=(a)`$. The degree-two complement represents the inverse class. The norm $`-20`$ of $`a-1`$ makes $`P_{5,1}`$ principal, and the norm $`-60`$ of $`a-3`$ makes $`P_{5,3}`$ inverse to $`P_3`$ in the class group. The remaining prime over 5 is accounted for by $`(5)`$. Finally $`N(a-2)=-35`$ relates $`P_7`$ to $`P_{5,2}`$. Thus the class group has order at most two and $`|S_2|\le4`$.

Independence at 5 gives equality. The nonzero alternating pairing on the two basis vectors has zero radical, so $`E(\mathbb Q)/2=0`$, $`A[2]\simeq(\mathbb Z/2)^2`$ and $`2A[4]=0`$. In particular there is no higher 2-primary part, without assuming finite Sha. Reduction counts $`8,6,7`$ at $`5,7,11`$ exclude rational torsion by prime-to-residue-characteristic injection. Thus the rank is zero, and $`Q_2=G=A[2]`$ for the special bound 1. The single split prime 5 realizes the entire isometry of (10) since the independent vectors have pairing $`1/2`$.

**CONDITIONAL for all of Sha.** The 2-Selmer corank is zero by the preceding proof. Theorem 1.1 of [exact-low PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf) then gives the exact formula. I checked the numerical enclosure from [`numerics.md`](numerics.md) independently. The sign is positive, the component product 1. With $`z=e^{-2\pi/\sqrt{571}}`$ the Mellin split gives $`2\sum a_n z^n/n`$, through 40 about $`1.729363715`$, tail at most $`4z^{41}/(1-z)<0.00037`$ by Hasse–Hecke. For the period write $`g(x)=(x-e)((x-A_0)^2+B_0^2)`$. The cubic gives $`35<e<36`$, $`52<e-A_0<54`$, $`B_0^2<14`$. Bounding the integral over $`x\ge e`$ gives
```math
\pi/\sqrt{54(1+14/52^2)}\le\Omega_E\le\pi/\sqrt{52}.
```
Thus $`3<L(E,1)/\Omega_E<5`$, forcing order 4 under the stated low-rank hypothesis. No odd-primary claim is needed for the pairing calculation.

## 5. Conjugation, unitary normalization and real contact matrix

**PROVED. AT §6.** With $`M_v\delta_P=\exp(2\pi i\operatorname{inv}_v\mathcal B(P))\delta_P`$, direct evaluation on the point mass gives
```math
M_v W_v(Q) M_v^{-1}\delta_P
 =\exp(2\pi i\operatorname{inv}_v(\eta_v\cup_m\rho_v))W_v(Q)\delta_P .
```
Weights cancel from this calculation in the sense that the same weight occurs on both sides, even if zero. The identity is on the domain of the original weights. At the other primes $`\lambda(P)`$ is Kummer and $`q_m(\lambda(P))=0`$. In degree two the difference of a reflected point and $`P`$ is $`D'-2[P]`$, with Kummer class the contact class. For the first pencil (14) gives scalar $`+1`$, for the second the additional class is $`\eta_v`$. At a split odd prime the unramified contact cocycle acts on the four ramification points by translation by its Frobenius vector $`w`$, interchanging the two orbits of nonzero $`R`$ precisely if $`w\notin\{0,R\}`$. This is $`e_2(w,R)`$.

For the residue rule on $`Y^2=h(X)`$, $`R=(a,0)`$, the divisor $`[2]^*([R]-[O])`$ is principal by the action on $`\operatorname{Pic}^0`$. Its function normalized to leading term $`1/(2t)`$ at the origin squares to $`X(2W)-a`$. Translation by $`R`$ fixes it since the pullback divisor under the dual of the quotient by $`\langle R\rangle`$ is principal (the corresponding point maps to zero under the quotient). All of $`E[2]`$ cannot fix it, or $`[R]-[O]`$ would be principal. Thus its sign character is $`e_2(-,R)`$. This proves the Kummer coordinate rule with values 1 at $`O`$ and $`h'(a)`$ at $`R`$ by the local leading terms. At the stated primes the character is unramified, so the unit part suffices.

Write $`H=E(\mathbb A)/mE(\mathbb A)`$, $`l:S_m\to H`$ for local Kummer inversion and $`K_0=\ker(S_m\to G)`$. If $`l(\eta)=0`$ then all its specified Frobenius values vanish, so $`\eta\in K_0`$. It follows that $`l(S_m)/l(K_0)=G`$ inside $`H/l(K_0)`$. Equation (16) gives a character of $`H`$ trivial on $`l(K_0)`$, independent of the base point. The rows restrict to all characters of $`G`$ once. At a split good prime local Kummer inversion on the unramified group is evaluation at Frobenius, since its action on $`E[m]`$ is trivial. Thus the joint image is exactly the product of the prescribed subgroups. Uniform measure on the finite orbit is forced by translation invariance once probability mass 1 is chosen.

**PROVED. AT (18), RB (31)–(32).** Write $`N_G=|G|`$. The unscaled row inner products with counting measure are $`N_G\delta_{x,x'}`$ by perfection. Thus the unique common positive scalar for orthonormal rows is $`N_G^{-1/2}`$. Alternation gives $`U^*=U`$, so $`U^2=1`$ and
```math
U\mathbf1=\sqrt{N_G}\mathbf1_0,\qquad
             U\mathbf1_0=N_G^{-1/2}\mathbf1.
```
The phase is arithmetic. The square root is a consequence of **choosing** the unitary counting-measure transform. Neither the sum over rows nor its scaling has been derived as a coefficient of a continued series. Plain probability averaging would send $`\mathbf1`$ to $`\mathbf1_0`$ instead.

For a coordinate $`E[a_i]`$, the contact ratio at a split prime is 1 exactly for zero evaluation. Thus RB's $`N_i`$ counts the kernel of the two-column matrix of evaluations. Over $`\ell^e\parallel a_i`$, Smith valuations $`j,k`$ capped at $`e`$ give kernel size $`\ell^{j+k}`$ and determinant order $`\ell^{\max(0,e-j-k)}`$. Hence $`D_i=a_i/(a_i,N_i)`$ is precisely the order of the phase, independent of lifts and choice of coordinate basis. The mean over unit multiples of a root of order $`D_i`$ is $`\mu(D_i)/\varphi(D_i)`$ by Möbius inversion. Therefore (31) is $`U`$ composed with the orthogonal projection to invariants for separate unit scalings in each coordinate. The projection commutes with $`U`$, since inversion permutes the units. This proves the self-adjoint contraction, the involution on invariants and zero on their complement, and preserves (18). Averaging over possible such matrices still preserves the two stated vectors' images. For $`m=2`$ there is no loss. For one hyperbolic pair the actual matrix in the order $`0,\xi,\eta,\xi+\eta`$ is
```math
\frac12\begin{pmatrix}
                     1&1&1&1\\1&1&-1&-1\\1&-1&1&-1\\1&-1&-1&1
                     \end{pmatrix}.
```
This also verifies the degree-two indicator expression of RB by the cases zero, equal nonzero and distinct nonzero. A same-embedding positive compression cannot give this operator for $`G\ne0`$ since $`\mathbf1-\sqrt{N_G}\mathbf1_0`$ has eigenvalue $`-1`$. Even a positive contraction $`V`$ with $`V\mathbf1=c\mathbf1_0`$ has $`c^2\le c`$ by $`V^2\le V`$.

## 6. Fake-data tests for the phase and transform

**PROVED. F1.** Enlarge $`A`$ by a hyperbolic plane $`F=(\mathbb Z/n)^2`$ with its perfect alternating pairing and attach locally zero labels. At level $`m`$ the actual extra group would be $`Q_m(F)/Q_m(F)[B]`$, computed by §1. If it is zero the test is blind. Otherwise choose a pair in it with $`b(x,y)\ne0`$, e.g. $`n=m=2,B=1`$. The following distinctions matter.

* (1), (2) and the abstract (18) can be maintained in a formal direct sum with matching artificial Selmer rows. The transform on the enlarged paired group is a tensor product of two normalized transforms. It still sends constants to a delta with the new square-root multiplier.
* The geometric realization **fails**. Every local Kummer class for the extra column is zero, so all its $`t(Q_v)`$ are multiples of $`m`$. The right side of (16) vanishes against every genuine row. Thus (16) itself holds on the actual curves and detects no artificial phase. If one requires it to implement a nontrivial extra character, that requirement is impossible. In particular (3) fails for the chosen extra pair. There is no new Brauer class of the prescribed kind giving this value with locally zero inputs. Evaluation (9)–(11) already fails on the enlarged data, the claimed inclusion $`G\subset H/l(K_0)`$ fails, and contact counts cannot realize (31) on the new summand. This is a restriction beyond merely postulating an alternating pairing.
* In actual cohomology, a class with zero images in $`H^1(\mathbb Q_v,E)`$ need not have zero images in $`H^1(\mathbb Q_v,E[m])`$. The latter, stronger invisibility is the fake in this test. Merely adjoining formally locally soluble torsors does not determine their local contact data. The example in §4 has nonzero contact classes at 5 despite everywhere local solubility.

**PROVED. F2.** Replacing the free point group by a sublattice while retaining the genuine $`S_m,A`$, local torsors and classes does not enter (3), (16) or (18). At index prime to $`m`$ even the image modulo $`m`$ is unchanged. At other indices one cannot assume the same exact Kummer sequence for a fake point group. For example a primitive generator replaced by its $`m`$-multiple maps to zero modulo $`mE(\mathbb Q)`$. The Kummer interpretation then fails, independently of the validity of the local identities. If the free index is $`j`$ and the torsion order falls from $`d_E`$ to $`d'`$, the real point amplitude scales by $`d'/(jd_E)`$, the reciprocal of the total index. The arithmetic Gaussian formula remains true for the recomputed lattice. A proposed equality with an unchanged analytic amplitude is sensitive to the index.

**PROVED. F3.** A sign change only in the diagonal embedding of rational points at one prime changes no displayed local identity of curves and classes. In particular (3) holds for every choice of local points. The scalar real BSD expression is also unchanged. If instead one actively negates a local translation and keeps its Brauer row fixed, (16) changes phase to its inverse and still holds as a translation rule. Relative to the old label this can break (3) when the local phase has order greater than two. Such a local change need not come from a new global contact class. Simultaneous negation of the two Weil coordinates preserves their pairing. At $`m=2`$ even the one-sided negation is invisible. Formula (18) is an abstract orthogonality identity, invariant under consistent relabelling. No arbitrary local change of a fixed global cocycle is being assumed.

## 7. IB §§5–7 and the Gaussian factor

**PROVED for the arithmetic action.** Work on the incidence face $`s=0`$, so $`\alpha=a-1,\beta=b-1,u=\alpha+\beta`$. For good or exceptional places use the actual local norms (Euclidean at infinity, maximum at finite places). At $`P`$ factor the second binary quadratic with roots represented by rational vectors $`w,w'`$ and first vector $`v`$. Its scalar for rational representatives has product of absolute values 1. Passing to local unit vectors multiplies the absolute scalar by $`\|w\|_v\|w'\|_v/\|v\|_v^2`$. Thus IB (9) is exactly
```math
\prod_v |c_{12,v}(P)|_v=L_2(P)L_2(\iota_1P)/L_1(P)^2.
```
The same factorization handles a repeated root. At integral good primes the specialized form is primitive because a whole fiber cannot vanish on the smooth model, so Gauss's lemma gives a unit. Stripping the point-independent gamma ratio from IB (7) leaves the indicated power $`-2\beta`$. This is a normalization of the point transformation. A product of $`\gamma_v(z)`$ regularized as $`\Lambda_{\mathbb Q}(z)/\Lambda_{\mathbb Q}(1-z)`$ is 1 by the zeta functional equation, not an absolutely convergent product on the boundary. At a double root this justifies the extended arithmetic rule, without claiming a separate distributional restriction theorem there.

Multiply that power by $`L_1(\iota_1P)^{-2(\alpha+2\beta)}L_2(\iota_1P)^{2\beta}`$. Since $`L_1`$ is invariant, the result is exactly $`L_1(P)^{-2\alpha}L_2(P)^{-2\beta}`$. The involution is a bijection, proving (10), and interchange gives the other reflection. The composition is translation by $`T=T_2-T_1`$ with parameter shift $`(\alpha,\beta)\mapsto(\alpha-2u,\beta+2u)`$. Absolute convergence for bounded initial data at $`\Re u>0`$ follows from $`\log L_i=h(P)+O(1+\sqrt{h(P)})`$ by the degree-two height machine, a degree-zero correction linear in the free point plus a bounded term. This also bounds the transformed weight by an exponential in $`O(1+\sqrt h)`$ for fixed parameters.

**PROVED. IB (11).** Use
```math
h(P)=\lim_{n\to\infty}4^{-n}h_x(2^nP)=2\widehat h(P),\qquad
 \langle P,Q\rangle=\tfrac12(h(P+Q)-h(P)-h(Q)).
```
For the polar divisor $`D_i`$ of the pencil choose a geometric ramification point $`A_i`$. Then $`D_i\sim2[A_i]`$ and $`2(A_2-A_1)=T`$. The height associated to $`(O)`$ is $`h/2`$. Transport twice its canonical metric to $`D_i`$, subtracting $`\log|g_i|_v`$ for $`\operatorname{div}(g_i)=D_i-2[A_i]`$, with Galois average and normalized extension weights. The product formula gives global value $`h(P-A_i)`$, independent of the branch point since the alternatives differ by torsion. The local metric difference $`\varphi_{i,v}`$ from the given projective metric is continuous across the poles by cancellation of the divisor singularities and zero outside a finite set by integral models. The local canonical function is invariant under $`\iota_i`$ since pullback differs by a constant and the involution squares to 1. The projective metric is invariant as well.

In the affine chart put $`r(P)=F((x_1(P),1),(1,0))`$. Pulling back the leading coefficient in the second variable gives divisor $`D_2+\iota_1^*D_2-2D_1`$, including multiplicities at branch points. Factoring the two roots in the affine chart yields
```math
\log|c_{12,v}|_v+\varphi_{2,v}(P)+\varphi_{2,v}(\iota_1P)-2\varphi_{1,v}(P)
 =\log|r(P)|_v+\lambda_{2,v}^\circ(P)+\lambda_{2,v}^\circ(\iota_1P)-2\lambda_{1,v}^\circ(P).
```
By the principal-divisor formula for Néron functions the right side is constant. For the global sum evaluate at a geometric point avoiding the divisors and average over its places. With $`V=P-A_1,\ W=A_2-A_1`$, the sum is $`h(V-W)+h(V+W)-2h(V)=2h(W)=h(T)/2`$. The reversed constants have the same sum. Adding $`(C_{21,v}-C_{12,v})/4`$ to the second local height adds zero globally and makes both local constants equal to $`c_v^\circ=(C_{12,v}+C_{21,v})/2`$. This proves all parts of (11).

**PROVED. IB (12)–(13).** Put
```math
\log f_{\alpha,\beta,v}=-2\alpha\varphi_{1,v}-2\beta\varphi_{2,v}
                   +\alpha\beta c_v^\circ/u
```
in exponential notation. Substitution of $`(\alpha+2\beta,-\beta,\iota_1P)`$ changes the exponent by
$`2\beta(\varphi_2(P)+\varphi_2(\iota_1P)-2\varphi_1(P)-c_v^\circ)=-2\beta\log|c_{12,v}|`$.
The second formula follows by exchange. This proves the local rule for the density with invariant differential, since the involution preserves its absolute measure. On a split torsor choose a rational origin, identify the free real vectors $`A_i=\overline T_i/2`$ and use the complex bilinear extension of the form. The projective height factors times the canonical corrections give exponent
```math
-2\alpha h(\bar P-A_1)-2\beta h(\bar P-A_2)+\frac{\alpha\beta}{2u}h(T)
 =-2u\,h\left(\bar P-A_1-\frac{\beta}{2u}\overline T\right).
```
Indeed the completion cost is $`2\alpha\beta h(A_2-A_1)/u=\alpha\beta h(T)/(2u)`$. Thus (13) holds term by term, periodic under $`\beta\mapsto\beta+2u`$ by reindexing, with no claim that this is the least period. The rational-point sum on a nontrivial torsor is empty.

**PROVED. IB (14).** For $`r>0`$ give the free lattice $`\Lambda`$ its height inner product, covolume $`\sqrt{R_E}`$, and use real $`u>0`$. An integral matrix of nonzero determinant on the shift torus is surjective and preserves Haar probability. Hence averaging over any $`r`$ independent shifts unfolds the sum exactly to
```math
d_E(\pi/(2u))^{r/2}/\sqrt{R_E}.
```
The constant counts each torsion point. Poisson summation gives this same factor times
```math
\sum_{v\in\Lambda^*} e^{-\pi^2\|v\|^2/(2u)}
                    e^{2\pi i\langle v,A\rangle}
```
at a fixed real shift $`A`$, so the relative error is $`O_E(e^{-c_E/u})`$ uniformly in the real shift. The $`r`$-variable average is a new family of shifts. One fixed pair of pencils ordinarily supplies only one direction, which is not enough to unfold all $`r`$ dimensions exactly. Even in rank one the local reflection laws allow a scalar depending only on $`u`$. The arithmetic calculation does not fix such a scalar for a global continuation.

**Numerical check.** On 37a1, $`y^2+y=x^3-x`$, PARI ellheight at $`(0,0)`$ gives $`0.0511114082399688402358861`$ in agreement with [`numerics/curves.json`](../numerics/curves.json). Using that basis and $`d_E=1`$, I summed from $`-120`$ to 120 and averaged 64 equally spaced shifts $`0.37+3j/64`$ including an index-three direction. The figures below are floating-point checks.

| $`u`$ | shift 0 | shift 0.37 | shift average | $`\sqrt{\pi/(2uR_E)}`$ |
|---:|---:|---:|---:|---:|
|20|1.259462743|1.226024418|1.239612701|1.239612701|
|5|2.479225422|2.479225387|2.479225401|2.479225401|
|1|5.543716529|5.543716529|5.543716529|5.543716529|
|0.1|17.530770933|17.530770933|17.530770933|17.530770933|

## 8. What the continuation would have to prove

**PROVED as an arithmetic reduction.** Assume positive algebraic rank and let $`A_m=E(\mathbb Q)/m`$, $`T_0=\ker(S_m\to G)`$, where $`G`$ is the AT quotient. Put $`k_m=|A[m]|/|G|`$. This is the size of the kernel on $`A[m]`$, including the quotient in AT (1). If $`mA=0`$, $`k_m=|A[B]|`$ and RB's group coincides with this one. Otherwise RB's $`A[m]/A[m][B]`$ and AT's $`G`$ must be distinguished.

For completeness, the split-order calculation in RB (26) uses the following arithmetic. The height $`H(D)`$ is the square root of the discriminant of the closure order outside the exceptional set, with maximal split orders at that set, as in [`ideal-mean.md`](ideal-mean.md) §4. A split divisor is possible only on a trivial torsor. On it, an ordered tuple of distinct points has prescribed sum $`P_\xi`$ and
```math
\log H(D)=\tfrac12\sum_{i<j}h(P_i-P_j)+o(\sum_i h(P_i)).
```
Indeed at good places adding one section to the union of the preceding sections gives an intersection exact sequence. Restricting the product of their local equations to the new section adds the pairwise lengths. These lengths give the order index exponent, and by translation are denominator valuations of the differences. The full height difference from twice this denominator sum consists of the bounded height comparison and finitely many local proximities to $`O`$, including infinity. For the omitted local terms write $`P=nQ+T`$ with a finite set of representatives for fixed $`n`$. Near $`O`$, $`Q`$ approaches an algebraic preimage of $`O`$ for this étale map. Negative log distance is at most that of $`x(Q)`$ from the corresponding algebraic $`x`$-value plus $`O_{v,n}(1)`$, since the projective $`x`$-map is locally Lipschitz. The local Roth bound gives $`3h(Q)+O_{v,n}(1)`$ outside finitely many exceptions, also at finite places. Equal $`x`$-values affect only finitely many $`Q`$. Use $`h(Q)=h(P)/n^2+O_n(\sqrt{h(P)}+1)`$ and let $`n`$ increase. This argument is ineffective but suffices for the limit.

Put $`Y_i=\bar P_i-\bar P_\xi/m`$. The quadratic form is $`(m/2)\sum_i h(Y_i)`$ with $`\sum_i Y_i=0`$. Before the scalar $`m/2`$, eliminating the last variable gives matrix $`(I+\mathbf1\mathbf1^t)\otimes B_{\rm ht}`$ of determinant $`m^r R_E^{m-1}`$. Squeeze between $`1\pm\epsilon`$ multiples with bounded additive error, use the Gaussian integral on a shifted lattice, count $`d_E^{m-1}`$ torsion choices and divide by $`m!`$. Coincidences lie in smaller ranks since $`r>0`$. This proves
```math
B_m(\xi)=
 \left(m!m^{r/2}\lim_{u\downarrow0}u^{r(m-1)/2}
      \sum_{D\ {\rm reduced,\ split}} H(D)^{-u}\right)^{1/(m-1)}
       (m/(2\pi))^{r/2}
 =\frac{d_E}{\sqrt{R_E}}\mathbf1_{A_m}(\xi).
```
The mean square over $`S_m`$ is therefore $`d_E^2/(R_E|A[m]|)`$. In the zero fiber of the quotient exactly $`|A_m|`$ of its $`|T_0|=k_m|A_m|`$ entries contribute. The root mean square over each fiber is
```math
\mathcal B_m=\frac{d_E}{\sqrt{R_E k_m}}\mathbf1_0.
 \tag{A}
```
Thus the bounded correction in RB when $`mA=0`$ is essential. At rank zero this derivation fails because the coincidences need not be lower order.

**PROVED. Related RB selection and correction (27), (29)–(30).** For the RB quotient $`G'=A[m]/A[d]`$, $`d=(B_E,m)`$, its preimage of zero is $`T'=A_m+S_m[d]`$ by §3. Embed $`B_E A[m]\simeq G'`$ in $`E[m]^k`$, $`k=\lceil d_{\rm gen}(G')/2\rceil`$, where $`d_{\rm gen}`$ is the minimum number of generators. This is possible by elementary divisors. Extend each coordinate homomorphism to $`A[m]`$ and precompose with multiplication by $`B_E`$ and the Selmer quotient. The resulting evaluations lie in the image proved in §3. Thus $`k`$ split primes realize the indicator of $`T'`$ by multiplying their contact ratios. Conversely a joint kernel $`T'`$ embeds $`G'`$ into that many elliptic planes, proving minimality by the primary generator bound. The mean of the product is $`|A[d]|/|A[m]|`$, giving RB (30) by the mean square above. Inverting (24) and taking a further square root gives the fourth-root density correction (27) once divided by $`\sqrt{|A[d]|}`$. **CONDITIONAL** for (28) as a substitution using the analytic half-step limit with its own hypotheses. I have not rederived that analytic limit here.

**CONDITIONAL (b), precise scalar statement.** Use rank equality (Theorem 1.1 of [bsd-rank PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf)) and finite Sha (Theorem 1.1 of [sha-finite PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf)) as hypotheses. Let $`b_0=\Omega_E\prod c_p(E)`$, $`C_E=L^{(r)}(E,1)/r!`$, and take the proposed constant incoming vector $`\mathcal A_m=\sqrt{b_0/C_E}\,\mathbf1`$. For positive real square roots assume $`C_E>0`$, for example from elliptic RH as stated in Theorem 1.1 of [rh-sym PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) and positivity of the Euler product far to the right. Alternatively include positivity in the proposed equality itself, since it follows from the BSD target. The identification of this amplitude with a specific continued analytic mean uses the separate analytic normalization in [`ideal-mean.md`](ideal-mean.md) §§3,5, **UNVERIFIED** here. No such identification with a two-pencil Laurent coefficient is assumed. The equation to prove on this vector is
```math
\boxed{\quad \mathcal B_m(x)=
    |G|^{-1/2}\sum_{y\in G}\exp(2\pi i b(x,y))\mathcal A_m(y)
                      \quad(x\in G).\quad}                       \tag{T}
```
The averaged RB matrix acts identically on this vector. By (18) only the zero component is substantive. Squaring the positive entries gives
```math
\frac{d_E^2}{R_E k_m}=\frac{|G|b_0}{C_E}
 \quad\Longleftrightarrow\quad
 M_E=\frac{C_E d_E^2}{b_0 R_E}=|A[m]|.
```
Thus (T) is equivalent to strong BSD if $`mA=0`$, or for all sufficiently divisible $`m`$ under finiteness. **WRONG** as a general consequence of BSD at one fixed insufficient level. A reduced quotient without the kernel correction would give $`|G|`$ in place of $`|A[m]|`$. Degree-two pencils alone cannot represent classes of odd order, or of order greater than two. The existence of degree-$`m`$ translations on a Picard scheme is not a two-pencil embedding of those torsors.

**OPEN operator statement, (c) as an unspecified continuation.** To assert that a continuation actually implements $`U`$, specify incoming tests indexed by $`y`$, outgoing linear residue or boundary measurements indexed by $`x`$, a common continuation domain or prescription, and fixed normalizing factors independent of the vector. With $`K_{xy}(u)`$ the resulting normalized coefficient on the $`y`$-th basis input, the requirement is
```math
\lim_{u\downarrow0} K_{xy}(u)
             =|G|^{-1/2}\exp(2\pi i b(x,y))
             \qquad\text{for every }x,y.
 \tag{Op}
```
Equivalently on this fixed finite space require convergence in operator norm. One must also identify the actual incoming and outgoing values with the amplitudes in (T). A root mean square on arbitrary test inputs is nonlinear, so it cannot itself be the asserted linear boundary map. Even (T) leaves the whole action on the orthogonal complement of constants unspecified. Thus (Op) is neither supplied by finite Fourier inversion nor implied by the scalar BSD assertion. It would be an extra theorem. The literal claim for componentwise continuation with no mixing operation is **WRONG** when $`G\ne0`$. Zero off-diagonal entries on a convergence domain continue to zero by uniqueness, whereas all entries of $`U`$ are nonzero.

**CONDITIONAL scope check.** Taking the continuation statements of [`incidence-tube.md`](incidence-tube.md) (3), (15), (24) as inputs, the given tubes require $`\Re u>1`$. Its global incidence residue at $`s=2`$ for a fixed pencil pair is $`\kappa_S\mathcal Z(a,b)\Theta_f(a,b)`$ with $`u=a+b`$, separately continued for $`\Re u>0`$. This rational-point sum is zero on nontrivial torsors. A local weak residue at $`s=0`$ uses $`u=a+b-2`$ and measures local incidence. Its rational arithmetic action from IB is on the latter face. A limit as $`u\downarrow0`$ needs its own normalization and limiting argument. None of these individual operations specifies the mixed coefficients (Op). Even composing the local reflections at a single rationally defined translation gives no global phase by (16). To access the phase one needs the actual adelic shifts and an operation producing their sum.

During this audit [`PROGRESS.md`](PROGRESS.md) added a different ratio at the top. **UNVERIFIED** for the derivation of [`affine-residues.md`](affine-residues.md) (6). **PROVED as algebra** if its limit is $`R_E/(d_E^2 C_E)`$, then evaluation as $`1/(b_0|A|)`$ is again equivalent to strong BSD. This alone says nothing about the nonconstant columns in (Op).

## 9. Smallest nontrivial matrix and a positive-rank truncation

**PROVED.** The smallest nontrivial perfect alternating group is the hyperbolic plane of order 4, and the matrix in §5 sends $`\mathbf1`$ to $`2\mathbf1_0`$. Section 4 realizes all four labels using the single prime 5. But 571a1 has only $`O`$ as rational point. Its rational degree-two Picard classes on each soluble torsor form a singleton, so there is no pair of distinct rational pencils there. Even the reduced split degree-two divisor sum on the trivial component is empty. **WRONG** to extrapolate RB (26) or a two-pencil continuation test to that example. It tests the phase and multiplicity in finite Fourier analysis only.

### A rank-one control with two different rational pencils

**PROVED up to the indicated classical inputs and explicit arithmetic, CONDITIONAL for full Sha on the low-rank input.** I found the following additional curve in a small search and checked its normalizations separately.
```math
E_*:y^2+y=x^3+x^2+17x,\qquad P=(0,0),\qquad
 \Delta=-308627=-11\cdot28057 .
```
The two bad fibers are $`I_1`$, $`a_{11}=a_{28057}=1`$, so $`N=308627`$, the Tamagawa product is 1 and the root sign is negative. The finite point counts $`3,6,4,10`$ at $`3,5,7,13`$ exclude all rational torsion by reduction. Hence $`P`$ has infinite order.

Here are independent checks of rank and saturation. By modularity and splitting the Mellin integral at the fixed point,
```math
C=L'(E_*,1)=2\sum_{n\ge1}\frac{a_n}{n} E_1(nt),\qquad
 t=2\pi/\sqrt N,\quad E_1(x)=\int_x^\infty e^{-v}dv/v .
```
Indeed differentiating the odd Mellin combination gives the log of the ratio to the fixed point, and integration by parts gives $`E_1`$. The tail beyond $`J`$ is bounded by $`4e^{-(J+1)t}/((J+1)t(1-e^{-t}))`$. With point counts, Hecke recursion and 128-bit Arb intervals I get $`10.10144477058129085391677`$ through 1000, interval radius below $`2\cdot10^{-25}`$. To reproduce the enclosure use
$`E_1(x)=-\gamma-\log x-\sum_{j=1}^{100}(-x)^j/(j\,j!)`$
with error $`<2^{-120}`$ for $`0<x<12`$ by the alternating tail. The remaining infinite tail is $`<0.000381`$. Thus analytic rank one and hence algebraic rank one and finite Sha by the classical Gross–Zagier–Kolyvagin theorem.

For saturation, duplication on $`x`$ is given by the homogenized quartics with affine expressions
```math
F=x^4-34x^2-2x+288,\qquad D=4x^3+4x^2+68x+1 .
```
No common prime cancels at a rational point. At good reduction this is the duplication morphism, and at $`I_1`$ every rational point reduces to the smooth locus of the minimal model. Common vanishing would require a singular point (at odd primes $`F`$ at a zero of $`D=4g`$ is $`g'^2`$, and at 2 the affine denominator is 1). The largest absolute coefficient sum is at most 325. The real maximum of $`|F|,|D|`$ is at least $`\max(1,|x|)^4/3`$. For $`|x|\le1`$ use $`F`$, for $`1\le |x|\le8`$ use $`|D|\ge4|x|^3`$ since $`68|x|-1\ge4|x|^2`$, and beyond 8 use $`F`$. Thus
```math
h_x(Q)-\log(3)/3\le h(Q)\le h_x(Q)+\log(325)/3 .
```
At $`8P`$, the naive log height is $`\log(2221716403297533584955115292128311749472)`$, giving $`1.409<h(P)<1.45`$ after division by 64. If $`P=jQ`$, $`|j|\ge2`$, then $`h_x(Q)<\log3`$. On the minimal model the denominator is a square, so $`x`$ is in $`\{-2,-1,0,1,2\}`$. Substitution leaves just $`\pm P`$, a contradiction. Thus $`P`$ generates. PARI ellheight gives $`R=1.4176398586696000`$.

Write $`x^3+x^2+17x+1/4=(x-e)((x-A)^2+B^2)`$, with $`-0.015<e<-0.014`$, $`c=e-A=(1+3e)/2`$, $`D_*=3e^2+2e+17`$. The real period is
```math
\Omega=\int_0^\infty\frac{dt}{\sqrt t\sqrt{t^2+2ct+D_*}}.
```
Comparing the quadratic with $`(t+\sqrt{D_*})^2`$ and $`\tfrac12(1+c/\sqrt{D_*})(t+\sqrt{D_*})^2`$ gives $`1.54<\Omega<2.10`$. Thus $`3<C/(\Omega R)<5`$. Assuming Theorem 1.1 of [exact-low PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf), applicable by rank one and finite Sha, the full order is 4, hence $`(\mathbb Z/2)^2`$ by the perfect alternating pairing. This low-rank control is not an independent proof of the analytic comparison in higher rank.

### Contact selector and actual split-order truncations on $`E_*`$

**PROVED for the exhibited classes.** The mod-2 image is $`S_3`$ by irreducibility of $`4x^3+4x^2+68x+1`$ and nonsquare discriminant. At $`251`$ its roots in order are $`33,90,127`$. The Kummer class of $`P`$ has character coordinates given by the square classes of the three $`-\theta_i`$, all square at 251. Two further locally soluble pencils are
```math
\begin{array}{ll}
 X':w^2=-7u^4+16u^3-14u^2+12u+5,\\
 Z':w^2=5u^4+4u^3-2u^2-8u-15.
 \end{array}
```
Their discriminants are $`-2^8 N`$. At 2 use $`u=3,0`$ respectively ($`-220=4(-55),-15`$), at 11 use $`0,3`$, at 28057 use $`1,1`$, and at infinity use $`0,3`$. The finite odd values are respectively $`5,456`$ at 11 and $`12,-16`$ at 28057, nonzero squares. Hasse and lifting handle the other primes. The map check of §4.1 works with $`n_X=2u^4+18u^3+32u^2-58u+19,\ n_Z=u^4+18u^3+80u^2+34u+4`$ and
```math
\begin{aligned}
 2j_X&=-79u^6-196u^5+955u^4-1430u^3+535u^2-426u+259,\\
 2j_Z&=-43u^6-402u^5-445u^4-350u^3-715u^2-1192u-239 .
\end{aligned}
```
In both cases $`j^2=n^3+n^2f+17nf^2+f^3/4`$ and $`\operatorname{Res}(f,n)=N^2`$. With $`\theta^3+\theta^2+17\theta+1/4=0`$, $`n-\theta f`$ divided by its leading coefficient is a square. To check, write the monic quartic as $`u^4+a_3u^3+a_2u^2+a_1u+a_0`$, set $`h=a_3/2,k=(a_2-h^2)/2`$, and substitution gives $`a_1=2hk,a_0=k^2`$. The leading coefficients $`2+7\theta`$ and $`1-5\theta`$ have Legendre sign vectors $`(+,-,-)`$ and $`(-,-,+)`$ at 251, respectively. They span the whole elliptic plane there. Thus the labels are independent modulo the Kummer subgroup. **CONDITIONAL** on the preceding full Sha calculation, evaluation at 251 has exactly the rational Kummer kernel on $`S_2`$, hence realizes (31) by itself. Taking the second pencil by adding the nonzero rational point $`P`$ gives two distinct rational pencils on each component.

**Numerical experiment, HEURISTIC as a limiting check.** Take $`S=\{2,11,28057\}`$. In the two rational degree-two classes use sums $`kP`$, $`k=0,1`$. The unordered distinct split pair with difference $`jP`$, $`j>0,\ j\equiv k\bmod2`$, has members $`((k+j)/2)P,((k-j)/2)P`$. Its order height $`H_j`$ is the positive square-root denominator of $`x(jP)`$ with the $`S`$-parts removed. This is exactly the intersection formula for two sections in §8. I used the division-polynomial values $`W_j=\psi_j(P)`$, initialized by
```math
W_0=0,\quad W_1=W_2=1,\quad W_3=-288,\quad W_4=-9793,
```
and the recursions
```math
\begin{aligned}
 W_{2n+1}&=W_{n+2}W_n^3-W_{n-1}W_{n+1}^3,\\
 W_{2n}&=W_n(W_{n+2}W_{n-1}^2-W_{n-2}W_{n+1}^2)/W_2 .
 \end{aligned}
```
At good primes the multiplication morphism has no base points and the projective denominator is $`\psi_j^2`$ for integral $`P`$, so this gives the correct prime-to-$`S`$ part. I checked the unreduced $`W_j^2`$ against PARI rational multiplication denominators for $`1\le j\le16`$ and $`j=80,201,480`$.

Define $`B_k(u,J)=2\sqrt{2u/\pi}\sum_{1\le j\le J,\ j\equiv k\bmod2} H_j^{-u}`$. This includes the distinctness constraint. The table gives the zero-fiber RMS divided by the **separately** estimated constant incoming amplitude,
```math
\rho(u,J)=\sqrt{(B_0(u,J)^2+B_1(u,J)^2)/2}\sqrt{C/\Omega}.
```
I used $`C=10.101444792156643`$ from the Mellin sum through 2000, $`\Omega=1.781384166504274`$ from the real period (the two complex PARI periods are conjugate, with this sum). The $`B_k`$ columns use $`J=480`$.

| $`u`$ | $`B_0`$ | $`B_1`$ | $`\rho(u,240)`$ | $`\rho(u,480)`$ |
|---:|---:|---:|---:|---:|
|0.1|0.783969632|1.021472909|2.168164457|2.168164457|
|0.01|0.785284935|0.856517328|1.956645655|1.956645655|
|0.001|0.817188408|0.841936522|1.975651581|1.975651581|
|0.0003|0.826862133|0.840502181|1.985307039|1.985308452|
|0.0001|0.832177286|0.840087684|1.982716924|1.991099250|

The predicted point amplitude is $`1/\sqrt R\simeq0.8398796185`$, the analytic one $`\sqrt{\Omega/C}\simeq0.4199398092`$. The ratio 2 is visible without multiplying any computed sum by $`\sqrt{|G|}`$. At the smallest $`u`$ the two cutoffs visibly differ. I have no certified finite-cutoff tail estimate for these order sums. The exact statement takes the infinite series first and then $`u\downarrow0`$. This experiment uses the split-order heights of RB, not a numerical continuation of the two-pencil series or a measurement of its off-diagonal entries.

## Decision and next test

**PROVED** for the arithmetic phase and Gaussian identities. **CONDITIONAL (b)** for the equality of the indicated amplitudes with the full correction. **OPEN** for a global construction implementing (Op). The most discriminating next test is to construct one genuinely mixed normalized boundary coefficient on $`E_*`$, with input the $`Z'`$ label and output the $`X'`$ label selected at 251. In the normalization of (Op) the prediction is $`-1/2`$. A residue applied separately to each component gives zero for this matrix entry. This distinguishes the actual character action from the already verified ratio on constants, and requires specifying the global mixing operation before taking the limit.
