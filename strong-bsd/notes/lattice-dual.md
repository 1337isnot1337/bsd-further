# Duality for locally marked torsors and the integral presentation

> [Review of the lattice calculation](lattice-audit.md). The covolume identities alone also hold with a substitute finite group. They cannot determine the order of the Tate–Shafarevich group.

Calculation accompanying §§1–3 of

[`lattice.md`](lattice.md)

Let $`E/\mathbb Q`$ be an elliptic curve, $`M=E(\mathbb Q)`$ and $`A=\mathrm{Ш}(E)`$. Assume $`A`$ finite. We use the principal polarization, local Tate duality, Poitou–Tate duality for finite modules, Brauer reciprocity and $`H^3(\mathbb Q,\overline{\mathbb Q}^{\,*})=0`$. We use modified local cohomology at the real place in the duality sequences. The local degrees one and two used in the cup formulas agree with ordinary cohomology.

There is a canonical perfect pairing between the relaxed torsor group $`J_B`$ and an extension of $`A`$ by $`B/I`$ defined using local points on torsors. The presentation $`Y_B`$ is a presentation of this extension. Realizing its named generators in the extension requires additional choices of local division points. The resulting maps commute with changes of $`B`$ if those choices are fixed once. The resulting **subgroup** of $`A`$ divisible by $`n`$ in $`J_B`$ is independent of all these choices.

## 1. The intrinsic group

Let $`B=\prod_{v\in S} B_v`$ be a finite product of finite continuous quotients of $`E(\mathbb Q_v)`$, with the real quotient factoring through the component group. Write $`\pi_v:E(\mathbb Q_v)\to B_v`$, taking $`B_v=0`$ off $`S`$. Write $`\rho:M\to B`$, $`I=\rho M`$, $`D=B/I`$, and use $`C^\vee=\operatorname{Hom}(C,\mathbb Q/\mathbb Z)`$ for finite groups. A class $`\eta\in H^1(\mathbb Q,E)`$ lies in $`J_B`$ when its local Tate characters factor through $`B_v`$ everywhere, including triviality off $`S`$. By the argument in §2 of

[`torsor-duality.md`](torsor-duality.md)

the localization sequence is $`0\to A\to J_B\xrightarrow{\rm loc}D^\vee\to0`$. For surjectivity, put $`e=\exp A,\ b=\exp B`$. At level $`eb`$ multiplication by $`e`$ from the $`eb`$-Selmer group to the $`b`$-Selmer group lands in global Kummer classes and reduces the local point representatives modulo $`b`$. Thus every element of $`D^\vee`$ annihilates the required Selmer image and lifts by Poitou–Tate. The kernel statement follows directly.

Define $`\mathcal T_B`$ using isomorphism classes of everywhere locally soluble $`E`$-torsors $`X`$, equipped with one point of $`X(\mathbb Q_v)`$ modulo translation by $`\ker\pi_v`$ at each $`v`$. Use addition of torsors and their points. Concretely choose $`R\in X(\overline{\mathbb Q})`$, a local point $`x_v`$ at every place, and write
```math
\alpha=dR\in Z^1(\mathbb Q,E),\qquad Q_v=R-x_v,\qquad
                  dQ_v=\alpha_v .
```
For a torsor, $`dR(g)=gR-R`$ takes values in the acting group. After choosing local embeddings, these pairs $`(\alpha,(Q_v))`$, with componentwise addition, give the group modulo
```math
(dT,(T)_v),\quad T\in E(\overline{\mathbb Q}),\qquad
        (0,(P_v)),\quad P_v\in\ker\pi_v .
```
This also follows by descent from a cocycle and its local trivializations. For the trivial torsor with point $`b_v`$, the coordinate $`Q_v`$ is $`-b_v`$ using $`R=0`$. Thus we have
```math
0\longrightarrow D\xrightarrow{\iota}\mathcal T_B
                       \longrightarrow A\longrightarrow0,\qquad
           \iota(b)=[(0,(-b_v))] .                                \tag{1}
```
In this notation local representatives of $`b`$ are understood. The kernel of the map from $`B`$ is exactly $`I`$ by the rational translations. The intrinsic group and its quotient maps as $`B`$ varies do not require a choice of generators of $`A`$.

## 2. A finite cochain pairing

Use additive notation also for cochains with multiplicative coefficients. Write $`\cup_N`$ for cup product via the Weil pairing $`e_N:E[N]\times E[N]\to\mu_N`$ and inclusion in $`\mathbb G_m`$. Take the local Tate character of $`\eta_v`$ at $`P\in E(\mathbb Q_v)`$ to be $`\operatorname{inv}_v(\delta_N P\cup_N\beta_v)`$, with $`\beta_v`$ above $`\eta_v`$ and $`\delta_N`$ the Kummer map. This fixes the sign convention.

For $`y=[(\alpha,(Q_v))]\in\mathcal T_B`$ and $`\eta\in J_B`$, take any positive integer $`N`$ killing $`\eta`$ and a cocycle $`\beta\in Z^1(\mathbb Q,E[N])`$ above it. Use continuous cochains. Choose
```math
N\widetilde\alpha=\alpha,\qquad
     N\widetilde Q_v=Q_v,\qquad
     U=d\widetilde\alpha,\qquad
     \lambda_v=\widetilde\alpha_v-d\widetilde Q_v.
```
Then $`U\in Z^2(\mathbb Q,E[N])`$, $`\lambda_v\in C^1(\mathbb Q_v,E[N])`$, and $`d\lambda_v=U_v`$. Such lifts exist by divisibility over algebraic closures and the finite image of a continuous global cochain in a discrete module. Choose a global two-cochain $`Z`$ with $`dZ=U\cup_N\beta`$ using the degree-three vanishing above. Define
```math
[y,\eta]_B
          =\sum_v\operatorname{inv}_v
                     \big(\lambda_v\cup_N\beta_v-Z_v\big).
                                                                    \tag{2}
```
The local expressions are two-cocycles by the differential rule for cup products.

**Finiteness of the sum.** Outside finitely many places of bad reduction, places dividing $`N`$, and the archimedean places, we may assume the global cochains factor through unramified finite extensions locally, their values are unramified, and the values of $`Z`$ are units. Enlarge the exceptional set for the finite global images as needed. Use normalized cochains. Then $`\alpha_v`$ vanishes on inertia and $`Q_v`$ is inertia fixed. It admits an inertia-fixed $`N`$-division point, by the finite étale multiplication map on the good model over the strict henselization. Thus the cocycle in (2) factors through a finite unramified extension with values in units. Its invariant is zero by surjectivity of the unit norm from an unramified extension. This works for arbitrary choices of the local points of $`X`$, since at these places only inertia invariance of $`Q_v`$ was used.

## 3. Independence and functoriality

Changing $`Z`$ by a global two-cocycle has zero total effect by Brauer reciprocity. Changing $`\widetilde\alpha`$ by a cochain $`T`$ in $`E[N]`$ permits $`Z`$ to change by $`T\cup_N\beta`$, which cancels locally. Changing a local division point by $`N`$-torsion changes the corresponding expression by a coboundary. If $`(\alpha,Q_v)`$ changes by $`(dT,T)`$, use a global $`N`$-division point of $`T`$ to change both lifts and leave $`\lambda_v,U`$ unchanged. Changing $`Q_v`$ by a rational local $`P_v`$ changes the sum by minus its local Tate character. This is zero for $`P_v\in\ker\pi_v`$. Replacing $`\beta`$ by $`\beta+dP`$ with $`P\in E[N]`$ permits $`Z`$ to change by $`U\cup_N P`$, leaving a local coboundary by $`d\lambda_v=U_v`$.

**Changing the Kummer lift of $`\eta`$.** Choose a positive $`m`$ killing $`[\alpha]\in A`$. By global Kummer exactness we may represent $`\alpha`$ in $`E[m]`$, so $`\widetilde\alpha`$ takes values in $`E[mN]`$, and $`mQ_v`$ is rational locally. Suppose $`\beta=[m]\beta'`$ with $`\beta'\in Z^1(\mathbb Q,E[mN])`$. By $`e_{mN}(iP,Q)=e_N(P,[m]Q)`$ for the inclusion $`i:E[N]\hookrightarrow E[mN]`$, we can take $`Z=\widetilde\alpha\cup_{mN}\beta'`$. Consequently
```math
[y,\eta]_B
    =-\sum_v\operatorname{inv}_v
                 \big(\delta_{mN}(mQ_v)\cup_{mN}\beta'_v\big).        \tag{3}
```
Indeed $`mN\widetilde Q_v=mQ_v`$, so its Kummer cocycle is $`d\widetilde Q_v`$. In particular a difference of global Kummer lifts of $`\eta`$ is, up to a coboundary, $`\delta_N P`$ for $`P\in M`$. It has this form with $`\beta'=\delta_{mN}P`$, and (3) is zero place by place by local Kummer self-orthogonality. This proves independence. The argument applies to the difference of two evaluations because all cochains in (2) can be added in either variable with the other one fixed.

**Changing $`N`$.** For $`N'=kN`$ use the inclusion of $`\beta`$ in $`E[N']`$, and further divide $`\widetilde\alpha,\widetilde Q_v`$ by $`k`$. The new $`U,\lambda_v`$ multiply by $`k`$ to the old ones. Compatibility of the Weil pairings in the first variable with the inclusion in the second preserves the cup products, so one may keep $`Z`$. Passing to a common multiple proves independence and gives bilinearity for all classes.

**Local embeddings.** Here is an explicit check also for the change of one embedding by a global Galois element $`\tau`$. On homogeneous cochains let $`\tau^*`$ translate all arguments on the right by $`\tau`$. Use the degree-minus-one operator
```math
(Kc)(g_0,\ldots,g_{r-1})
    =\sum_{i=0}^{r-1}(-1)^i
       c(g_0,\ldots,g_i,g_i\tau,\ldots,g_{r-1}\tau)
```
on a cochain of degree $`r`$. Deleting successive arguments gives $`dK+Kd=\tau^*-1`$, and splitting the tuple in the cup product gives
```math
K(a\cup b)=Ka\cup \tau^*b+(-1)^{\deg a}a\cup Kb .
```
For a one-cocycle $`K\alpha=\alpha(\tau)`$ in inhomogeneous notation. With the old embedding used to write the transformed data, $`Q_v`$ changes by $`K\alpha`$, since the geometric point $`R`$ changes by $`\tau R-R`$. Use $`\widetilde Q_v+K\widetilde\alpha`$ as the new lift. Then the local factors become $`\lambda_v+KU,\ \beta_v+dK\beta`$, and $`Z_v`$ changes by $`dKZ+KU\cup_N\tau^*\beta+U\cup_N K\beta`$, with restrictions implicit. The net change in the local two-cocycle is
$`-d(\lambda_v\cup_N K\beta)-dKZ`$. Thus (2) is independent at each place.

If $`B'\twoheadrightarrow B`$ is given by weakening the local quotients, then $`\mathcal T_{B'}\to\mathcal T_B`$ is adjoint under (2) to $`J_B\hookrightarrow J_{B'}`$. In fact the same cochains compute both evaluations.

## 4. Perfection and the Cassels–Tate convention

For $`y=\iota(b)`$ use $`\alpha=0,\ Q_v=-b_v`$ to get
```math
[\iota(b),\eta]_B=(\operatorname{loc}\eta)(b).
```
For $`\eta\in A`$, (2) is independent of all the $`Q_v`$ and gives the cohomological Cassels–Tate pairing $`\operatorname{CT}([\alpha],\eta)`$. Our convention is to apply the $`N`$-division obstruction to the **first** variable, pair with the Kummer lift of the second, and take the local primitive minus the global primitive. Reversing the convention for the Tate character requires the corresponding sign change in this pairing.

We verify perfection of this cochain formula directly. Fix $`N`$ killing $`A`$ and suppose $`[\alpha]\in A`$ pairs trivially with all $`\eta\in A`$. Then (2) vanishes for every $`\beta\in\operatorname{Sel}_N(E)`$. In particular this holds on the subgroup $`\mathrm{Ш}^1(E[N])`$ of classes locally zero in $`H^1(E[N])`$. The obstruction $`U`$ defines a class in $`\mathrm{Ш}^2(E[N])`$ since $`d\lambda_v=U_v`$. On $`\mathrm{Ш}^1(E[N])`$ formula (2) is the finite Poitou–Tate pairing of this obstruction, up to sign. Indeed writing $`\beta_v=dP_v`$ replaces the local primitive $`\lambda_v\cup_N\beta_v`$ by $`U_v\cup_N P_v`$ modulo a coboundary, which is the local trivialization formula for this pairing. Its perfection implies $`[U]=0`$. Subtract a global $`E[N]`$-valued one-cochain from $`\widetilde\alpha`$ to make it a cocycle and take $`Z=0`$.

Now $`\lambda_v`$ is a cocycle mapping to $`[\widetilde\alpha_v]\in H^1(\mathbb Q_v,E)[N]`$. Vanishing on $`\operatorname{Sel}_N(E)`$ means that this tuple annihilates the Selmer group. The cup pairing of degree-one classes via the alternating Weil pairing is symmetric on cohomology, so this agrees with the local Tate order of the arguments. The Poitou–Tate segment used in §1 then supplies a global $`\zeta\in H^1(\mathbb Q,E)[N]`$ with these localizations. Hence $`[\widetilde\alpha]-\zeta\in A`$ and its $`N`$-multiple is $`[\alpha]`$. This forces $`[\alpha]=0`$. Finiteness gives perfection on $`A`$. For the classical duality theorem and the polarization convention see also lines 50605–50630 of

[sha-finite / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex)

By (1) and the localization sequence, (2) now induces a canonical isomorphism of extensions
```math
\begin{array}{ccccccccc}
 0&\to&A&\to&J_B&\to&D^\vee&\to&0\\
  &&\downarrow&&\downarrow&&\Vert\\
 0&\to&A^\vee&\to&\mathcal T_B^\vee&\to&D^\vee&\to&0,
 \end{array}                                                      \tag{4}
```
where the left arrow is $`\eta\mapsto\operatorname{CT}(-,\eta)`$ and the middle arrow is $`\eta\mapsto[-,\eta]_B`$.

## 5. The presentation and its choices

Use the cyclic generators $`a_i\in A`$ of orders $`m_i`$, the lifts $`c_i\in\operatorname{Sel}_{m_i}`$, and the rational local representatives $`P_{iv}`$ of the lattice note. Thus $`b_i`$ is the image of $`(P_{iv})_v`$ in $`B`$. Choose once a cocycle $`\alpha_i\in Z^1(\mathbb Q,E[m_i])`$ representing $`c_i`$, and for all $`v`$ choose
```math
m_iQ_{iv}=P_{iv},\qquad dQ_{iv}=\alpha_{i,v}.
```
One obtains the second condition from any division point by adding a point in $`E[m_i]`$, since the local Kummer classes agree. The remaining ambiguity is $`E(\mathbb Q_v)[m_i]`$. Put $`y_i=[(\alpha_i,(Q_{iv}))]`$. Then $`m_i y_i=\iota(-b_i)`$. It follows immediately from (1) that
```math
Y_B\xrightarrow{\ \sim\ }\mathcal T_B,\qquad
        [(z,b)]\longmapsto\sum_i z_i y_i+\iota(b).                 \tag{5}
```
Indeed the relations in the presentation are respected, and the induced maps on $`D`$ and $`A`$ are the identity. In particular (4) gives $`J_B\simeq Y_B^\vee`$ as extensions, compatibly at every chosen level.

The choices of division points matter for this particular isomorphism. Adding rational local $`m_i`$-torsion $`T_{iv}`$ to $`Q_{iv}`$ changes $`y_i`$ by $`-\iota((\pi_v T_{iv})_v)`$. This can be nonzero in $`D[m_i]`$. For example fix $`\ell\mid m_i`$ prime and take reductions at many good primes $`p\nmid m_i`$ split completely in $`\mathbb Q(E[\ell])`$, available by Chebotarev. The local $`\ell`$-torsion injects under reduction and has dimension two per prime. The dimension of $`I[\ell]`$ is at most the number of generators of $`M`$, so some such tuple survives in $`D`$.

Changing the cocycle by $`dT`$ and the division points by the same global $`T\in E[m_i]`$ has no effect. If a local representative changes by $`m_iP'_v`$, one can change $`Q_{iv}`$ by $`P'_v`$, giving exactly the shear in the lattice presentation. For a change of the Selmer lift by a global Kummer class of $`P`$, change $`\alpha_i`$ by $`d(P/m_i)`$, $`Q_{iv}`$ by the same global division point and $`P_{iv}`$ by $`P`$. This has no effect in $`\mathcal T_B`$. In general the isomorphisms of two fixed extensions inducing given maps on the ends, when they exist, differ by a homomorphism $`A\to D`$ in (5). The intrinsic pairing requires none of these generator choices.

## 6. Which classes are divisible

Given $`n\ge1`$, define
```math
s_n:A[n]\longrightarrow D/nD,\qquad
     \partial_n:D^\vee[n]\longrightarrow A/nA .
```
For $`s_n`$ lift to $`\operatorname{Sel}_n`$, take local Kummer representatives modulo $`n`$, and project to $`D/nD`$. The global Kummer ambiguity maps to zero. For $`\partial_n`$ lift $`\chi`$ to $`\eta\in J_B`$ and take $`n\eta\bmod nA`$. From (5), or directly by the calculation of $`m_i y_i`$ at level $`n`$, a lift $`y`$ of $`a\in A[n]`$ has $`ny=-\iota(s_n(a))`$ modulo $`n\iota(D)`$. Thus
```math
\boxed{\operatorname{CT}(a,n\eta)=-\chi(s_n(a)).}      \tag{6}
```
For the cyclic generators of the presentation write $`g_i=(n,m_i)`$. Equation (6) says exactly
```math
(m_i/g_i)\operatorname{CT}(a_i,n\eta)
                         =-(n/g_i)\chi(b_i).
```
This follows as well by pairing $`m_i y_i=-\iota(b_i)`$ with $`(n/g_i)\eta`$. It identifies the extension class even when neither short exact sequence in (4) splits.

Since the pairing of $`A[n]`$ with $`A/nA`$ is perfect, (6) gives the subgroup identity
```math
\boxed{\displaystyle
       A\cap nJ_B=(\ker s_n)^{\perp_{\operatorname{CT}}}
                =(\pi_n K_n(B))^{\perp_{\operatorname{CT}}},}        \tag{7}
```
where $`K_n(B)=\ker(\operatorname{Sel}_n\to B/nB)`$, $`\pi_n`$ is the projection to $`A[n]`$, and the annihilator is in the second variable of $`A`$. Indeed $`\partial_n`$ is the negative dual of $`s_n`$ and has image $`(A\cap nJ_B)/nA`$. If a local representative vanishes in $`D/nD`$, subtraction of one global Kummer class makes it zero in $`B/nB`$, giving $`\ker s_n=\pi_n K_n(B)`$. This refines the order formula in §1 of

[`divisibility.md`](divisibility.md)

One can also count by order inside a single localization fiber. For $`\chi\in D^\vee[n]`$ and $`k\ge1`$,
```math
\#\{\eta\in J_B:\operatorname{loc}\eta=\chi,\ kn\eta=0\}
      =|A[kn]|\,\mathbf1_{\chi(s_n(A[n]\cap kA))=0}.                \tag{8}
```
In fact the possible $`n\eta`$ run through the coset of $`nA`$ determined by $`\partial_n\chi`$. It meets $`A[k]`$ exactly when its representative lies in $`A[k]+nA`$, whose annihilator in the first variable is $`kA\cap A[n]`$. This gives the indicator by (6). Any solution can be translated by exactly the group $`A[kn]`$ to yield all solutions.

## 7. The Euclidean dual of the projected lattice

For the local product $`B_S`$ in the lattice note let $`W_S=\mathbb Z^k\oplus F_S`$ and $`U_S\subset W_S`$ be its projected lattice. Write a star for Euclidean dual lattices and let $`\pi:F_S\to B_S`$ be the presentation map. Equations (4)–(5) label
```math
U_S^*/W_S^*\simeq J_{B_S}
```
explicitly. A representative $`\xi_\eta`$ of the coset indexed by $`\eta`$ is any real linear lift, modulo integer-valued linear forms on $`W_S`$, of the character
```math
(z,x)\longmapsto\sum_i z_i[y_i,\eta]_{B_S}
                              +(\operatorname{loc}\eta)(\pi x).
```
The relation $`m_i[y_i,\eta]=-(\operatorname{loc}\eta)(b_i)`$ is essential. For $`t>0`$ and $`a=\operatorname{rank}W_S`$, ordinary Poisson summation gives
```math
\sum_{w\in U_S}\exp(-\pi t\|w\|^2)
     =\frac{\prod_{p\in S}p}{|J_{B_S}|\,t^{a/2}}
         \sum_{\eta\in J_{B_S}}
             \sum_{z\in W_S^*+\xi_\eta}\exp(-\pi\|z\|^2/t).
```
Here the real component contributes unit covolume. For fixed localization $`\chi`$, the tuples $`([y_i,\eta])_i`$ run once through all solutions of $`m_i x_i=-\chi(b_i)`$ as $`\eta`$ varies over that fiber. Indeed translating by $`A`$ acts by the full character group of $`\bigoplus_i\langle a_i\rangle`$ by (4). Thus summing a function only of the localization still loses all differences within a fiber. The Euclidean dual now sees individual torsor characters, but Poisson summation retains the unknown order in its prefactor. No comparison to the analytic leading coefficient follows from this identity alone.

## Checks

I tested (6)–(8) by enumerating dual presentations with $`A=(\mathbb Z/m)^2`$ carrying the alternating determinant pairing divided by $`m`$, and $`D=\mathbb Z/L`$. I used $`m=2,3,4,6`$, $`L=4,6,8,12`$, the relation vectors $`(1,2),(2,3),(2,4),(0,0)`$, $`1\le n\le12`$ and $`1\le k\le8`$. All 365,416 pairing comparisons, 768 subgroup comparisons and 15,616 fiber counts agreed. These finite tests check the group identities. They do not verify the cohomological inputs.
