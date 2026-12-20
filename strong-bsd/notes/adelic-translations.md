# Adelic translations and the phase of the finite Selmer transform

> [Check of the finite pairing](adelic-translations-audit.md). Unitarity fixes the size of the finite Fourier matrix. Its realization by analytic continuation of the global series remains open.

Let $`E/\mathbb Q`$ be an elliptic curve and $`m\ge2`$. Write $`S_n=\operatorname{Sel}_n(E)`$, $`A=\mathrm{Ш}(E/\mathbb Q)`$, and use the finite group
```math
Q_m=S_m/[m]S_{m^2}\simeq A[m]/mA[m^2].                          \tag{1}
```
Here $`[m]`$ sends $`E[m^2]`$ to $`E[m]`$. The isomorphism follows from Kummer exactness since $`[m]\delta_{m^2}R=\delta_m R`$. No finiteness of $`A`$ is needed. When $`mA=0`$, $`Q_m=A`$.

**Result.** There is a perfect alternating pairing $`P_m`$ on $`Q_m`$, with sign specified below. Let $`B=B_E`$ be the image bound from §10 of [`reflection-boundary.md`](reflection-boundary.md). Put
```math
G=Q_m/Q_m[B],\qquad b(x,y)=P_m(Bx,y)\in\mathbb Q/\mathbb Z.      \tag{2}
```
The induced pairing is perfect alternating. For $`x,y\in G`$, we construct a locally soluble genus-one curve $`X`$ representing $`Bx`$ in (1), a Brauer class $`\mathcal B`$ on $`X`$ and a locally soluble degree-$`m`$ model $`(Z,D)`$ representing $`y`$. For **all** $`P_v\in X(\mathbb Q_v)`$, $`Q_v\in Z(\mathbb Q_v)`$, one has
```math
\boxed{\quad b(x,y)=\sum_v\operatorname{inv}_v
 \left[\mathcal B(P_v+D-m[Q_v])-\mathcal B(P_v)\right].\quad}       \tag{3}
```
The action on $`P_v`$ uses $`D-m[Q_v]\in\operatorname{Pic}^0(Z)=E`$. The summands can be concentrated on a common set of split primes, one per symplectic pair of invariant factors of $`G`$, with the exact oriented Fourier factor at each prime. In degree two the translation is the composition of two pencil involutions. A fixed rational translation always yields zero in (3).

Sections 1–3 give the cohomological construction, including the obstruction at even levels. Sections 4–6 identify the geometric translations and the finite transform. This determines the phase. The global analytic normalization is still open.

## 1. Orientation and the theta obstruction

Write $`H^j(k,M)`$ for Galois cohomology over a field $`k`$ here of characteristic zero. If $`o`$ is a geometric origin on an $`E`$-torsor, use the class of $`\sigma o-o`$. Write $`\delta_n R`$ for the class of $`\sigma W-W`$ with $`nW=R`$. A geometric divisor class of degree $`n`$ on a torsor is identified over a chosen origin with the sum of its points relative to that origin, counted with multiplicities.

Set $`L_n=\mathcal O_E(n[0])`$. Use the theta group
```math
1\longrightarrow\mathbf G_m\longrightarrow\mathcal G_n
   \longrightarrow E[n]\longrightarrow 0.
```
A lift of $`U`$ is an isomorphism $`\phi:L_n\to t_U^*L_n`$, viewed as a map of total spaces over $`z\mapsto z+U`$. Multiply by composition, the right factor acting first. Thus the product of $`(U,\phi)`$ and $`(V,\psi)`$ has line map $`t_V^*\phi\circ\psi`$. Define $`e_n(U,V)`$ by the commutator of these lifts in the order $`UVU^{-1}V^{-1}`$.

Here is a check of the Weil pairing convention. On $`\mathbb C/(\mathbb Z+\tau\mathbb Z)`$ use the odd theta function with simple zero at $`0`$, raised to the $`n`$-th power. The factors of automorphy for $`1,\tau`$ are $`(-1)^n`$ and $`(-1)^n\exp(-\pi i n(2z+\tau))`$. A lift of $`U=(a+b\tau)/n`$ has multiplier $`\exp(-2\pi i b z)`$. For $`V=(c+d\tau)/n`$ the commutator is $`\exp(2\pi i(ad-bc)/n)`$. In particular $`e_n`$ is perfect alternating and, for $`i:E[m]\hookrightarrow E[m^2]`$,
```math
e_{m^2}(iU,V)=e_m(U,[m]V).                                       \tag{4}
```
The same formula holds for any ratio of levels. These identities between algebraic pairings can be checked over $`\mathbb C`$. Fix compatible primitive roots $`\zeta_n=\exp(2\pi i/n)`$ by an embedding into $`\mathbb C`$, and write $`\lambda_n(\zeta_n^j)=j/n\bmod1`$.

For $`c\in Z^1(k,E[n])`$, choose lifts $`g_\sigma`$ in the theta group and put
```math
q_n(c)=[g_\sigma\,{}^\sigma g_\tau\,g_{\sigma\tau}^{-1}]
       \in\operatorname{Br}(k).
```
This measures the obstruction to descending $`L_n`$ to the twist by $`c`$. The descent action on its total space would be $`g_\sigma\circ\sigma`$, and a scalar adjustment makes this an action precisely when $`q_n(c)=0`$. On the twist the geometric origin is a contact point of the degree-$`n`$ class, meaning $`n[o]\sim D`$. The set of all such points has class $`c`$. A class in the Kummer image has a split underlying torsor, where the invariant line bundle class descends using the rational origin. In particular $`q_n(\delta_n R)=0`$. A Selmer class has zero obstruction at every place and hence globally by Brauer reciprocity.

Use $`\cup_n`$ for cup product followed by $`e_n`$, with cochain convention $`c_\sigma\cup_n d_\tau=e_n(c_\sigma,{}^\sigma d_\tau)`$ in degree one. Then
```math
q_n(c+d)-q_n(c)-q_n(d)=c\cup_n d.                                \tag{5}
```
Indeed multiplying the two chosen lifts introduces the commutator for $`d\cup_n c`$, equal in cohomology to $`c\cup_n d`$ by graded commutativity and alternation of $`e_n`$.

We need a splitting $`s:E[m]\to \mathcal G_{m^2}`$ over $`i`$. The divisor $`[m]^*[0]`$ has degree $`m^2`$ and sum zero, by summing the group $`(\mathbb Z/m)^2`$. Thus $`[m]^*L_1\simeq L_{m^2}`$ over $`\mathbb Q`$. The deck translations by $`E[m]`$ act on the pullback bundle with the identity on the fiber downstairs. This gives the splitting, independent of the isomorphism since changing it multiplies by a scalar. In particular $`q_{m^2}(i_*\rho)=0`$ for every $`\rho\in H^1(k,E[m])`$.

## 2. A finite descent pairing, including nonliftable inputs

We give the cochain argument to keep the signs and the degree-two case explicit. Use additive notation for multiplicative-valued cochains except in theta group products. Use continuous cochains, modified cohomology at the real place in Poitou–Tate, and the usual Brauer invariant $`\operatorname{inv}_v`$. The local Kummer subgroup $`L_{n,v}=\delta_n E(\mathbb Q_v)`$ is its own annihilator for the invariant of $`\cup_n`$, by local Tate duality. We use finite Poitou–Tate in the form
```math
H^1(\mathbb Q,E[n])\longrightarrow
 \bigoplus_v H^1(\mathbb Q_v,E[n])/L_{n,v}
 \longrightarrow S_n^\vee,                                        \tag{6}
```
exact in the middle, where $`M^\vee=\operatorname{Hom}(M,\mathbb Q/\mathbb Z)`$. The second map sums the local pairings with Selmer classes. See also §2 of [`torsor-duality.md`](torsor-duality.md).

Take cocycles $`\alpha,\eta`$ representing elements of $`S_m`$. Choose a global 1-cochain $`z`$ in $`E[m^2]`$ lifting $`\alpha`$, and write $`dz=iD_2`$. Locally choose a cocycle $`z_v^0`$ representing a class in $`L_{m^2,v}`$ with $`[m]z_v^0=\alpha_v`$ as cocycles. This is possible by Kummer compatibility and adjusting by a coboundary. Write $`z_v-z_v^0=i\rho_v`$, so $`d\rho_v=D_{2,v}`$. At almost all primes the choices can be unramified since Kummer equals unramified there.

Choose a global 2-cochain $`\epsilon`$ in $`\overline{\mathbb Q}^{\,*}`$ with $`d\epsilon=-\eta\cup_m D_2`$. This uses the classical vanishing $`H^3(\mathbb Q,\overline{\mathbb Q}^{\,*})=0`$. Set
```math
P_m(\alpha,\eta)=
   \sum_v\operatorname{inv}_v[\,\eta_v\cup_m\rho_v-\epsilon_v\,].    \tag{7}
```
The displayed local cochains are closed. Almost all are unramified with unit values and hence have zero invariant. Indeed the global cochains factor through finite extensions with finitely many values, and the choices at good places can be made unramified as above.

Here are the choice checks.

* Changing $`\epsilon`$ adds a global Brauer class and so contributes zero in the sum. Changes of $`z_v^0`$ alter $`\rho_v`$ by a Kummer class, since its inclusion has zero image in $`H^1(\mathbb Q_v,E)`$.
* Replacing $`z`$ by $`z+i t`$ adds $`dt`$ to $`D_2`$, $`t_v`$ to $`\rho_v`$, and we can add $`\eta\cup_m t`$ to $`\epsilon`$. Changing $`\alpha`$ by a coboundary allows the same lifted coboundary to be added globally and locally. The same argument applies to adding $`[m]S_{m^2}`$ to $`\alpha`$ by using a global Selmer cocycle at level $`m^2`$.
* Replacing $`\eta`$ by $`\eta+dw`$ allows $`\epsilon`$ to be changed by $`-w\cup_m D_2`$. The local change is $`d(w\cup_m\rho_v)`$.

These choices also show bilinearity. To prove alternation, lift each $`z_\sigma`$ to $`h_\sigma\in\mathcal G_{m^2}`$ and define a scalar cochain $`\Delta`$ by
```math
h_\sigma\,{}^\sigma h_\tau
 =\Delta_{\sigma,\tau}\,s(D_{2,\sigma,\tau})\,h_{\sigma\tau}.
```
Associativity and (4) give $`d\Delta=-\alpha\cup_m D_2`$. Indeed moving $`h_\sigma`$ past $`s({}^{\sigma}D_{2,\tau,\upsilon})`$ contributes $`e_m(\alpha_\sigma,{}^\sigma D_{2,\tau,\upsilon})`$ on the right-associated side. Locally we may replace $`h_\sigma`$, up to a scalar, by $`s(\rho_{v,\sigma})h^0_{v,\sigma}`$, where $`h^0_v`$ is a genuine theta group cocycle lifting $`z_v^0`$. It exists since $`q_{m^2}(z_v^0)=0`$. Multiplying these expressions gives
$`\Delta_v=\alpha_v\cup_m\rho_v`$ up to a scalar coboundary. Taking $`\epsilon=\Delta`$ in (7) proves $`P_m(\alpha,\alpha)=0`$ without dividing by two. The pairing therefore factors through (1) in both arguments.

For perfection, put $`\mathrm{Ш}^j(M)=\ker(H^j(\mathbb Q,M)\to\prod_v H^j(\mathbb Q_v,M))`$. Suppose $`\alpha`$ pairs to zero with $`S_m`$. First take $`\eta\in\mathrm{Ш}^1(E[m])`$. Writing $`\eta_v=dw_v`$, (7) becomes
```math
-\sum_v\operatorname{inv}_v[\,\epsilon_v+w_v\cup_m D_{2,v}\,].
```
Up to the sign convention for the cone of localization, this is the Poitou–Tate pairing of $`\eta`$ with $`[D_2]\in\mathrm{Ш}^2(E[m])`$. Explicitly the compactly supported lift of $`\eta`$ is $`(\eta,(w_v))`$ in the convention $`d(a,b)=(da,\operatorname{loc}a-db)`$. Its product with $`D_2`$ is $`(\eta\cup_m D_2,(w_v\cup_m D_{2,v}))`$. Adding the differential of $`(\epsilon,0)`$ gives the displayed local cocycles, whose sum of invariants computes the compact support trace up to that common sign. Poitou–Tate perfection and (4) therefore imply $`[D_2]=0`$.

Now $`z`$ may be taken to be a global cocycle, so the $`\rho_v`$ are cocycles and $`\epsilon=0`$ is permitted. By the hypothesis and (6) at level $`m`$, their classes modulo Kummer come from one $`\gamma\in H^1(\mathbb Q,E[m])`$. Then $`z-i_*\gamma`$ belongs to $`S_{m^2}`$, proving that $`\alpha`$ is zero in (1). This proves perfection by finiteness of $`Q_m`$.

In particular, whenever $`\alpha=[m]z`$ admits a global cocycle lift, the formula reduces to
```math
P_m(\alpha,\eta)=\sum_v\operatorname{inv}_v(\eta_v\cup_m\rho_v),
 \qquad i_*\rho_v\equiv z_v\pmod{L_{m^2,v}}.                      \tag{8}
```
Here $`\rho_v`$ can be any class satisfying the congruence, since its class modulo $`L_{m,v}`$ is uniquely determined by the image of $`z_v`$ in $`H^1(\mathbb Q_v,E)`$. Conversely the test against $`\mathrm{Ш}^1(E[m])`$ above shows that vanishing on this subgroup is exactly the condition for such a lift.

## 3. Finding the lift at prescribed split primes

The argument up to (8) used no image bound. For the next step it suffices to have an integer $`B\ge1`$ such that, on $`J=\ker(G_{\mathbb Q}\to\operatorname{Aut}E[m])`$, the joint evaluation of $`S_m`$ contains
```math
B\operatorname{Hom}(S_m,E[m]).                       \tag{9}
```
Evaluation here sends $`\sigma\in J`$ to $`(\xi\mapsto\xi(\sigma))`$, independent of representatives. Section 10 of [`reflection-boundary.md`](reflection-boundary.md) proves (9) simultaneously in $`m`$ with $`B=B_E`$, including CM using the rational Galois action. If $`m=2`$ and the mod-two image is $`S_3`$, take $`B=1`$. Indeed the normal subgroup of order three has no invariants on $`E[2]`$ and has vanishing positive cohomology there, giving $`H^1(S_3,E[2])=0`$. Thus the evaluations have zero common kernel by inflation-restriction. Their image is stable under the span of $`\mathrm{GL}_2(\mathbb F_2)`$, the full matrix algebra by the two elementary transvections and their products. Applying the matrix units to the two coordinate projections proves surjectivity.

Perfection of $`P_m`$ shows that the radical of $`P_m(Bx,y)`$ on $`Q_m`$ in either variable is exactly $`Q_m[B]`$. This proves the assertion about (2). For $`x\in G`$, $`Bx`$ will always mean the well-defined element of $`Q_m`$ obtained by multiplying a lift by $`B`$.

Choose an isometry of finite paired groups
```math
G\xrightarrow{\ (v_j)_j\ }\prod_{j=1}^k E[a_j],\qquad
      b(x,y)=\sum_j\lambda_{a_j}e_{a_j}(v_j(x),v_j(y)),
             \qquad 1<a_j\mid m.                                  \tag{10}
```
To see existence, take an element of maximal order $`a`$ and pair it with one giving $`1/a`$ by perfection. Their subgroup is a nondegenerate hyperbolic pair, split off by orthogonal projection. Induct on the order of the complement and use the orientation in §1. This also covers $`G=0`$ with the empty product.

View $`v_j`$ as a map on $`S_m`$ by projection. It factors through $`B S_m`$ by $`B\xi\mapsto v_j(\xi)`$ since the kernel of multiplication by $`B`$ maps to zero in $`G`$. Extend this last map to $`S_m`$ with values in $`E[m]`$, using finite character extension in each coordinate of $`(\mathbb Z/m)^2`$. Hence $`v_j`$ belongs to (9). By Chebotarev in the joint finite extension of the division field and the chosen cocycles, choose distinct good primes $`p_j\nmid m`$ split on $`E[m]`$, outside any fixed finite set, and embeddings into $`\overline{\mathbb Q}_{p_j}`$ so that
```math
\xi(\operatorname{Fr}_{p_j})=v_j(\xi)
                    \qquad(\xi\in S_m).                           \tag{11}
```
Use arithmetic Frobenius and a choice of place realizing the chosen representative of its conjugacy class. In particular $`\mu_m\subset\mathbb Q_{p_j}`$ and the embeddings fix the local meaning of the roots in §1. All local Selmer classes at these primes are unramified.

Fix $`x\in G`$. At $`p=p_j`$ use the tame character $`\chi_p`$ with
$`\sigma(p^{1/m})/p^{1/m}=\zeta_m^{\chi_p(\sigma)}`$. Choose $`R_j\in E[m]`$ with
```math
[m/a_j]R_j=-v_j(x),\qquad \rho_{p_j}=\chi_{p_j}R_j.         \tag{12}
```
Set $`\rho_v=0`$ elsewhere. For an unramified class $`u`$ in $`E[m]`$ at this split prime,
```math
\operatorname{inv}_p(u\cup_m(\chi_p R))
             =\lambda_m e_m(u(\operatorname{Fr}_p),R).
```
Indeed the cup is the unramified character $`\sigma\mapsto\lambda_m e_m(u(\sigma),R)`$ paired with the Kummer class of $`p`$. The invariant of the cyclic algebra with that character first and uniformizer second is its value on arithmetic Frobenius. This specifies the reciprocity convention. Alternation and the change of level (4) give
```math
\operatorname{inv}_{p_j}(\eta_{p_j}\cup_m\rho_{p_j})
    =\lambda_{a_j}e_{a_j}(v_j(x),v_j(\eta))
                   \qquad(\eta\in S_m).                           \tag{13}
```
In particular the minus sign in (12) accounts for testing the second argument against the first. The freedom in $`R_j`$ does not affect (13).

The resulting functional on $`S_m`$ is $`b(x,\cdot)`$, so it vanishes on $`[m]S_{m^2}`$. By (4) the tuple $`i_*\rho_v`$ annihilates $`S_{m^2}`$. Apply (6) at level $`m^2`$ to obtain
```math
z\in H^1(\mathbb Q,E[m^2]),\qquad
       z_v\equiv i_*\rho_v\pmod{L_{m^2,v}} \quad\text{for every }v.
```
Then $`[m]z\in S_m`$, and (8), (13) and perfection imply that $`[m]z`$ represents $`Bx`$ in $`Q_m`$. One may add an element of $`S_{m^2}`$ to $`z`$ to obtain any prescribed representative of $`Bx`$ in $`S_m`$.

There is a further point about descent of this auxiliary class. By (4), (5) and the splitting of §1,
```math
q_{m^2}(z_v)=([m]z_v)\cup_m\rho_v.               \tag{14}
```
Indeed the two summands $`i_*\rho_v`$ and $`z_v-i_*\rho_v`$ have zero individual obstruction. At $`p_j`$, $`v_j([m]z)=B v_j(x)`$, so (13) shows the invariant in (14) vanishes **separately** there. Everywhere else $`\rho_v=0`$. Thus $`q_{m^2}(z)=0`$ by injectivity of global Brauer localization. The auxiliary genus-one curve associated to $`z`$ has a genuine degree-$`m^2`$ line bundle realizing its contact class, even though it need not have points everywhere locally.

For $`x\ne0`$, some test class gives a nonzero value in (13) after summation. Consequently the residues $`\rho_v\bmod L_{m,v}`$ cannot themselves come from $`H^1(\mathbb Q,E[m])`$ by (6). At least one corresponding local Weil–Châtelet class of $`z`$ is nonzero. The passage from $`m`$ to $`m^2`$ in this construction is essential.

## 4. The identity on the product of two curves

Let $`Y`$ and $`X`$ be the twists of $`E`$ by $`z`$ and $`\alpha=[m]z`$. Twisting multiplication by $`m`$ gives a finite étale map
```math
\pi:Y\longrightarrow X,\qquad \pi(U+W)=\pi(U)+mW.
```
It is an $`E[m]`$-torsor over $`X`$. Put
```math
\lambda=[\pi]\in H^1_{\mathrm{\acute et}}(X,E[m]),\qquad
 \mathcal B=q_m(\lambda)\in\operatorname{Br}(X).
```
Here $`q_m`$ is the connecting obstruction of the same central theta extension on the étale site. One may use the cohomological Brauer group. The class also comes from a projective bundle by the theta action on sections, using the action on sections induced by the total-space maps so that a central scalar acts by itself. The commutator calculation (5) holds with étale cup products by the same multiplication of local lifts on a trivializing cover.

For $`P\in X(k)`$, the class $`\lambda(P)`$ is the torsor of inverse images of $`P`$. Its image in $`H^1(k,E)`$ is $`[Y]_k`$ because the fiber embeds equivariantly in $`Y`$. Also
```math
\lambda(P+T)=\lambda(P)+\delta_m T\qquad(T\in E(k)).                \tag{15}
```
Indeed adding an $`m`$-division point of $`T`$ translates one fiber to the other. In particular $`\lambda(P_v)\equiv\rho_v\bmod L_{m,v}`$ since these have the same Weil–Châtelet image. By (5),
```math
\operatorname{inv}_v\{\mathcal B(P_v+T)-\mathcal B(P_v)\}
      =\operatorname{inv}_v(\delta_m T\cup_m \rho_v).               \tag{16}
```

Take $`\eta\in S_m`$ representing $`y\in G`$. Let $`Z`$ be its locally soluble twist with degree-$`m`$ line bundle $`D`$ as in §1. Put
```math
t:Z\to E,\quad Q\longmapsto D-m[Q],\qquad
 f:X\times Z\to X,\quad(P,Q)\longmapsto P+t(Q).
```
The pullback by $`t`$ of the multiplication-by-$`m`$ torsor over $`E`$ is the constant-base-change torsor of contact points of $`D`$. More precisely a contact point $`o`$ gives the preimage $`o-Q`$ of $`D-m[Q]`$, and this identification is equivariant and defined over $`\mathbb Q`$. Thus $`\delta_m t(Q_v)=\eta_v`$ at every local point. On $`X\times Z`$, denoting the first projection by $`p_X`$, the same addition as in (15) gives
```math
f^*\lambda=p_X^*\lambda+\eta,\qquad
 \boxed{\quad f^*\mathcal B-p_X^*\mathcal B
                =p_X^*(\lambda\cup_m\eta).\quad}                   \tag{17}
```
Classes from the ground field in this formula are pulled back along the structure maps. The second identity follows from (5) and $`q_m(\eta)=0`$. It is an equality of Brauer classes on the product. The class on the right is pulled back from $`X`$ alone.

Evaluating (17) and summing the invariants gives (3) by (8). Each term is (13) at the chosen primes and zero elsewhere. All adelic inputs are allowed since $`X,Z`$ are proper and everywhere locally soluble. For $`T\in E(\mathbb Q)`$ fixed instead, (16) sums to zero because $`\delta_m T`$ maps to zero in (1). More generally (16) summed over arbitrary adelic translations factors through $`E(\mathbb A_\mathbb Q)/mE(\mathbb A_\mathbb Q)`$ and annihilates the diagonal rational subgroup.

Formula (17) and the calculation with (8) work for any $`\alpha\in S_m`$ admitting a global cocycle lift $`z`$, without (9) and without the descent of a line bundle on $`Y`$. In this version the phase is $`P_m(\alpha,\eta)`$ and its local summands may have other supports. All of $`Q_m`$ is available in this way if $`\mathrm{Ш}^1(E[m])=0`$. The sharper prescription (11)–(14) gives one fixed collection of split primes and a descended bundle on each $`Y`$.

## 5. Incidence and the role of degree two

For $`2[X]=0`$ choose a rational line bundle $`D_1`$ of degree two on $`X`$. Indeed $`\operatorname{Pic}^2(X)`$ has class $`2[X]`$ and a rational divisor class descends since $`X`$ has points at every completion. For $`Q`$ on $`Z`$ put $`D_2(Q)=D_1+t(Q)`$ in $`\operatorname{Pic}^2(X)`$. The involutions of the two pencils are
```math
P\longmapsto D_1-[P],\qquad P'\longmapsto D_2(Q)-[P'],
```
using $`X\simeq\operatorname{Pic}^1(X)`$. Their composition in this order is $`f(P,Q)`$. In particular this applies to every $`m=2`$ model here. For each local $`Q_v`$ with $`t(Q_v)\ne0`$, these are distinct base-point-free pencils. Their product embeds $`X`$ as a smooth $`(2,2)`$ curve. Over the algebraic closure no two distinct points have both images equal, and a common ramification point would give $`D_1\sim2[P]\sim D_2(Q_v)`$. Thus the proper map separates points and tangent directions. The normalized point transformations of (7)–(8) in [`incidence-braid.md`](incidence-braid.md) give this same composition away from branch points. The algebraic involutions extend to all points, and when $`t(Q_v)=0`$ the translation is the identity. This use of the local calculation concerns its point transformations. The scalar weights of those operators have not been identified with (16).

There is also a genuine relative line bundle for $`D_2(Q)`$ on $`X\times Z`$. Here is the descent check, since rationality of the map into the Picard scheme alone would not suffice. Let $`\beta_X\in\operatorname{Br}(E)`$ be the obstruction to a universal degree-zero line bundle on $`X\times E`$, obtained from the Picard gerbe. Its image under the Hochschild–Serre edge map to $`H^1(\mathbb Q,\operatorname{Pic}\bar E)`$ is represented in $`\operatorname{Pic}^0\bar E`$ by $`\pm[X]`$ under the principal polarization. Indeed choose $`o\in X(\overline{\mathbb Q})`$ and pull back the normalized Poincaré bundle by $`P\mapsto P-o`$. Replacing $`o`$ by $`\sigma o`$ changes that bundle by the pullback from $`E`$ of the degree-zero line bundle corresponding to $`o-\sigma o`$, by the biextension property. The possible inverse is immaterial here. Over $`\overline{\mathbb Q}`$, $`t`$ is a translation composed with $`[-m]`$, so on $`\operatorname{Pic}^0`$ its pullback is $`[-m]`$. Thus the edge image of $`t^*\beta_X`$ is zero since $`m[X]=0`$. As $`\beta_X`$ is geometrically zero, the low-degree Hochschild–Serre sequence gives $`t^*\beta_X`$ from a constant Brauer class on $`\mathbb Q`$. That constant vanishes locally everywhere. Indeed $`X`$ has a local point, giving a normalized Poincaré bundle locally, and $`Z`$ has a local point, giving injectivity for constant Brauer classes on $`Z`$. Global Brauer injectivity gives $`t^*\beta_X=0`$. A relative line bundle for $`t`$ now exists, and tensoring with the pullback of $`D_1`$ proves the assertion.

For general $`m`$ a rational degree-two pencil may be unavailable. If $`D_X`$ is the descended degree-$`m`$ bundle representing $`\alpha`$, the two maps
```math
X\longrightarrow\operatorname{Pic}^{m-1}(X),\quad P\longmapsto D_X-[P],
 \qquad
 H\longmapsto D_X+t(Q)-H\in\operatorname{Pic}^1(X)
```
still compose to the translation in (17). This statement uses divisor classes. For $`m>2`$ the residual effective divisor of degree $`m-1`$ need not be unique.

## 6. The finite transform and the remaining analytic question

Write $`\mathbf e(s)=\exp(2\pi i s)`$. Fix a row $`x`$ and its class $`\mathcal B`$. On point masses define
```math
M_v\delta_P=\mathbf e(\operatorname{inv}_v\mathcal B(P))\delta_P.
```
For a weighted translation $`W_v(Q)\delta_P=w_v(P,Q)\delta_{P+t(Q)}`$, (16) gives
```math
M_v W_v(Q)M_v^{-1}
       =\mathbf e(\operatorname{inv}_v(\eta_v\cup_m\rho_v)) W_v(Q).
```
This is an identity on the point masses where the translation formula holds. It includes the original meromorphic scalar weights of the two successive point transformations in §5 on their domain. The operator $`M_v`$ is the identity off the primes (11), since $`\lambda(P)`$ there is Kummer. Thus the product of the conjugation factors is exactly $`\mathbf e(b(x,y))`$, with no infinite scalar product required. Changing from pushforward of masses to the inverse translation reverses the sign.

**Each separate pencil in degree two.** Take $`m=2`$ and $`D_1=D_X`$ realizing $`\alpha=[2]z`$. For a pencil $`D'`$, the difference between the reflected point and $`P`$ is $`T=D'-2[P]`$. Its Kummer class is independent of $`P`$ and equals the class of the contact points of $`D'`$. Consequently the same conjugation by $`M_v`$ multiplies each individual weighted reflection by a scalar. For $`D_1`$ that scalar is $`+1`$ at every place by (14). For $`D_2(Q_v)`$ the class is $`\alpha_v+\eta_v`$, giving the entire character from (13) on this second reflection alone.

At $`p=p_j`$, write $`R=R_j=v_j(x)`$. If $`R=0`$ the factor is $`+1`$. Otherwise the factor for $`D'`$ is the sign of Frobenius on the two $`R`$-orbits of the four ramification points of its pencil. Indeed Frobenius translates this four-element torsor by $`w=(\delta_2 T)(\operatorname{Fr}_p)`$, and it switches the two orbits exactly when $`w\notin\{0,R\}`$. This is precisely $`e_2(w,R)=-1`$. If $`G\ne0`$ then $`B`$ is odd here, so $`R`$ itself is the Frobenius translation of the first pencil.

For an explicit local computation write $`E:Y^2=h(X)`$ over $`\mathbb Q_p`$ with $`h`$ monic cubic and set $`a=X(R)`$. For $`T\ne0,R`$ take $`c=X(T)-a`$, using $`c=1`$ at $`0`$ and $`c=h'(a)`$ at $`R`$. The sign is the Legendre symbol of the unit part of $`c`$. To check this, on $`E`$ there is a rational function $`g`$ with
```math
g(W)^2=X(2W)-a,\qquad g(W+U)/g(W)=e_2(U,R)
                       \quad(U\in E[2]).
```
In fact $`[2]^*([R]-[0])`$ is principal since $`[2]^*`$ multiplies $`\operatorname{Pic}^0`$ by two. Normalize $`g`$ with this divisor by leading term $`1/(2t)`$ at zero for $`t=-X/Y`$, giving the square identity. On the quotient $`\phi:E\to E/\langle R\rangle`$, the divisor $`\widehat\phi^*([R]-[0])`$ is principal as well, since its Abel sum is $`\phi(R)=0`$. Thus $`g`$ is fixed by $`R`$. It cannot be fixed by all of $`E[2]`$, as descent through $`[2]`$ would make $`[R]-[0]`$ principal. This proves the character identity. Evaluating at $`2W=T`$ identifies the quadratic character of $`c`$ with $`e_2(\delta_2 T,R)`$. At the omitted points use continuity of the local Kummer map and the leading terms $`t^{-2}`$ at zero and $`Y^2/h'(a)`$ at $`R`$, the latter giving the same square class as $`h'(a)`$. This character is unramified since $`p`$ is good, odd, and split on $`E[2]`$, proving the stated residue test.

Here is a common finite space for the different rows. Put $`H=E(\mathbb A_{\mathbb Q})/mE(\mathbb A_{\mathbb Q})`$, and write $`l:S_m\to H`$ for localization via inverse local Kummer. This uses properness, so the adelic group is the product of the local groups. Let $`K=\ker(S_m\to G)`$. Then
```math
G\simeq l(S_m)/l(K)\ \subset\ H/l(K).
```
Indeed a locally zero class has all evaluations (11) zero, hence maps to zero in (10). The translations $`t(Q_v)`$ in (3) give exactly the element of this subgroup labeled by $`y`$. For each row choose any adelic base point $`P^0`$ on its $`X`$. The ratio of the product of the $`M_v`$-multipliers at $`P^0+T`$ and $`P^0`$ defines a character on $`H/l(K)`$ by (16), (13). Its restriction to the displayed subgroup is $`y\mapsto\mathbf e(b(x,y))`$, independent of the chosen base point. All characters of the subgroup arise once by perfection.

Equivalently at $`p_j`$ the map $`T\mapsto(\delta_m T)(\operatorname{Fr}_{p_j})`$ identifies $`E(\mathbb Q_{p_j})/m`$ with $`E[m]`$, since the local Kummer subgroup is unramified and Frobenius acts trivially. The translations coming from $`S_m`$ fill the subgroup $`E[a_j]`$, independently across $`j`$ by (10). Their joint finite orbit with its translation-invariant probability therefore has uniform weights. If every $`a_j=m`$, this is the whole product of the indicated local quotients. For proper subgroups the uniform probability is on the subgroup itself.

On functions on $`G`$ with counting measure define
```math
U(x,y)=|G|^{-1/2}\exp(2\pi i b(x,y)).
```
Equations (3) and (13) give its phase by adelic evaluation and by the oriented product of local Weil pairings. The positive normalization is forced if the character rows are to be orthonormal for counting measure. Alternation makes $`U`$ self-adjoint, and character orthogonality gives $`U^2=1`$. In particular
```math
U\mathbf 1=\sqrt{|G|}\mathbf 1_0,\qquad
 U\mathbf 1_0=|G|^{-1/2}\mathbf 1.                                 \tag{18}
```
If one retains only the contact counts at the primes (11), averaging independently over unit multiples of the first argument in each coordinate of (10) gives the real matrix (31) of [`reflection-boundary.md`](reflection-boundary.md), with the present quotient $`G`$. Indeed the orders of each local phase are the determinant orders computed from the contact counts there. Averaging a root of order $`d`$ gives $`\mu(d)/\varphi(d)`$. This preserves (18), and for $`m=2`$ it leaves the entire matrix unchanged. For $`mA=0`$ the quotient $`G`$ is exactly $`A/A[B]`$ as used for (31). If $`mA\ne0`$, the extra quotient by $`mA[m^2]`$ in (1) matters.

The construction supplies a Brauer phase for the family of translations. It does not derive a sum over these twists, a Brauer weight, or the factor $`|G|^{-1/2}`$ from analytic continuation of the original incidence distributions. In particular the equality of amplitudes (33) in [`reflection-boundary.md`](reflection-boundary.md), equivalent there to the strong BSD leading coefficient when $`mA=0`$ and the ranks agree, remains unproved.
