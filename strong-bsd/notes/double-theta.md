# Quadratic points with a prescribed trace class in rank two

This calculation gives a signed double sum for the **real regulator** of a rank-two curve. Each variable ranges over twists of rank one. A lift of a twist point to a point over a quadratic field supplies the rational height information. Using only the heights of the twist points would lose that information. The argument leaves the comparison with the complex leading term open.

Suppose $`E/\mathbb Q`$ has rank two, $`E[2]`$ is irreducible and there is an odd prime $`p_0`$ of multiplicative reduction with $`v_{p_0}(\Delta_{\min})`$ odd. Let
```math
M=E[2],\quad V=\operatorname{Sel}_2(E/\mathbb Q),\quad
    m=\dim_{\mathbb F_2} V,\quad \Lambda=E(\mathbb Q)/E(\mathbb Q)_{\rm tors}.
```
Identify $`\Lambda/2\Lambda`$ with its Kummer image $`V_0\subset V`$. There is no rational 2-torsion. Use the absolute height $`H_{\rm abs}=\lim_j 4^{-j}h_x([2^j]Q)`$ and its restriction $`H`$ to rational points. Thus $`H`$ is the diagonal of the pairing defining the regulator. The conventions and low-corank theorem used here are in

[exact-low / build/sections/01-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/01-introduction.tex)

at lines 12–60. All uses of the paper inputs are conditional on them. No high-rank formula is used.

## 1. Prescribing one surviving line

This section works in every positive rank. For $`m=1`$ use the empty seed $`D=1`$, and take $`d=DP>1`$ when forming a quadratic field.

For **each** $`0\ne c\in V`$ there is a positive squarefree seed $`D=D_c`$ with $`m-1`$ prime factors, prime to $`2N`$, such that
```math
\operatorname{Sel}_2(E^{(D)}/\mathbb Q)=\langle c\rangle
                        \quad\text{in }H^1(\mathbb Q,M).              \tag{1}
```
The same holds with $`D`$ replaced by $`DP`$ for every prime $`P\equiv1\bmod H_0`$ acting on $`M`$ as a 3-cycle, where $`8ND\mid H_0`$. One common $`H_0`$ works for all seeds. These moving primes have positive density for each fixed $`H_0`$.

Here is the prescription. The action on $`M`$ is $`S_3`$ by irreducibility and the nonsquare discriminant. Choose a basis of $`V`$ and representative cocycles. The finite Galois extension they define together with $`M`$ has kernel $`M^m`$ over the 2-division field. Indeed $`H^1(S_3,M)=0`$ by the normal subgroup of order three and its zero invariants. The restrictions to the kernel of the action on $`M`$ are therefore independent. Their joint image is an $`S_3`$-submodule of $`M^m`$. If it were proper, some nonzero map to the simple module $`M`$ would annihilate it, by semisimplicity of this direct sum of simple modules. Since $`\operatorname{End}_{S_3}(M)=\mathbb F_2`$, this contradicts independence. The maximal abelian subfield is $`\mathbb Q(\sqrt{\Delta_{\min}})`$, since $`[S_3,M^m]=M^m`$.

At a good odd prime $`q`$ of transposition Frobenius $`g`$, the unramified local group is $`M/(g-1)M\simeq\mathbb F_2`$. Evaluation on the chosen cocycles realizes any specified functional on $`V`$ by varying the lift of $`g`$ by $`M^m`$. This condition is unchanged under conjugation. Impose also
```math
q\equiv1\bmod 8,\qquad q\equiv1\bmod \ell
      \quad(\ell\mid N,\ \ell\ne p_0),\qquad (q/p_0)=-1.
```
These conditions give $`(\Delta_{\min}/q)=-1`$ by quadratic reciprocity, so they agree on the intersection with the cyclotomic field. Chebotarev gives infinitely many choices for each functional. Take distinct primes realizing a basis of the annihilator of $`c`$ and let $`D`$ be their product. For any given finite bound one can take all the primes above it, imposing $`q\equiv1`$ modulo every additional prime up to that bound other than $`p_0`$.

We give the local details of (1). For a quadratic extension and the natural identification of 2-torsion, the common local Kummer classes are the images of norms. In fact, if the two Kummer cocycles agree after adjusting halves $`R,S`$ of an ordinary point and an anti-invariant point, then $`R+S`$ is defined over the extension and has trace $`2R`$ and difference $`2S`$. The converse follows by reversing this calculation. At $`q\mid D`$ the extension is ramified, and the norm reduces to a double, so the original point is a local double by unique 2-divisibility in the formal kernel. Thus the two local conditions are transverse. At $`p_0`$ the extension is split or unramified and the local norm is surjective. The component group has odd order dividing $`v_{p_0}(\Delta_{\min})`$, the formal kernel is uniquely 2-divisible, and the norm on the connected residue torus is surjective. In the nonsplit torus case this last map is $`x\mapsto x^{1-p_0}`$ from $`\mathbb F_{p_0^2}^\times`$ onto the norm-one torus. Hence both local Kummer images at $`p_0`$ agree, since they have the same dimension. At every other place the twist is locally trivial or both good odd local conditions are unramified.

The old global group surjects onto the sum of its local conditions at $`q\mid D`$ by construction. The new global group has local image orthogonal to that sum by global reciprocity and self-duality of the unchanged local conditions. At each $`q\mid D`$ local Tate duality pairs the transverse conditions perfectly. Thus the new classes localize to zero there and form precisely the old kernel $`\langle c\rangle`$. At a moving prime $`P`$ the local cohomology $`H^1(\mathbb Q_P,M)`$ vanishes by local duality and the local Euler characteristic, since $`M^{\operatorname{Frob}_P}=0`$. All other local conditions are unchanged. A 3-cycle acts trivially on the discriminant field, so Chebotarev also proves the positive density assertion.

Write $`d=D`$ or $`DP`$, and $`B=E^{(d)}`$. Since $`B(\mathbb Q)[2]=0`$, its 2-primary Selmer corank is at most one by (1). The low-corank theorem gives finite Sha. Its 2-primary part has an alternating perfect pairing, so its 2-torsion dimension is even. The Kummer sequence and (1) now give
```math
\operatorname{rank} B(\mathbb Q)=1,\quad
       \mathrm{Ш}(B)[2]=0,\quad
       R_d=\operatorname{Reg}_B=
       \frac{L'(B,1)|B(\mathbb Q)_{\rm tors}|^2}
            {\Omega_B\,\#\mathrm{Ш}(B)\prod_\ell c_\ell(B)}.                \tag{2}
```

**Kernel of restriction.** For $`d>1`$ the prescription gives
```math
\ker\!\left(\mathrm{Ш}(E/\mathbb Q)\longrightarrow
                    \mathrm{Ш}(E/\mathbb Q(\sqrt d))\right)
       =\langle\bar c\rangle,\qquad
       \bar c\in V/V_0=\mathrm{Ш}(E/\mathbb Q)[2].                        \tag{2a}
```
In fact write $`K_d=\mathbb Q(\sqrt d)`$ and let $`\sigma`$ be its involution. By inflation and restriction the kernel on all of $`H^1`$ is the group of anti-invariant points modulo $`(\sigma-1)E(K_d)`$. This quotient is generated by the image of a free generator $`A`$ of $`B(\mathbb Q)`$ modulo torsion, since twice every anti-invariant is in the denominator and $`B`$ has odd torsion. The twisted Kummer image of $`A`$ is $`c`$. Taking $`2S=A`$, its cocycle $`g\mapsto\chi_d(g)gS-S`$ differs from the ordinary coboundary $`gS-S`$ by zero on the subgroup of $`K_d`$ and by $`A`$ on its other coset. Thus the kernel on all of $`H^1`$ is generated by $`\bar c`$, which is locally trivial. In particular every nonzero element of $`\mathrm{Ш}(E)[2]`$ is individually the full kernel for a family of quadratic fields indexed by a set of primes of positive density.

When $`m=2`$, two distinct prescribed lines give a further relation. Choose corresponding twists $`d_1,d_2`$ as above, using the same or distinct moving primes in the common progression, or neither. The twist by $`d_1d_2`$ has zero 2-Selmer group. Indeed the two transposition primes have independent evaluations and give the same surjectivity and transversality argument with zero kernel. Any remaining moving primes have zero local cohomology and a repeated prime cancels from the square class.

### The full 2-primary group over the quadratic field

Suppose also that $`\mathrm{Ш}(E/\mathbb Q)`$ is finite. Put $`G=\mathrm{Ш}(E/\mathbb Q)[2^\infty]`$, $`G'=\mathrm{Ш}(E/K_d)[2^\infty]`$, $`s=\dim_{\mathbb F_2}G[2]=m-r`$ and $`r=\operatorname{rank}E(\mathbb Q)`$. Use the Cassels–Tate pairing on $`G`$. Then
```math
\boxed{\displaystyle
     \dim_{\mathbb F_2}G'[2]=s,\qquad
     2G'\simeq\bar c^\perp/\langle\bar c\rangle,\qquad
     \#\mathrm{Ш}(E/K_d)=2^{s-2\mathbf1_{\bar c\ne0}}
                       \#\mathrm{Ш}(E/\mathbb Q)\,\#\mathrm{Ш}(B/\mathbb Q).}    \tag{2b}
```
In particular when the line comes from a rational point, the cyclic factors of $`G'`$ are obtained by doubling the orders of the cyclic factors of $`G`$.

To prove this, write $`W=\operatorname{Sel}_2(E/K_d)`$. Restriction identifies $`H^1(\mathbb Q,M)`$ with $`H^1(K_d,M)^\sigma`$, since $`M(K_d)=0`$. Locally, the inverse image of the quadratic-field Kummer condition is the sum of the two rational local conditions. Indeed, modulo the ordinary local Kummer condition it is the kernel on $`H^1`$ of the curve, and the twisted local Kummer map covers that kernel by the cocycle calculation of (2a). At a split place both conditions simply coincide. Thus every invariant in $`W`$ descends to a class satisfying the old conditions except possibly at the seed primes. Global reciprocity against $`V`$, which surjects onto the sum of the old local conditions at those primes, forces the old conditions there too, by local self-duality. Hence $`W^\sigma=\operatorname{res} V`$.

Corestriction from $`W`$ lands in both rational Selmer groups, since over $`K_d`$ the two curves are isomorphic, corestriction on the common 2-torsion is the same, and corestriction of a Kummer class is the Kummer class of the trace. Its image thus lies in $`\langle c\rangle`$. Its kernel on $`W`$ is $`W^\sigma`$ by injectivity of restriction and $`\operatorname{res}\operatorname{cor}=1+\sigma`$. Consequently $`m\le\dim W\le m+1`$. The rank over $`K_d`$ is $`r+1`$ and there is no 2-torsion. Sha over $`K_d`$ is finite, since trace and anti-trace have finite target and their joint kernel is killed by 2. Perfect alternating Cassels–Tate pairings over the two base fields now force $`\dim W=m+1`$, giving the first assertion.

Write $`f:G\to G'`$ and $`f^*:G'\to G`$ for restriction and corestriction. They are adjoints by functoriality of Cassels–Tate duality, equivalently the diagonal and trace are dual under the product polarization on restriction of scalars. Thus $`\operatorname{im} f^*=\bar c^\perp`$ by (2a). Anti-trace on $`G'`$ is zero because $`\mathrm{Ш}(B)[2]=0`$, so $`1-\sigma=0`$ on $`G'`$. It follows that $`2G'=ff^*G'=f(\bar c^\perp)`$. Alternation gives $`\bar c\in\bar c^\perp`$, proving the second assertion. For the last one use $`|G'|=2^s|2G'|`$ and the usual splitting over odd primes by $`(1\pm\sigma)/2`$, with restriction identifying the two summands with the two rational groups by trace and anti-trace. This argument uses no estimate of orders of odd-primary groups.

## 2. The theta series of quadratic points

Let $`K_d=\mathbb Q(\sqrt d)`$, let $`\sigma`$ be its involution and identify the anti-invariants with $`B(\mathbb Q)`$. Define
```math
\Theta_c(t)=\sum_{\substack{v\in\Lambda\\v\bmod 2=c}}e^{-\pi t H(v)},
 \quad
 \vartheta_{\rm odd}(z)=\sum_{\substack{j>0\\j\ {\rm odd}}}e^{-\pi z j^2},
 \qquad t,z>0.
```
The first sum is zero when $`c\notin V_0`$. Put $`T_A=|A(\mathbb Q)_{\rm tors}|`$ for an elliptic curve $`A/\mathbb Q`$. Then we have the exact identity
```math
\boxed{\displaystyle W_d(t):=
 \frac{1}{2T_E T_B}
 \sum_{\substack{Q\in E(K_d)\\Q-\sigma Q\notin 2B(\mathbb Q)}}
               e^{-4\pi t H_{\rm abs}(Q)}
       =\Theta_c(t)\,\vartheta_{\rm odd}(tR_d).}                    \tag{3}
```
Here and below, the condition on $`Q-\sigma Q`$ uses the twisting isomorphism.

To prove it consider the pair $`(U,A)=(Q+\sigma Q,Q-\sigma Q)`$. Its two global Kummer images coincide. Conversely, choose halves $`R,S`$ of $`U,A`$ with identical cocycles $`gR-R=\chi_d(g)gS-S`$, where $`\chi_d`$ is the quadratic character. Then $`Q=R+S`$ has precisely that pair, since the common cocycle has values in $`M`$. Uniqueness follows from $`E(K_d)[2]=0`$, since an index-two subgroup still acts transitively on the three nonzero vectors. Galois invariance and the parallelogram identity give
```math
4H_{\rm abs}(Q)=H(U)+H_{\rm abs}(A).
```
Odd multiples of a generator of $`B(\mathbb Q)`$ modulo torsion all have Kummer image $`c`$. Their heights are $`j^2 R_d`$ by invariance under the twisting isomorphism. Accounting for both signs and for both odd torsion orders proves (3).

Thus $`\Theta_c(t)`$ is recovered by dividing by $`\vartheta_{\rm odd}(tR_d)`$ for each individual twist. There is also a normalized version for averages. For $`P\in[X,2X]`$ as in §1 and **any** nonnegative weights $`w_P`$ of positive total,
```math
\frac{\sum_P w_P e^{\pi t R_{DP}} W_{DP}(t)}{\sum_P w_P}
  =\Theta_c(t)\left(1+O_E(e^{-2\pi t\log X})\right)                 \tag{4}
```
for $`0<t\le1`$ and $`t\log X`$ sufficiently large. For fixed larger $`t`$ allow dependence on $`t`$ in the constant. Indeed the anti-generator has rational $`x=a/b`$ in lowest terms. Completing the square on the fixed model of $`E`$ gives $`d`$ as the squarefree part of a nonzero integral binary quartic in $`(a,b)`$, by multiplying the cubic by $`b^4`$. Therefore $`R_d\ge(\log d)/4-O_E(1)`$ by the bounded difference of $`H_{\rm abs}`$ and $`h_x`$. The terms after $`j=1`$ in the normalized odd series are $`O(e^{-8\pi t R_d})`$. This proves (4), including when $`w_P`$ contains $`L'(E^{(DP)},1)`$. No estimate of that first moment is needed for the ratio. With $`t\to0`$ and $`t\log X\to\infty`$, multiplying (4) by $`t`$ and summing over $`0\ne c\in V`$ gives $`3/(4\sqrt{\operatorname{Reg}_E})+o(1)`$ by Poisson summation on $`2\Lambda`$. Exactly three classes contribute.

## 3. A signed double sum

For a twist from §1 take any $`A_d\in B(\mathbb Q)`$ with nonzero Kummer image. Set $`u_d=0`$ if $`Q-\sigma Q=A_d`$ has no solution in $`E(K_d)`$, and otherwise put
```math
u_d=4\min_{Q-\sigma Q=A_d} H_{\rm abs}(Q)-H_{\rm abs}(A_d).
```
The preceding bijection proves that $`u_d`$ is the minimum of $`H`$ on the class $`c`$ for $`c\in V_0`$, and zero on the other lines. This applies to every odd multiple, including a 2-saturated Heegner point described below. For each $`c\ne0`$ take any finite probability distribution $`\alpha_c`$ on the twists constructed for it. Then
```math
\boxed{\displaystyle
 4\operatorname{Reg}_E=
  \sum_{c,c'\ne0}(1-2\mathbf1_{c=c'})
       \sum_{d,d'}\alpha_c(d)\alpha_{c'}(d')u_d u_{d'}.}            \tag{5}
```
For a proof choose a reduced basis of the binary lattice with Gram entries $`a,b`$ on the diagonal and $`z`$ off it, $`0<a\le b,\ 2|z|\le a`$. The three nonzero classes have minima $`a,b,a+b-2|z|`$. For coordinates $`(i,j)`$ this follows from the lower bound
```math
a(|i|-|j|)^2+(b-a)j^2+(2a-2|z|)|ij|
```
on the height. It is attained by the appropriate signed unit vectors and their signed sum. The square of the sum of the three minima minus twice their sum of squares is $`4(ab-z^2)`$. This proves (5).

For the Gross–Zagier version choose for each $`B`$ a negative odd fundamental $`\eta<-4`$ split at every level prime of $`B`$, with $`L(B^{(\eta)},1)\ne0`$. The density input at lines 100–114 of

[exact-low / build/sections/02-classical.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/02-classical.tex)

supplies such a twist, since the sign is positive on that progression. Use the unnormalized split Heegner point $`Y`$ and notation of lines 196–254 there for $`B`$. The twist of rank zero implies that $`Y`$ is rational modulo torsion over $`\mathbb Q(\sqrt\eta)`$. Let $`Y_0=Y+\overline Y\in B(\mathbb Q)`$ and divide by the largest $`2^e`$ dividing $`Y_0`$ in $`B(\mathbb Q)`$, obtaining $`A_d`$. The split formula yields
```math
H_{\rm abs}(A_d)=
       \frac{2\sqrt{|\eta|}\,c_\phi^2}{4^e\,\mathcal A_B}
                 L'(B,1)L(B^{(\eta)},1),\qquad
       \mathcal A_B=\int_{B(\mathbb C)}|\omega_B\wedge\overline{\omega_B}|.
```
Indeed $`H_{\rm abs}(Y_0)=4H_{\rm abs}(Y)`$. This expression can be used in each variable of (5). The extra minimum over the actual lifts is essential.

## 4. The three seeds at conductor 389

For $`y^2+y=x^3+x^2-2x`$ put $`U_1=(0,0),U_2=(1,0)`$. The cubic $`f(T)=T^3+2T^2-8T+2`$ for twice the 2-torsion abscissa is Eisenstein at 2 and has discriminant $`1556=4\cdot389`$. The integral basis is the power basis by local Eisenstein at 2 and the exponent one at 389. The field is totally real with class number one. Indeed the Minkowski bound is $`2\sqrt{1556}/9<9`$. The only prime ideals of norm at most 8 are over 2 and 3, generated by $`T,T-1`$, as is seen by factoring modulo $`2,3,5,7`$.

In cubic 2-descent the Kummer image away from 2-torsion is $`4x-2T`$ modulo squares. This is the usual $`x-T/2`$ function times a square, with norm a square by the curve equation. Here $`M`$ is the norm kernel on the three copies of $`\mu_2`$, and taking cohomology identifies $`H^1(\mathbb Q,M)`$ with the norm-square subgroup of cubic square classes. A Selmer class has even valuations away from 2 and 389 by the unramified local condition. At 2 the single prime has residue degree one, so the square norm forces even valuation. At 389 one can choose a local representative outside the 2-torsion, since the local Kummer map is locally constant. The reduction is $`I_1`$ and every local point with integral coordinates reduces to a smooth point. Its abscissa cannot equal the double root modulo 389, so the valuation at the ramified prime is zero. The other valuation is even by the norm. For nonintegral abscissae the valuation of $`x`$ is even and $`x`$ dominates every root in absolute value. Thus $`V`$ is contained in the square classes of norm-positive units, of dimension two by the unit theorem and the norm of $`-1`$.

The following table evaluates $`4x-2T`$ in the simple residue factor, encoding a nonsquare by 1. Each prime has just the one displayed root and is $`1\bmod8`$.

| $`D`$ | root modulo $`D`$ | evaluation on $`U_1,U_2`$ | surviving class | slope through the negative of the given representative |
|---:|---:|---:|---|---:|
| 233 | 187 | $`0,1`$ | $`U_1`$ | $`38/37`$ |
| 449 | 277 | $`1,0`$ | $`U_2`$ | $`-5`$ |
| 89 | 14 | $`1,1`$ | $`U_1+U_2=(-2,-1)`$ | $`1/2`$ |

Independence proves $`m=2`$ and $`V=V_0`$. The three residual quadratic equations from these lines have discriminants $`233(177/37^2)^2,\ 449,\ 89/16`$, respectively. Indeed their discriminants as functions of the slope $`u`$ are $`u^4-2u^2-4u+9,\ u^4-8u^2-4u+4,\ u^4+10u^2+4u+1`$. The residual points have the specified trace, hence their differences represent the required odd class. All three lines of (1) persist on the common moving progression of §1. This check does not need a saturation assumption on $`U_1,U_2`$.

## 5. Simultaneous control of all quadratic constituents

Keep the irreducibility and multiplicative prime hypotheses. Assume $`m`$ is positive and even. This includes any positive even rank $`r`$ under finiteness of Sha. For any list $`c_1,\ldots,c_k`$ of **distinct nonzero** elements of $`V`$ there are pairwise coprime positive squarefree $`D_i>1`$, prime to $`2N`$, such that, for $`D_S=\prod_{i\in S}D_i`$,
```math
\boxed{\begin{aligned}
  \operatorname{Sel}_2(E^{(D_i)})&=\langle c_i\rangle,\\
  \dim_{\mathbb F_2}\operatorname{Sel}_2(E^{(D_S)})
    &= |S|\bmod 2\qquad(\varnothing\ne S\subseteq\{1,\ldots,k\}).
 \end{aligned}}                                                   \tag{6}
```
The construction of (6) uses only descent. Under the low-corank input, every nontrivial constituent has the indicated rank, odd Sha order and the exact formula. For two classes each seed needs just $`m-1`$ primes. The construction for more classes allows extra pairs of primes. All primes can be required to exceed a given finite bound.

### The alternating matrix

Use distinct primes as in §1, always requiring each new prime to be $`1`$ modulo **all earlier primes**. Thus any two are squares modulo one another by reciprocity. For each such prime $`q_i`$ fix the nonzero vectors on the old and ramified-twist local Kummer lines, in that order, as the coordinates in $`H^1(\mathbb Q_{q_i},M)`$. They are dual for the local Tate pairing and each is isotropic. The second line stays fixed when multiplying the twist parameter by any of the other primes. Denote coordinates by $`(\eta_i,\partial_i)`$. For a set $`J`$ of chosen primes let
```math
B_J:\mathbb F_2^J\longrightarrow V^*,\qquad
       B_J e_i=\eta_i|_V,\qquad K_J=\ker B_J .
```
Let $`R_J`$ be global cohomology with the old Selmer conditions imposed except at $`J`$, where the condition is unrestricted. Poitou–Tate duality for the inclusion of the old conditions in the relaxed ones gives
```math
0\longrightarrow V\longrightarrow R_J
             \xrightarrow{\partial} \mathbb F_2^J
             \xrightarrow{B_J} V^* .                               \tag{7}
```
Indeed the local quotient is measured by $`\partial_i`$, and its pairing with the old self-dual condition is evaluation against $`\eta_i`$. Choose a lift $`h_w\in R_J`$ of $`w\in K_J`$. The form
```math
a_J(w,z)=\sum_{i\in J}\eta_i(h_w)z_i,\quad z\in K_J
```
is independent of the lift by (7), and symmetric by global reciprocity applied to two lifts. On a subset $`J'\subseteq J`$ it restricts to $`a_{J'}`$, since its lifts may be taken in $`R_{J'}`$ and the local coordinates are unchanged.

Write $`E_J`$ for the twist by the product of the primes of $`J`$. Its 2-Selmer condition at $`J`$ is $`\eta=0`$, with the old conditions elsewhere by §1. Varying the lift of $`w`$ changes $`\eta`$ by the image of $`B_J^t`$, which is the annihilator of $`K_J`$. Consequently
```math
0\longrightarrow\ker B_J^t\longrightarrow\operatorname{Sel}_2(E_J)
                   \xrightarrow{\partial}\operatorname{rad}(a_J)
                   \longrightarrow0 .                             \tag{8}
```
**Alternation by the Brauer obstruction.** The translations by $`M`$ act faithfully on $`E/\{\pm1\}=\mathbb P^1`$. This representation $`M\to\operatorname{PGL}_2`$ is common to all quadratic twists since negation acts trivially on the quotient. Pull back the central extension by $`\mathbb G_m`$ from $`\operatorname{GL}_2`$, and let $`q`$ be its connecting map from $`H^1(M)`$ to the Brauer group. The commutator of geometric lifts is the Weil pairing. Indeed it is alternating and nontrivial, since commuting lifts would be simultaneously diagonalizable and a diagonal projective torus has only two elements killed by 2. There is just one nontrivial alternating pairing on the plane with values in $`\mu_2`$. Multiplying cocycle lifts in the connecting map now gives
```math
q(x+y)-q(x)-q(y)=x\cup_{e_2} y.
```
The obstruction vanishes on Kummer images from every quadratic twist. For a point $`P`$ of a twist $`B`$ the corresponding form of $`\mathbb P^1`$ is $`B/\langle X\mapsto P-X\rangle`$, by translating by a half of $`P`$ over the algebraic closure. This curve has the rational image of the origin, so its Brauer class is trivial.

Apply global Brauer reciprocity to $`q(h_w)`$. Outside $`J`$ the local classes vanish. At $`q_i`$ their invariants are $`\eta_i(h_w)\partial_i(h_w)/2`$ by the two transverse Kummer lines and local duality. Thus $`a_J(w,w)=0`$. As a check, (8) now gives $`\dim\operatorname{Sel}_2(E_J)\equiv m+|J|\bmod2`$, consistent with the change in root number at each prime by $`(q_i/(-N))=-1`$.

**Realization.** Prescribe in advance any finite list of columns in $`V^*`$, including zero columns, and any alternating matrix $`A`$ on their coordinate space. There are primes as above realizing those columns and
```math
a_J=A|_{K_J\times K_J}
```
on every subset, extending vectors by zero. Proceed one column at a time. Suppose the old columns have matrix $`B`$, and the new column is $`\lambda`$. If $`\lambda\notin\operatorname{im} B`$, the kernel does not grow. Otherwise choose $`w`$ with $`Bw=\lambda`$, so the enlarged kernel has one extra basis vector $`(w,1)`$. For $`u`$ in a basis of the old kernel, the new mixed entry must be
```math
a_{\rm new}((u,0),(w,1))=\sum_{i\ {\rm old}}\eta_i(h_u)w_i
                                          +\eta_{\rm new}(h_u).
```
One can prescribe the last term independently for each $`u`$, in addition to prescribing $`\lambda`$. The $`h_u`$ are unramified at the new good prime and are independent together with a basis of $`V`$ by their boundaries in (7). The simultaneous Galois calculation in §1 applies to any such independent list in $`H^1(\mathbb Q,M)`$. In particular its maximal abelian subfield is still the sign field, so the new congruences at earlier primes are compatible. This sets all mixed entries. The self-entry vanishes by alternation. Compatibility on subsets proves the claim.

### Prescribing the restrictions separately

Start with $`k`$ blocks of $`m-1`$ coordinates each. The columns of block $`i`$ are a basis of the annihilator of $`c_i`$. For $`S`$ containing at least two blocks, the map $`B_S`$ on these original coordinates is onto, since distinct hyperplanes sum to $`V^*`$. Its kernel has dimension
```math
|S|(m-1)-m\equiv |S|\pmod2.
```
Choose on that kernel an alternating form of maximal rank by pairing basis vectors, leaving one unpaired exactly in odd dimension. Extend it to an alternating matrix $`A^{(S)}`$ on the original coordinates of $`S`$. For a singleton use the zero matrix, since its kernel is zero. The matrices need not agree on intersections.

We now realize all these possibly different prescriptions by one larger alternating matrix and extra zero columns. Begin with all original entries zero. To toggle the entry between two distinct original coordinates $`x,y`$ whenever a particular nonempty set $`T=\{i_1,\ldots,i_b\}`$ of blocks is present, add a new pair of zero columns $`a_j,b_j`$ in block $`i_j`$ for each $`j`$. Use the symmetric adjacency matrix of the path
```math
x-a_1-b_1-a_2-b_2-\cdots-a_b-b_b-y
```
over $`\mathbb F_2`$, with no other entries on these new coordinates. Use disjoint new coordinates for every path.

For any chosen union of blocks the additional coordinates lie entirely in the kernel of the column map. On the surviving internal vertices of each path the matrix is invertible. They are disjoint paths of even length in vertices, since each pair survives or disappears together. Elimination of a pair joined by an edge uses the inverse of $`\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)`$ and joins its two outside neighbors if both are present. Thus the Schur complement toggles exactly the proposed entry if the endpoints and every block of $`T`$ are present. A missing internal pair breaks the path and gives no contribution. This calculation also holds after restricting the original coordinates to their kernel, by performing the same congruence on the direct sum of that kernel with the new coordinates.

Process the nonempty subsets $`S`$ by increasing size. For every entry still differing from $`A^{(S)}`$ on its original coordinates add a path with $`T=S`$. This changes no earlier prescription. The final matrix is alternating, and its restrictions after elimination are exactly the desired ones. Apply realization to the entire list. Equation (8) now gives (6), since eliminating nonsingular pairs preserves the radical dimension. For $`k=2`$ simply use the selected matrix on the full two-block space with no new columns, as both singleton kernels are zero.

### Killing the full 2-torsion of Sha

Assume the low-corank input and let $`s=\dim_{\mathbb F_2}\mathrm{Ш}(E)[2]>0`$. Take $`k=s`$ lifts of a basis of this quotient of $`V`$. Put $`L=\mathbb Q(\sqrt{D_1},\ldots,\sqrt{D_s})`$. Then
```math
\boxed{\begin{aligned}
     [L:\mathbb Q]&=2^s,\qquad
     \operatorname{rank}E(L)=r+2^{s-1},\\
     \ker\big(\mathrm{Ш}(E/\mathbb Q)\longrightarrow\mathrm{Ш}(E/L)\big)
                     &=\mathrm{Ш}(E/\mathbb Q)[2].
 \end{aligned}}                                                   \tag{9}
```
The degree follows by the disjoint prime supports, and rational character decomposition gives the rank by (6). The chosen classes vanish over their respective quadratic fields by (2a). To see the reverse inclusion let $`G_L=\operatorname{Gal}(L/\mathbb Q)`$ and let $`z`$ simultaneously negate every square root. The fixed field $`L^z`$ has only the even constituents, so $`E(L^z)`$ has rank $`r`$ and the action of $`G_L/\langle z\rangle`$ on the free quotient is trivial. There is no 2-torsion even over $`L`$, since the intersection with the 2-division field is at most quadratic. Thus
```math
H^1(G_L/\langle z\rangle,E(L^z))=0
```
by the odd order of the torsion and the absence of homomorphisms from a finite group to a free lattice. Inflation and restriction inject $`H^1(G_L,E(L))`$ into $`H^1(\langle z\rangle,E(L))`$, killed by two. The former group is the kernel on all of $`H^1`$, proving (9). For $`s=0`$ take $`L=\mathbb Q`$ without the rank increment. This gives no annihilation of a class of order four in a single such extension.

## 6. Saturation and exact changes in the arithmetic volume

Continue with the basis construction in (9), $`s>0`$. There is a choice of its primes for which the **full free lattice** of $`E(L)`$ is the orthogonal direct sum of the free lattices of $`E`$ and the odd twists in (6), using the absolute height. To arrange this we modify the alternating matrix before choosing the primes.

For each odd $`S`$ with $`|S|\ge3`$, its nonzero Selmer class has a nonzero boundary vector by (8), since the original columns span $`V^*`$. The vector projected to the original coordinates is nonzero, by invertibility of the internal matrices of the paths. Choose an original coordinate $`x`$ on which this vector is one. Add a path
```math
x-a_1-b_1-\cdots-a_j-b_j,\qquad j=|S|,
```
using one new pair of zero columns in each of the blocks of $`S`$, with no second endpoint. Use a separate path for each such $`S`$. The internal matrix is again invertible on every block selection, with zero contribution after elimination. In the lifted kernel vector the last coordinate $`b_j`$ has value $`x`$ when the entire path is present, by the equations at the $`a_i`$. It has value zero when an internal pair is missing, with absent coordinates read as zero. Thus on the higher odd subsets, ordered by size, these last-coordinate tests give a triangular matrix with diagonal one.

All the boundaries here may be read in the common relaxed group by extending by zero. The higher odd classes are therefore independent modulo $`V`$. The singleton classes are independent modulo $`V_0`$ by the choice in (9). Together with $`V_0`$ they give independent Kummer images after restriction to $`L`$, since $`M(L)=0`$. Over $`L`$ every twisting isomorphism respects this common 2-torsion. It follows that the constituent free lattices generate a subgroup of odd index in the full lattice. The index is also killed by $`[L:\mathbb Q]`$, since the sum of the unnormalized character projections on points is multiplication by this degree and each projection belongs to its rational twist. This proves saturation. Orthogonality follows from Galois invariance of the absolute height.

Write $`g=2^s`$, let $`n`$ be the total number of primes in the seeds including the extra pairs, and assume finiteness of the original Sha. Then, with $`G=\mathrm{Ш}(E/\mathbb Q)[2^\infty]`$, $`G_L'=\mathrm{Ш}(E/L)[2^\infty]`$, the identities are
```math
\boxed{\begin{aligned}
  \operatorname{Reg}_{E/L,\mathrm{abs}}&=
      \operatorname{Reg}_E \prod_{|S|\ {\rm odd}}\operatorname{Reg}_{E^{(D_S)}},\\
  gG_L'&\simeq 4G,\\
  \#\mathrm{Ш}(E/L)&=
   2^{ng/2-s(r+g/2)}\,\#\mathrm{Ш}(E/\mathbb Q)
                        \prod_{S\ne\varnothing}\#\mathrm{Ш}(E^{(D_S)}/\mathbb Q).
 \end{aligned}}                                                    \tag{10}
```
To prove the second line, every nontrivial character trace on $`G_L'`$ vanishes, since it factors through the 2-primary Sha of that twist. Thus multiplication by $`g`$ is restriction after corestriction on $`G_L'`$. The image of corestriction is the orthogonal complement of $`G[2]`$ by (9) and adjointness. This is $`2G`$, so $`gG_L'\simeq 2G/(2G\cap G[2])\simeq 4G`$.

For the last line use isogeny invariance of the arithmetic volume and compatibility with restriction of scalars, as at lines 72–94 and 285–304 of the October classical section cited above. The restriction of scalars from $`L`$ is isogenous to the product of the rational twists including the original curve. In particular Sha over $`L`$ is finite. Here are the factors in the comparison.

* The real period of restriction of scalars is $`\Omega_E^g/\sqrt{|\Delta_L|}`$ by an integral basis of the totally real field. The differential stays minimal, since only good primes ramify. By the conductor-discriminant formula $`|\Delta_L|=\prod_{S\ne\varnothing}D_S`$, giving precisely the product of the real periods. Each twist is positive, locally square at 2 and given by a unit or an odd prime times a unit at the remaining places, with ramification only at good primes.
* The torsion orders agree multiplicatively by character splitting on the odd torsion. The relative height for restriction of scalars is $`g`$ times the absolute height. Thus the regulator on that side has the extra factor $`g^{r+g/2}`$.
* At bad primes other than $`p_0`$ everything splits. At $`p_0`$ each $`D_i`$ is a nonsquare unit, since each block contains an odd number of primes. There are $`g/2`$ unramified quadratic completions, over which the reduction is split multiplicative. Half of the rational twists, including the empty character in the count, are split and the other half are nonsplit. The nonsplit component order is one by odd multiplicative exponent, so the two products agree.
* At a seed prime the original curve has good reduction, also over $`L`$. The special fiber of restriction of scalars adds only a connected unipotent kernel at ramification. Half the rational twists are ramified there and each has component order two, by the one rational root in the residual cubic of the good model. The product thus has an extra $`2^{g/2}`$ at each such prime.

These give the asserted factor. In particular $`|G_L'[g]|=2^{ng/2-s(r+g/2)}|G[4]|`$. No claim about the original analytic-to-arithmetic discrepancy was used.

### A variant with no rank increase

For any $`k\ge1`$, still with $`m`$ even, take $`k`$ blocks each starting with a full basis of $`V^*`$, and apply the path construction. Every nonempty selection now has full column span and even kernel dimension, so choose nonsingular alternating forms on those kernels. All nontrivial twists have zero 2-Selmer group. This uses no triangular tests. With $`g=2^k`$, and $`n`$ the actual total prime count of this construction, one obtains
```math
\operatorname{Reg}_{E/L,\mathrm{abs}}=\operatorname{Reg}_E,\qquad
 gG_L'\simeq G,\qquad
 |G_L'[g]|=2^{ng/2-kr}.
```
Indeed the free quotient has trivial Galois action and no new generators by the same saturation proof. The kernel of restriction is zero by inflation and restriction, as all torsion is odd. The trace argument now gives $`gG_L'=\operatorname{res} G`$. The arithmetic-volume calculation is unchanged except that the rank is $`r`$ and $`p_0`$ splits completely since every block size is even. Thus $`|G_L'|=2^{ng/2-kr}|G|`$. The prescribed finite layer over $`L`$ leaves precisely the original 2-primary group after multiplication by $`g`$.

## What the comparison still needs

If $`g_E=\#\mathrm{Ш}(E)\prod_\ell c_\ell(E)/T_E^2`$, the required analytic value $`L''(E,1)/(2\Omega_E)`$ is predicted to equal $`g_E/4`$ times the double sum (5). The sum has been evaluated independently on the arithmetic side. Neither the split formula in the two variables nor the freedom to average with twist derivatives in (4) supplies an analytic evaluation of the lift minima. In particular the weights in (4) cancel for every distribution after the height normalization. A first-moment asymptotic for those weights alone cannot settle this comparison.
