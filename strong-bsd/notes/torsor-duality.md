# What a count of Weil–Châtelet classes measures

**OPEN.** Strong BSD over $`\mathbb Q`$ in rank at least two. This is a working note. PROVED denotes a deduction with proof here, using named classical theorems. CONDITIONAL denotes dependence on one or more unrefereed OpenAI manuscripts at commit `da599f2cecbc41da346df8a6f7af76ef37f27771` of [OpenAI Math](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771). I use the team's full period, all Euler factors and height $`H(P)=\lim 4^{-j}h_x(2^jP)`$. Write $`M=E(\mathbb Q)`$, $`T=M_{\rm tors}`$, $`d=|T|`$, $`r=\mathrm{rank}\,M`$, $`R=\mathrm{Reg}_E`$, $`A=\mathrm{Ш}(E/\mathbb Q)`$, $`h=|A|`$ when finite and $`b=\Omega_E\prod_p c_p(E)`$.

**Where to start.** Equation (17) in §8 is a finite comparison of rational points and torsors. The table there states exactly what follows from bounds of different strengths. The only missing estimate under the three December inputs is (14) in §6. Sections 2–4 prove the finite identities and test them on $`y^2=x^3-x`$. Section 5 justifies the ordinary average over sharp Euler products. Section 7 supplies lifts of prescribed order. The obstruction in §1 is that distinct lifts of the same local data always differ by elements of bounded order once finiteness is known.

## 1. What the packing theorem supplies

**CONDITIONAL.** Theorem 1.1 of *Finiteness of Tate–Shafarevich groups of abelian varieties over number fields* gives finiteness. I found no explicit bound there for the exponent or order in terms of the input curve. Here is the quantitative information I can recover. Source locations below use [sha-finite PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) and the original TeX [sha-finite / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex).

* The elliptic curve is already geometrically simple and principally polarized. Take the paper's fixed extension $`F`$ for §2, with $`n_F=[F:\mathbb Q]`$. If a class over $`\mathbb Q`$ has order $`m`$, its restriction has order $`M_0\mid m`$ with $`m\mid n_F M_0`$ by corestriction. Use $`M_0`$ for the paper's $`M`$.
* Proposition 2.4 and the prime choice (TeX lines 2568–2578) take $`x=\exp((\log M_0)^{1/102})`$, $`p\in[x,2x]`$, $`P=\log p`$. In §2.9 the $`m_0=\lfloor P^{100}\rfloor`$ inputs are the multiples $`2^{i-1}\xi`$ of the restricted class. A signed nonzero difference has coefficient of absolute value in $`[1,2^{m_0})`$ by its lowest nonzero bit, hence period at least $`M_0/2^{m_0}`$. This eventually exceeds $`C_{\rm per}D^{2g}\lceil P^{300}\rceil^g`$, since $`D\le P^B`$ and $`\log M_0\sim P^{102}`$. Here $`g=1`$, with $`g`$ shown for comparison. This permits the two prescribed reductions of Proposition 2.4(2).
* Proposition 2.24 puts all switches over one field. Theorem 4.4 bounds a distance for some pair among $`N_0=2^{m_0}`$ endpoints by $`(2+10/P)H_0/\log N_0`$ under its hypotheses, where $`H_0`$ is the exponential moment allowance. Theorem 22.2 uses the bound on the number of labels per column, hence on the join moment, and converts distance to a change in a pairing (text lines 27383–27417). Proposition 23.4(3) gives $`|\delta_e|\le P^{-4}`$ for some signed nonzero difference in one common model. Theorem 29.1 gives $`\delta_e\ge c_{E,F}/P`$ for every such difference **in that model**.
* A possible eventual constant is
```math
c_*=\frac{1}{40000\,n_F C_0 g k_*},\qquad k_*=200Bg^2.
```
Indeed take $`C_0=2000\sqrt{k_*}`$, which satisfies the clipping requirement at TeX lines 44840–44843 since the squared error is bounded by $`\mathbb E[G^4]/C_0^2=3/C_0^2`$ for a standard normal $`G`$. In §29.4 (TeX lines 50456–50494), $`|I|=4C_0`$, $`\eta=.04/(n_F|I|\sqrt{k_*})`$, and $`P\delta_e`$ is at least $`\eta/(2k_*)`$ times a quantity tending to $`.01\sqrt{k_*}/g`$. Taking half this limit gives $`c_*`$.

**PROVED as an implication.** If $`M_*`$ is any threshold beyond which **all** these constructions and estimates hold for restricted orders, then
```math
\exp A\ \le\ n_F\max\{M_*,\,\exp(c_*^{-34})\}.
```
Indeed for $`M_0\ge M_*`$, $`P^3\le1/c_*`$ and $`\log M_0\le P^{102}`$. The remaining orders are smaller than $`M_*`$. A finite abelian group contains an element of order its exponent. Given any numerical bound $`U`$ on this exponent, $`n=\operatorname{lcm}(1,\ldots,\lfloor U\rfloor)`$ gives $`h=|\operatorname{Sel}_n(E)|/(n^r|M[n]|)`$ by Kummer. A bound on order does not in general make $`\lfloor U\rfloor`$ itself a killing integer.

**OPEN (effectivity).** The manuscript gives no such numerical $`M_*`$. Among the missing thresholds are “sufficiently large” in Theorem 4.4 (its proof uses the ultrafilter limit of Definition 4.15), the uniform construction in Proposition 23.4 and the rate for the mean cost $`\epsilon_P\to0`$ in §29.4. The displayed $`c_*`$ does not supply those rates. This is a limitation of the stated estimates, not a claim that all effectivizations are impossible.

**PROVED (scope of the argument).** Local solubility is an explicit hypothesis of Proposition 2.4. In the construction at text line 1537 one needs $`s\in T'(F_v)`$ at the exceptional primes to put the translation in base-field coordinates on the torsor $`T'`$. Definition 26.2 again requires everywhere locally soluble torsors. The use around text lines 29609–29614 invokes Theorem 24.12 for the local paths. Choosing one good auxiliary prime outside the support of a localization does not provide those data at other places. Differences in any **one** localization fibre lie in $`A`$, so packing applies within a fibre after translating it to $`A`$. It gives no comparison between different fibres.

## 2. Finite duality, with and without a bound on order

**PROVED (formal).** Use the modified compact group
```math
G^\bullet=\pi_0 E(\mathbb R)\times\prod_p E(\mathbb Q_p)
```
for local Tate duality. Its continuous characters are exactly the direct sum of the local $`H^1(\mathbb Q_v,E)`$, by local Tate duality, the principal polarization and the fact that characters of a profinite group have finite image. Here and below take values in $`\mathbb Q/\mathbb Z`$ and write $`e(z)=\exp(2\pi iz)`$ in Fourier sums. Indeed a small arc about 1 contains no nontrivial subgroup, so the kernel of a continuous circle character contains an open subgroup. For the original product with the full real group the claim about the annihilator needs care. In positive rank any character trivial on $`M`$ kills the connected real circle, since a multiple of a nontorsion point in that circle killing the component and the finite character generates a dense subgroup of the circle. In rank zero there are extra archimedean characters, for instance a nonzero circle character composed with multiplication by $`2d`$ on $`E(\mathbb R)`$.

For a good-prime modulus $`q=\prod_{p\in S}p^{k_p}`$, use the smooth proper model and set
```math
B_q=\prod_{p\in S} E(\mathbb Z/p^{k_p}\mathbb Z),\quad
 \rho_q:M\longrightarrow B_q,\quad I_q=\rho_q M,\quad i_q=|I_q|,
 \quad \Gamma_q=\ker\rho_q .
```
Smooth lifting is surjective, with $`p`$ choices at each successive step by the one-dimensional tangent space. Thus $`|B_q|=\prod_{p\mid q}p^{k_p-1}(p+1-a_p)`$. Take $`J_q\subset H^1(\mathbb Q,E)`$ to consist of classes locally zero outside $`S`$, real place included, whose local characters factor through $`B_q`$. Equivalently, away from the bad and real places, assign local exponent zero for the zero character and otherwise the least $`k\ge1`$ through which it factors. The product of the corresponding prime powers is the congruence modulus $`\mathfrak f(\xi)`$. Classes in $`J_q`$ are trivial at the bad and real places and satisfy $`\mathfrak f(\xi)\mid q`$. This is a divisibility bound on arithmetic size. It is not a bound on the period.

### Greenberg–Wiles for these local conditions

**PROVED using classical Poitou–Tate and local Tate duality.** At level $`n`$, put $`V=E[n]`$, $`L_v=E(\mathbb Q_v)/nE(\mathbb Q_v)`$ in local $`H^1(V)`$ by Kummer. Under the Weil pairing $`L_v=L_v^\perp`$, since its pairing with all of local $`H^1(V)`$ is the local Tate pairing with the quotient $`H^1(\mathbb Q_v,E)[n]`$. Write $`\operatorname{Sel}_D`$ for cohomology classes satisfying conditions $`D_v`$ at $`S`$ and $`L_v`$ elsewhere. Set $`W=\prod_{v\in S}H^1(\mathbb Q_v,V)`$, $`L=\prod_{v\in S}L_v`$. The image $`C`$ in $`W`$ of the group with no conditions at $`S`$ is its own annihilator. Indeed the Poitou–Tate sequence for the strict and unrestricted conditions maps $`W`$ to the dual of the group unrestricted at $`S`$ by the sum of local pairings, with kernel $`C`$. This argument uses modified real cohomology and the usual Kummer conditions off $`S`$, which agree with unramified conditions at good primes not dividing $`n`$. In particular $`|C|=|L|=\sqrt{|W|}`$. For $`D=\prod D_v`$,
```math
\frac{|\operatorname{Sel}_D|}{|\operatorname{Sel}_{D^\perp}|}
 =\frac{|C\cap D|}{|C\cap D^\perp|}
 =\frac{|D|}{|L|}.
```
The common strict kernel cancels. The last equality follows from $`(C+D)^\perp=C\cap D^\perp`$ and $`|C+D|=|C||D|/|C\cap D|`$. This proves the relative Greenberg–Wiles formula needed here, also at even $`n`$.

Enlarge $`L_v`$ at $`S`$ by taking the preimage of $`B_{p^{k_p}}^\vee[n]`$ in local $`H^1(V)`$. The orthogonal condition is the kernel of $`L_v\to B_{p^{k_p}}/nB_{p^{k_p}}`$. Hence with
```math
K_n(q)=\ker\big(\operatorname{Sel}_n(E)\to B_q/nB_q\big)
```
the formula and global Kummer exactness give
```math
\boxed{\quad |J_q[n]|=\frac{|B_q[n]|\,|K_n(q)|}{n^r|M[n]|}.\quad} \tag{1}
```
Indeed the enlarged group maps onto $`J_q[n]`$ since every global Kummer lift of such a class satisfies the enlarged conditions. Its kernel is $`M/nM`$, of size $`n^r|M[n]|`$, and $`|D|/|L|=|B_q[n]|`$. This part needs no finiteness conjecture. It extends the first formula in [`divisibility.md`](divisibility.md) to prime powers. For a numerical size bound $`\mathfrak f\le X`$, Möbius inversion gives the exact count with order dividing $`n`$ as
```math
\sum_{\substack{q\le X\\(q,N_E)=1}}\sum_{a\mid q}\mu(q/a)\,
 \frac{|B_a[n]|\,|K_n(a)|}{n^r|M[n]|}.
```
Here $`N_E`$ is the conductor and bad and real localizations are required to vanish. The formula follows by first counting exact modulus $`q`$ from the divisor sum defining $`J_q[n]`$.

### Unbounded order and the Fourier identity

**PROVED if $`A`$ is finite** (CONDITIONAL in general by the finiteness manuscript, Theorem 1.1). Write $`m=\exp B_q,\ a=\exp A`$. Then
```math
0\longrightarrow A\longrightarrow J_q\xrightarrow{\mathrm{loc}} I_q^\perp\longrightarrow0,
 \qquad i_q\,|J_q|=h\,|B_q|,\qquad \exp J_q\mid am. \tag{2}
```
Reciprocity gives necessity. For sufficiency use the Poitou–Tate segment
```math
H^1(\mathbb Q,E[am])\longrightarrow\bigoplus_v H^1(\mathbb Q_v,E)[am]
 \longrightarrow\operatorname{Sel}_{am}(E)^\vee .
```
A tuple from $`I_q^\perp`$ pairs only with the Kummer representatives reduced modulo $`m`$. These are the representatives of the image under $`[a]:E[am]\to E[m]`$, whose image in $`A`$ vanishes. They therefore come from a single rational point modulo $`m`$ (also Corollary 30.1 of the finiteness manuscript). The tuple pairs to zero and hence lifts. The kernel is $`A`$, and $`mJ_q\subset A`$. The proof works for any finite quotient of $`G^\bullet`$ by using the corresponding local product quotient first. Taking the union gives $`\overline M^\perp=H^1(\mathbb Q,E)/A`$ in $`(G^\bullet)^\vee`$.

For $`f:B_q\to\mathbb C`$ let $`\widehat f(\chi)=\sum_x f(x)e(-\chi(x))`$. Then
```math
\boxed{\quad
 \sum_{\xi\in J_q}\widehat f(\mathrm{loc}\,\xi)
 =h\,\frac{|B_q|}{i_q}\sum_{x\in I_q} f(x).
 \quad} \tag{3}
```
For $`x\in I_q`$ every character in $`I_q^\perp`$ is trivial there. Otherwise translating the character sum by one character separating $`x+I_q`$ from zero shows it vanishes. Each character has exactly $`h`$ lifts by (2). This is the only source of the multiplicity in (3). The normalized law on localizations forgets it.

## 3. A check before extrapolation

**PROVED (classical descent).** Take $`E:y^2=x^3-x`$, $`q=45`$. In full rational 2-descent the Kummer map off the roots is $`(x+1,x,x-1)`$ in squareclasses, with product one. At a root replace the zero coordinate by the product of the other two. The Selmer coordinates are supported at 2 and infinity, since at odd primes the three roots remain distinct and a nonintegral $`x`$ has even negative valuation. More explicitly, for integral $`x`$ at most one factor is nonunit, so its valuation is even by the product condition. The first coordinate is positive at infinity. The two 2-torsion points at $`x=-1,0`$ give $`(2,-1,-2),(1,-1,-1)`$. Dividing by these leaves only $`(1,1,1)`$ or $`(1,2,2)`$. The latter is impossible at 2. Both $`v_2(x)`$ and $`v_2(x-1)`$ would be odd. If one is negative both are equal and $`v_2(x+1)`$ is also odd. If both are positive their difference cannot be a unit. The four exceptional point images (including the origin) are already the four distinct products of the two displayed triples even over $`\mathbb Q_2`$. Thus $`|\mathrm{Sel}_2|=4`$, $`r=0`$ and $`A[2]=0`$ by Kummer. Reduction at 3 and 5, of orders 4 and 8, bounds the prime-to-3 torsion by 4 and excludes 3-primary torsion. Hence $`M=E[2](\mathbb Q)`$ and $`d=4`$.

**CONDITIONAL only on the October exact formula, Theorem 1.1** of [exact-low PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf) (lines 105–141), in addition to classical theorems. The preceding descent gives 2-infinity Selmer corank zero since $`A[2^\infty]=0`$. This checks the actual hypothesis. Here $`\Delta=64`$ is minimal, and translating $`x`$ by 1 then $`y`$ by $`x`$ gives $`y^2+2xy=x^3+2x^2+2x`$. Tate's algorithm at 2 has $`a_6=0,\ b_8=-4`$, so type III, $`c_2=2`$, and conductor $`32`$ by Ogg's formula. The real curve has two components of equal volume by translation, so
```math
\Omega_E=2\int_1^\infty \frac{dx}{\sqrt{x^3-x}}>4 .
```
The theorem gives $`L(E,1)>0`$, so the functional equation has sign $`+1`$. Splitting the Mellin integral of the weight-two newform at $`1/\sqrt{32}`$ and reflecting gives $`L(E,1)=2\sum_{j\ge1}a_j z^j/j`$ with $`z=e^{-2\pi/\sqrt{32}}<1/3`$. The even coefficients vanish. The Hasse bound and Euler factors give $`|a_j|/j\le d(j)/\sqrt j\le 2`$ by divisor pairing. Thus
```math
L(E,1)\le 2z+4z^3/(1-z^2)<5/6,\qquad
 0<h=8L(E,1)/\Omega_E<2 .
```
It follows that $`h=1`$. This uses low-rank BSD only for the example.

**PROVED for the local computation.** At 3 the points are the three roots and infinity. At 5 the extra affine points have $`x=2,3`$ with two choices each. Thus $`E(\mathbb F_5)\simeq C_4\times C_2`$ by its 2-torsion, and $`E(\mathbb Z/9)\simeq C_2^2\times C_3`$ by the order-three smooth kernel and rational 2-torsion. Here $`C_j`$ means a cyclic group of order $`j`$. Choose compatible bases so
```math
B_{45}=C_2^2\times C_3\times C_4\times C_2,\qquad
 I_{45}=\{(u,v,0,2u,v):u,v\in C_2\}.
```
Hence $`B_{45}/I_{45}\simeq C_3\times C_4\times C_2`$ by cancelling the first two coordinates. At level 2, $`K_2(45)=0`$ by reduction at 3, and (1) gives $`16/4=4`$ elements killed by 2. Under the preceding low-rank input $`J_{45}`$ has order 24 by (2), with exactly four killed by 2. The exact-modulus 45 count is $`24-8-3+1=14`$, subtracting the levels 15 and 9 and adding back 3. These numbers include the Sha fibre in the cumulative counts.

I also enumerated primitive projective triples modulo 3, 5 and 9 up to unit scaling, giving $`4,8,12`$. In the displayed coordinates the pairing is $`\sum u_jv_j/m_j`$ for component orders $`m_j`$. Enumerating the 96 characters gave 24 trivial on $`I_{45}`$, four killed by 2 among those 24. Reducing the sums of twelfth roots modulo $`X^4-X^2+1`$ gave 24 on each of the four rational reductions and zero on all 92 others, testing (3) on every delta function. This checks the finite arithmetic independently of an enumeration of global torsor equations.

## 4. Two actual counts with no reduction index in their comparison

**PROVED given finite $`A`$.** An obstruction to directly using (3) is that every localization of a global class annihilates **all** of $`M`$. Testing it on small points at all places gives a constant. Instead test the character on one set of primes and allow a compensating character on a disjoint set. The choice of compensations will not affect a count.

### Existence of a finite auxiliary set

For each $`q`$ there is a squarefree good-prime modulus $`q'`$ coprime to $`q`$ with $`\Gamma_{q'}\subseteq\Gamma_q`$. Here is a proof so this step need not be an additional conjecture.

Choose a good $`w\nmid qd`$, at which $`T`$ injects by prime-to-$`w`$ torsion reduction. Put $`m=\exp B_q`$ and $`b'=m\,|E(\mathbb F_w)|`$. For each $`\ell^j\Vert b'`$, use the classical homothety theorem of Bogomolov for the $`\ell`$-adic representation of an abelian variety over a number field. The image contains a scalar $`u\ne1`$. Write $`c_\ell=v_\ell(u-1)`$, and let
```math
n=\ell^{j+c_\ell},\qquad F_n=\mathbb Q(E[n]).
```
If $`P\in M`$ reduces into $`nE(\mathbb F_p)`$ at every good $`p\nmid qwn`$, its Kummer class at level $`n`$ vanishes over $`F_n`$. Indeed the subgroup fixing $`E[n]`$ acts by translations on the $`n`$-division points of $`P`$. A nonzero translation fixes none, and Chebotarev for the splitting field would give good primes outside the excluded set with no fixed point. At these primes the division scheme is finite étale and reduction identifies Frobenius actions. This argument needs only one witness prime for each failing coset in the finite group $`M/nM`$.

By inflation-restriction the remaining class is a cocycle of $`\operatorname{Gal}(F_n/\mathbb Q)`$ modulo coboundaries. For the central scalar, the cocycle equation gives $`(u-1)z(g)=(g-1)z(u)`$, so $`\ell^{c_\ell}`$ kills this class. Thus $`\ell^{c_\ell}P\in nM`$, forcing the free coordinates of $`P`$ to be divisible by $`\ell^j`$. Take $`q'`$ to be the product of $`w`$ and the union of all witness primes for these finitely many prime powers and cosets. For $`P\in\Gamma_{q'}`$ we have $`P=b'Q+t_0`$ with $`t_0\in T`$. Reduction at $`w`$ gives $`t_0=0`$. Now $`m\mid b'`$ gives $`\rho_q(P)=0`$. This proves the assertion. No upper estimate on $`q'`$ is used.

Consequently the rule $`\rho_{q'}P\mapsto-\psi(P)`$ is well defined on $`I_{q'}`$ for each restriction $`\psi=\chi\rho_q,\ \chi\in B_q^\vee`$. Extend it once to a character $`\eta_\psi\in B_{q'}^\vee`$, with $`\eta_0=0`$. Such an extension exists by divisibility of $`\mathbb Q/\mathbb Z`$, or by adjoining one generator at a time and solving the required multiplication equation. There are finitely many choices. Equivalently one can select the first extension in any fixed ordering. Define
```math
\mathcal C_q=\{\xi\in J_{qq'}:\ (\mathrm{loc}_q\xi,\mathrm{loc}_{q'}\xi)
                   =(\chi,\eta_{\chi\rho_q})\text{ for some }\chi\in B_q^\vee\}.
```
Each prescribed tuple is zero on $`M`$. By (2) there are **exactly $`h`$** global classes above each $`\chi`$, independently of the auxiliary choices. These are actual elements of $`H^1(\mathbb Q,E)`$ with $`\mathfrak f\mid qq'`$. This is a selected subset, not all torsors up to a numerical bound. In particular there is no factor $`|B_{q'}|/i_{q'}`$. Allowing every possible compensation would introduce that factor.

### Height cutoff and the local pairing

Take $`0<\delta<1/3`$, for example $`1/4`$. Let $`\|\cdot\|_{\mathbb R/\mathbb Z}`$ denote distance to the nearest integer. Define
```math
\begin{split}
 N(X)&=\#\{P\in M:H(P)\le X\},\\
 D_q(X)&=\#\{\xi\in\mathcal C_q:
     \max_{P\in M,\ H(P)\le X}
     \|(\mathrm{loc}_q\xi)(\rho_qP)\|_{\mathbb R/\mathbb Z}\le\delta\}.
 \end{split} \tag{4}
```
Only the first set of primes enters the maximum. Neither count uses a regulator, a value of $`L`$, or the order of $`A`$ in its definition.

**PROVED (finite formula).** Suppose $`T\hookrightarrow B_q`$. Let $`\mathcal L=M/T`$ in $`V=\mathcal L\otimes\mathbb R`$ with metric $`H`$, and $`\Delta_q\subset\mathcal L`$ the projected $`\Gamma_q`$. Write $`U^*`$ for the Euclidean dual of a full lattice $`U`$. Then
```math
D_q(X)=|J_q|\,
 \#\{z\in\Delta_q^*/\mathcal L^*:
       \max_{\ell\in\mathcal L,\ \|\ell\|\le\sqrt X}
       \|\langle z,\ell\rangle\|_{\mathbb R/\mathbb Z}\le\delta\}. \tag{5}
```
In fact the test includes all multiples of every torsion point. A nonzero finite subgroup of the circle has a point at distance at least $`1/3`$ from zero, so a passing character kills $`T`$. The restrictions killing $`T`$ are precisely $`(\mathcal L/\Delta_q)^\vee=\Delta_q^*/\mathcal L^*`$ by character extension from $`I_q`$ to $`B_q`$. Each has $`|B_q|/i_q`$ extensions and $`h`$ lifts per extension. Apply (2). For the example of §3 every point has height zero, so $`N(X)=4,\ D_{45}(X)=24`$ at every $`X\ge0`$ under the low-rank input, with trivial auxiliary localization on the counted classes.

There is also an exact Gaussian version. For $`X>0`$, sum over $`\xi\in\mathcal C_q`$ with $`\chi\rho_q(T)=0`$ and over all $`z\in V`$ representing its restricted character on $`\mathcal L`$, with weight $`e^{-\pi X\|z\|^2}`$. The result is
```math
|J_q|\sum_{z\in\Delta_q^*}e^{-\pi X\|z\|^2}
 =\frac{h|B_q|\sqrt R}{d X^{r/2}}\,
      \sum_{P\in\Gamma_q}e^{-\pi H(P)/X}. \tag{6}
```
Indeed $`\Gamma_q\to\Delta_q`$ is bijective, $`[\mathcal L:\Delta_q]=i_q/d`$ and $`\operatorname{covol}(\mathcal L)=\sqrt R`$. Apply Euclidean Poisson and (2). This realizes the discrete directions in the comparison directly on the height lattice. In the semiabelian formulation in [`adelic.md`](adelic.md) §1, the coordinates are pairings against a basis, of determinant $`R`$ in ordinary coordinate volume. The metric volume of the same free lattice here is $`\sqrt R`$. The closure of $`M`$ in a compact product alone is not a discrete lattice of positive rank.

### Quantitative comparison of the two counts

**PROVED if $`A`$ is finite.** Let $`v_r`$ be the volume of the Euclidean unit ball, $`v_0=1`$. For $`X\to\infty`$ and good-prime moduli with $`\log q/X\to\infty`$ one has uniformly
```math
\begin{split}
 N(X)&=\frac{d v_r X^{r/2}}{\sqrt R}(1+O_E(X^{-1/2})),\\
 D_q(X)&=\frac{h|B_q|\sqrt R}{d}\frac{v_r\delta^r}{X^{r/2}}
 \left(1+O_{E,\delta}\left(X^{-1/2}+\sqrt{X/\log q}\right)\right).
 \end{split} \tag{7}
```
Rank zero is exact once $`T`$ injects, by (5). For positive rank, choose a covering radius $`C`$ of $`\mathcal L`$ and put $`Y=\sqrt X`$. Volume comparison using translates of a Voronoi cell between the balls of radii $`Y\pm C`$ gives the first estimate.

To prove the second, each class in (5) has a representative $`z`$ with $`\|z\|\ll_{E,\delta}1/Y`$. Indeed for a fixed lattice basis $`b_i`$ take the representative with pairings in $`[-\delta,\delta]`$. All multiples $`jb_i`$, $`1\le j\le\lfloor Y/\|b_i\|\rfloor`$, pass the test. The real multiples of the chosen pairing cannot jump between the intervals $`[k-\delta,k+\delta]`$, since the gap $`1-2\delta`$ is larger than the step. Thus the $`i`$-th pairing has absolute value at most $`\delta/\lfloor Y/\|b_i\|\rfloor`$. This gives the coarse bound.

For $`z\ne0`$ follow the segment from 0 to $`(Y-C)z/\|z\|`$ in steps of length at most one. Round each endpoint to a nearest lattice point, starting at zero. All points used have norm at most $`Y`$ and consecutive distances are at most $`1+2C`$. Hence for large $`Y`$ the increments of the real pairing are less than $`1-2\delta`$. The pairing stays in $`[-\delta,\delta]`$, so $`(Y-2C)\|z\|\le\delta`$. Conversely every $`z`$ of norm at most $`\delta/Y`$ passes by Cauchy–Schwarz. Both balls inject modulo $`\mathcal L^*`$ for large $`Y`$. This sandwiches the number of classes between counts on $`\Delta_q^*`$ in balls of radii $`\delta/Y`$ and $`\delta/(Y-2C)`$.

In a global minimal model a nonzero $`P\in\Gamma_q`$ has $`x`$-denominator divisible by $`q^2`$, by the formal parameter at the origin at each $`p^{k_p}\Vert q`$. Bounded difference of canonical and naive logarithmic $`x`$-height gives $`H(P)\ge2\log q-O_E(1)`$. This also proves eventual injectivity on $`T`$. Thus $`\lambda_1(\Delta_q)\gg_E\sqrt{\log q}`$. The dual covering radius is $`O_r(1/\lambda_1(\Delta_q))`$. Indeed Minkowski's second theorem gives $`\prod_i\lambda_i(U)\lambda_{r+1-i}(U^*)\le(2^r/v_r)^2`$, and every paired product is at least one by dimension and integral pairing. Half the sum of lengths of $`r`$ independent dual vectors attaining the minima bounds the covering radius by rounding in their span. Applying the same cell comparison on $`\Delta_q^*`$ now costs relative error $`O_{E,\delta}(Y/\sqrt{\log q})`$ at the smaller radius. Its inverse covolume is $`(i_q/d)\sqrt R`$. Multiplying by $`|J_q|=h|B_q|/i_q`$ proves (7).

**PROVED obstruction to uniform packing across localizations.** Even with one allowed good prime of depth one, unrestricted periods cannot be bounded uniformly as that prime varies in rank zero. More generally fix any $`E`$ and any odd prime $`\ell\nmid d`$. For $`s\ge1`$ take $`r+1`$ distinct good primes different from $`\ell`$ splitting completely in $`\mathbb Q(E[\ell^s])`$, by Chebotarev. The Sylow $`\ell`$-subgroup of the product $`B_q`$ has $`2(r+1)`$ cyclic factors of orders at least $`\ell^s`$, by prime-to-residue-characteristic reduction and the two-generator bound for finite-field points. The image of $`M`$ in it has at most $`r`$ generators. In the quotient modulo $`\ell^s`$ this leaves a quotient $`C_{\ell^s}`$. To see this, put a matrix of these generators into Smith form over $`\mathbb Z/\ell^s\mathbb Z`$, leaving a zero row. Thus (2) gives a global class of order divisible by $`\ell^s`$ if $`A`$ is finite. In all ranks this gives arbitrarily large periods with bounded **number** of exceptional places. If $`A`$ is infinite, already its periods are unbounded by finite descent. A packing bound independent of local data cannot hold for these families. At fixed $`q`$, (2) gives the correct dependence on local characters and the entire unknown multiplicity $`h`$ remains.

## 5. Ordinary means on a short interval of log cutoffs

**CONDITIONAL theorem.** Assume elliptic RH (*The Riemann hypothesis for elliptic curves over Q and their symmetric powers*, Theorem 1.1) and rank equality (*On the BSD conjecture for elliptic curves over Q*, Theorem 1.1). Otherwise use analytic rank throughout this section if only RH is assumed. Set $`c=c_r`$ and, with bad factors included, let
```math
\mathcal P(t)=\prod_{p\le e^t}L_p(E,1),\qquad
 Y(t)=\frac{\sqrt2\,(e^\gamma t)^r}{c}\mathcal P(t).
```
Then for both signs
```math
\boxed{\qquad
 \int_U^{U+1}|Y(t)^{\pm1}-1|^2\,dt=o_E(1)\quad (U\to\infty).
 \qquad} \tag{8}
```
This permits an ordinary average of positive counts. The zero-density estimates needed below count all ordinates with multiplicity and do not assume any separation. No pointwise convergence of the sharp product is asserted.

### Normalization and the sharp prime-power cutoff

**CONDITIONAL proof.** Put $`y=j\log p`$, $`b_y=A(p^j)/(jp^j)`$ as in the brief, taking $`A(p^j)=a_p^j`$ at bad primes. With $`a=\log(2\pi/\sqrt{N_E})+\gamma`$ put
```math
F(t)=-\sum_{y\le t} y b_y(t-y),\quad
 W(t)=\sum_{y\le t}b_y(1-y/t)^2,\quad
 S(t)=\sum_{y\le t}b_y.
```
Corollary 1.4 and the second primitive computation at lines 50494–50550 of [rh-sym PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) give, retaining the bounded terms,
```math
F(t)=rt^2/2+at+G(t)-D(t),\qquad
 G(t)=2\sum_{u>0}\frac{1-\cos ut}{u^2},\quad
 D(t)=\sum_{j\ge1}\frac{1-e^{-jt}}{j^2},
```
where $`1\pm iu`$ are the noncentral zero pairs. Indeed the Laplace transform multiplied by $`z^2`$ is $`L'/L(E,1+z)`$ for real $`z>1/2`$. Pairing opposite zeros of the completed function contributes $`r/z+\sum_{u>0}2z/(z^2+u^2)`$ by the order-one Hadamard product and parity. Removing the completion contributes $`a-\sum_{j\ge1}z/(j(j+z))`$ by the gamma product. Both inverse series converge uniformly and absolutely since $`\sum u^{-2}<\infty`$.

For $`T_t=2F(t)/t^2`$ the elementary integral $`2y\int_y^t(s-y)s^{-3}ds=(1-y/t)^2`$ gives $`\int_0^t T_s\,ds/s=-W(t)`$ exactly. Thus $`W(t)=-r\log t+C+2a/t+O_E(t^{-2})`$. For real $`z>1/2`$, termwise integration gives
```math
\log L(E,1+z)=\frac12\int_0^\infty e^{-x}x^2 W(x/z)\,dx.
```
After changing variables to $`x=zt`$, the right side is real analytic for $`z>0`$ by logarithmic growth, so the equality continues there by RH and positivity from the Euler region. The interval $`x<z`$ contributes $`O_E(z^3)`$ also for the logarithmic approximation. The log moment of this density is $`3/2-\gamma`$, so $`C=\log c+r(3/2-\gamma)`$. This verifies the scale integral in the brief, including its sign. Lattice Poisson gives $`\Theta(t)\sim d(\pi t)^{r/2}/\sqrt R`$ for weight $`e^{-H/t}`$, hence
```math
\lim_{t\to\infty} e^{W(t)}\Theta(t)^2
   =(\pi e^{3/2-\gamma})^r\,c d^2/R .
```
No arithmetic value for $`c`$ was used.

Write $`g=G'`$ in the distributional sense, using the right derivative of $`F`$ at jumps. Expanding the quadratic shows exactly $`S=W-F'/t-F/t^2`$. Consequently for $`t\ge1`$
```math
S(t)=\log c-r(\log t+\gamma)-g(t)/t+O_E(t^{-2}). \tag{9}
```
The two linear completion terms cancel. At a sharp prime cutoff, exponents $`j\ge3`$ cost $`o_E(1)`$ by absolute summability of their tails, as do the finitely many bad primes. The extra square contribution is
```math
\frac12\sum_{e^{t/2}<p\le e^t,\ p\nmid N_E}
 \frac{a_p^2/p-2}{p}=-\frac12\log2+o_E(1)
```
by classical Sato–Tate (the second moment of $`a_p/\sqrt p`$ is one also for the CM distribution) and partial summation using the prime number theorem. In detail the centered prime sum up to $`x`$ is $`o(x/\log x)`$, so integration against $`dx/x^2`$ on this range gives $`o(1)`$ since the integral of $`dx/(x\log x)`$ is $`\log 2`$. Hence
```math
\log Y(t)=-g(t)/t+o_E(1). \tag{10}
```

### Why exponentiating the error is permissible in this mean

**CONDITIONAL proof continued.** The ordinary $`L^2`$ bound on $`g`$ alone would not justify exponentiation. We derive a uniform bound on its extreme values and a separate measure estimate.

For $`Z\ge2`$ the number $`N_+(Z)`$ of positive ordinates at most $`Z`$ satisfies
```math
N_+(Z)\le(1/\pi+o_E(1)) Z\log Z,\qquad
 N_+(Z+1)-N_+(Z)\ll_E\log(2Z).
```
Indeed the real part of the completed logarithmic derivative at $`2+iv`$ is $`\sum_u (1+(v-u)^2)^{-1}`$ over signed ordinates including central ones, by the paired product. This is $`\log(2+|v|)+O_E(1)`$ by Stirling and absolute Euler convergence. The unit bound follows at once. Integrating from $`-\sqrt Z`$ to $`Z+\sqrt Z`$ counts each ordinate in $`(0,Z]`$ with mass at least $`2\arctan\sqrt Z`$, proving the leading upper bound. In particular
```math
2\sum_{0<u\le Z}u^{-1}\le (1/\pi+o_E(1))\log^2 Z .
```

On any unit interval $`I`$, the series $`g=2\sum_{u>0}\sin(ut)/u`$ converges in $`L^2(I)`$, and its tail $`g_{>Z}`$ satisfies
```math
\int_I |g_{>Z}(t)|^2 dt\ll_E \frac{\log^2(2Z)}{Z}. \tag{11}
```
To see this majorize the interval indicator by a translate of a fixed nonnegative smooth compactly supported function. In a finite tail expansion group signed frequencies into unit bins. The sums $`a_j'`$ of absolute coefficients per bin are $`O_E(\log(2+|j|)/(1+|j|))`$. Fourier decay bounds the integral by a constant times $`\sum_{j,k}a_j'a_k'(1+|j-k|)^{-2}\ll\sum_j(a_j')^2`$ by $`2ab\le a^2+b^2`$. Summing over bins meeting the tail proves (11) and the Cauchy criterion. Distributional differentiation of the uniformly convergent series for $`G`$ identifies this limit. In particular the full $`L^2(I)`$ norm is $`O_E(1)`$.

A pointwise bound follows from a forward difference of length $`s=e^{-t/2}`$. On $`[t,t+s]`$ the slope of $`F`$ changes by $`O_E(t)`$, since there are $`O(e^{t/2})`$ integers in the corresponding interval and each jump is $`O(t e^{-t/2})`$ by Hasse. The smooth terms have bounded second derivatives there. Thus the forward difference quotient of $`G`$ equals $`g(t)+O_E(t)`$. Its absolute value is at most
```math
2\sum_{u\le 1/s}u^{-1}+\frac4s\sum_{u>1/s}u^{-2}
 \le (1/(4\pi)+o_E(1))t^2
```
using the unit bound for the second sum. Therefore on $`[U,U+1]`$, $`z(t)=|g(t)|/t\le U/10`$ for large $`U`$.

For each integer $`1\le k\le U/10`$, use $`Z=\exp(\sqrt{kU})`$. The part up to $`Z`$ is bounded by $`kU/2`$ for large $`U`$, uniformly in $`k`$, since $`1/\pi<1/2`$. Thus (11) and Chebyshev give
```math
\operatorname{meas}\{t\in[U,U+1]:z(t)\ge k\}
 \ll_E \frac{e^{-\sqrt{kU}}}{kU}.
```
For $`z<1`$ the squared exponential error $`|\exp(\pm g/t)-1|^2`$ integrates to $`O_E(U^{-2})`$ by (11) and the bounded low frequencies. On $`k\le z<k+1`$ use the last measure bound times $`4e^{2(k+1)}`$. Since $`2k\le(2/\sqrt{10})\sqrt{kU}`$, the total over these bins is $`O_E(e^{-c_0\sqrt U})`$ for some absolute $`c_0>0`$. This proves (8) by (10), whose deterministic $`o_E(1)`$ is uniform over the tail. The proof also gives $`O_E(U^{-1})`$ in $`L^2`$ for the exponential of the oscillatory term alone.

## 6. The one missing estimate

For $`t>0`$ let $`q(t)=\prod_{p\le e^t,\ p\nmid N_E}p`$, and set $`b_0=b\prod_{p\mid N_E} L_p(E,1)^{-1}`$. This is the full real period times the bad local volumes. Fix $`\delta=1/4`$ and $`U=4e^{-\gamma}X`$. At finite $`X`$ form the positive number
```math
\mathcal R_E(X)=
 \frac{b_0}{\sqrt 2\,N(X)}
 \int_U^{U+1}\frac{D_{q(t)}(X)}{q(t)}\,dt . \tag{12}
```
This integral is a finite sum, with weights the lengths between successive log primes clipped to the given interval. Use (4), choosing one auxiliary set per distinct $`q(t)`$. The $`\sqrt2`$ compensates for the prime squares. The relation $`X=\delta e^\gamma U`$ makes the two balls use reciprocal scales with matching volume factors.

**CONDITIONAL on the December Theorems 1.1 for rank, elliptic RH and finiteness.** The finite comparison has a limit and in fact
```math
\left\|
 \frac{b_0 D_{q(t)}(X)}{\sqrt 2\,q(t)N(X)}
 -\frac{h}{M_E}\right\|_{L^2([U,U+1])}=o_E(1),
 \qquad M_E=\frac{c d^2}{bR}. \tag{13}
```
Indeed $`\log q(t)\sim e^t`$ by the prime number theorem. For large $`t`$, $`b_0|B_{q(t)}|/q(t)=b/\mathcal P(t)`$ exactly. By (7) the expression before subtraction is
```math
\frac{b h R}{\sqrt2\,d^2\mathcal P(t)}\left(\frac{\delta}{X}\right)^r
 (1+O_E(X^{-1/2}))
 =\frac{h}{M_E}\left(\frac{t}{U}\right)^r Y(t)^{-1}
 (1+O_E(X^{-1/2})).
```
Apply (8). This proves (13) and $`\lim\mathcal R_E(X)=h/M_E`$. In rank at most one the October Theorem 1.1 applies under finiteness by the Kummer sequence and gives limit one, in particular for §3. Under Cassels's classical isogeny formula and finiteness, $`bRh/d^2`$ is invariant under rational isogeny, and the Euler factors are unchanged. Thus the **limit** is isogeny invariant. The finite counts need not be.

**OPEN.** The single estimate needed for this route is the following purely arithmetic comparison, without evaluating the left side via the leading coefficient.
```math
\boxed{\quad b_0\int_{4e^{-\gamma}X}^{4e^{-\gamma}X+1}
 \frac{D_{q(t)}(X)}{q(t)}\,dt
 =\sqrt 2\,N(X)+o_E(N(X)).\quad} \tag{14}
```
By (13), this is equivalent to strong BSD. An independent proof of even one direction of the corresponding inequality would be new information within this argument. This improves the form of the question in [`volume.md`](volume.md) (2) to a linear average of two counts, over a log interval of length one, with no reduction index. It does not estimate the absolute constant arithmetically.

**PROVED limitation of the local information.** At every level one can replace the group $`J_q`$ in the abstract localization diagrams by $`J_q\oplus F`$ for a fixed nontrivial finite abelian group $`F`$ with zero localization and identity transition maps on $`F`$. All local images, all kernels on $`M`$, and all normalized Fourier distributions on the local characters are unchanged. Equations (2), (3), (5), (6) still hold with $`h`$ replaced by $`h|F|`$, and the count in (14) multiplies by $`|F|`$. Even an abstract perfect alternating pairing on the kernel can be retained by taking $`F=C_m^2`$ with pairing $`(xy'-x'y)/m`$. These are formal diagrams, not counterexamples from elliptic curves. They show why arguments using only these images and normalized distributions cannot fix the missing multiplicity. Equation (1) also uses actual global Selmer sizes, which are not supplied by this local information.

## 7. Order-preserving lifts with bounded auxiliary support

The choice of auxiliary primes in §4 can be strengthened for the squarefree moduli used in (14). This also clarifies the distinction between controlling the periods of torsors and counting them. Here the compensation may depend on the whole local character. It is a homomorphism and is zero at the zero character.

### Simultaneously splitting all local characters

**PROVED without assuming finite $`A`$.** Let $`q`$ be any squarefree good-prime modulus, and exclude any additional finite set of primes. There exists a squarefree good-prime modulus $`q'`$ coprime to $`q`$ and avoiding the exclusions, and a homomorphism
```math
s:B_q^\vee\longrightarrow J_{qq'},\qquad \mathrm{loc}_q\circ s=1 .
```
In particular
```math
J_{qq'}=J_{q'}\oplus s(B_q^\vee),
 \qquad |J_{qq'}[n]|=|J_{q'}[n]|\,|B_q[n]|
 \quad\text{for every }n. \tag{15}
```

To prove this, fix a prime power $`n`$ dividing $`\exp B_q`$. For $`z\in\operatorname{Sel}_n(E)`$, the affine Galois action $`v\mapsto gv+z(g)`$ on $`E[n]`$ defines a finite set $`T_z`$ up to isomorphism. At a good prime $`p`$, restriction to a decomposition group is the action on the geometric $`n`$-division points of a local Kummer representative $`P_p\in E(\mathbb Q_p)`$. Denote by $`f_{p,n}`$ its reduction map on Selmer classes to $`E(\mathbb F_p)/nE(\mathbb F_p)`$, meaning $`z\mapsto\overline P_p\bmod n`$.

* At good $`p\nmid n`$, $`f_{p,n}(z)=0`$ exactly when Frobenius has a fixed point on $`T_z`$, by finite étale reduction.
* If **every** Galois element has a fixed point on $`T_z`$, then $`f_{p,n}(z)=0`$ at **every good** $`p`$, including $`p\mid n`$. Choose any lift of arithmetic Frobenius in the decomposition group at $`p`$. Its fixed point corresponds to a $`Q_p'\in E(\overline{\mathbb Q}_p)`$ with $`nQ_p'=P_p`$ fixed by this lift. Good reduction gives an equivariant homomorphism to $`E(\overline{\mathbb F}_p)`$, so the reduction of $`Q_p'`$ is defined over $`\mathbb F_p`$ and divides $`\overline P_p`$ by $`n`$. Neither injectivity on $`n`$-torsion nor a local rational division point is required. This proves only a statement modulo $`p`$, not modulo arbitrary powers of $`p`$.

By Chebotarev, if some element has no fixed point then some good prime outside all exclusions and $`qn`$ witnesses this by nonzero $`f_{p,n}`$. By finiteness of $`\operatorname{Sel}_n(E)`$, finitely many such primes suffice for all classes, and we take their union over the required prime powers. Thus $`K_n(q')\subseteq K_n(q)`$ for these $`n`$.

Choose a cyclic decomposition of $`B_q^\vee`$ into prime-power orders. For a generator $`\chi`$ of order $`n`$, its functional on $`\operatorname{Sel}_n(E)`$ factors through the reductions at $`q'`$, by the kernel inclusion. Extend the negative functional from that image to $`B_{q'}/nB_{q'}`$ by divisibility of $`\mathbb Q/\mathbb Z`$. This gives a compensating $`\eta`$ killed by $`n`$. Thus $`(\chi,\eta)`$ kills the **whole** $`\operatorname{Sel}_n(E)`$, so finite Poitou–Tate at level $`n`$ lifts it to $`J_{qq'}[n]`$. The lift has exact order $`n`$ by the first projection. Extending from the cyclic generators gives $`s`$. Subtracting the image of the first projection proves (15).

### How small can the auxiliary modulus be?

**CONDITIONAL on Dedekind ERH and finiteness of $`A`$ for the size estimate.** For $`Y=e^t\to\infty`$, $`q=q(t)`$ as in §6, no extra exclusions, we can take
```math
p\mid q'\ \Longrightarrow\ Y<p\le Y^4(\log Y)^6,\qquad
 \log q'=o_E(Y),\qquad \log(qq')=(1+o_E(1))\log q. \tag{16}
```
For this paragraph only I use Theorem 1.1, label `r:main`, of [The / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex) as an additional hypothesis. The proof combines the orbit count in [`divisibility.md`](divisibility.md) §2 and the sparseness argument in [`adelic.md`](adelic.md) §§2,6 with the reduction at $`p\mid n`$ above. Here are the details.

For a required prime power $`n`$, $`n\le 2Y`$ by Hasse. Compare $`T_z`$ with $`E[n]`$ in their common finite image of order at most $`n^6`$, unramified away from $`nN_E`$. The difference of fixed point counts (linear minus affine) is always nonnegative, since a nonempty affine fixed set is a translate of the linear one. If positive anywhere, its mean is an integer at least one by Burnside. For either set $`V_0`$, writing $`\nu`$ for its number of orbits, Dedekind ERH gives for $`Z\ge Y`$
```math
\sum_{\substack{p\le Z\\p\nmid nN_E}}\# V_0^{\mathrm{Frob}_p}\log p
 =\nu Z+O_E\!\left(n^2\sqrt Z\log^2(2Zn)\right).
```
Indeed apply the classical GRH prime ideal estimate
$`\psi_K(Z)=Z+O(\sqrt Z\log(2Z)(\log|\Delta_K|+[K:\mathbb Q]\log(2Z)))`$
to the field of a point in each orbit. The log root discriminant of the common Galois field of degree $`g_0\le n^6`$ is at most $`\log(nN_E)+\log g_0`$ by the local different bound $`v_{\mathfrak p}(\mathfrak D)\le e-1+e v_p(e)`$, and the tower formula bounds each point field by the same value. Degree-one primes at unramified $`p`$ count the fixed points. Higher powers or degrees cost $`O([K:\mathbb Q]\sqrt Z\log(2Z))`$ and omitting primes over $`nN_E`$ at degree one costs $`O([K:\mathbb Q]\log(nN_E))`$. The orbit degrees sum to $`n^2`$.

For $`Z=Y^4(\log Y)^6`$, the error is $`o(Z)`$ uniformly, and discarding $`p\le Y`$ costs $`O(n^2Y\log Y)=o(Z)`$. Thus the entire interval of (16) witnesses every failure. For each prime power $`n=\ell^a`$ select primes in the interval only when they strictly decrease the current intersection of kernels $`f_{p,n}`$. By Kummer there are at most $`ra+\log_\ell(dh)`$ such decreases. Their union still suffices.

To bound the number of selected primes, powers with base $`\ell\le\sqrt{2Y}`$ cost $`O_E(\sqrt Y\log^2 Y)`$ altogether. For larger bases only the first power occurs. The number of distinct such bases dividing some $`p+1-a_p`$, good $`p\le Y`$, is $`o_E(Y/\log Y)`$. To justify this, fix $`B>2`$. Bases up to $`Y/B`$ contribute at most $`\pi(Y/B)`$. For a larger base the cofactor is at most $`2B`$. Thus for large $`Y`$, $`p+1-a_p`$ avoids every prime of any fixed finite list above $`2B`$. Such avoidance can have arbitrarily small prime density. In the non-CM case Serre's open image theorem gives independent full residual images outside a fixed finite set. The proportion with eigenvalue one is at least $`(\ell-2)/(\ell-1)^2`$ by the diagonal classes with distinct eigenvalues $`1,a`$. In the CM case take split auxiliary primes away from a fixed finite set. The classical CM open image theorem over the CM field gives independent full diagonal images there. In the other coset they are independent anti-diagonal matrices because complex conjugation interchanges the eigenspaces. In either coset the proportion with eigenvalue one is at least $`1/(\ell-1)`$, using product one of the off-diagonal entries in the second coset. Apply Chebotarev and divergence of the prime reciprocal sum on these sets, first fixing the list and then sending $`Y`$ to infinity. There is at most one base greater than $`Y/B`$ per $`p`$ for large $`Y`$. Finally let $`B\to\infty`$. This proves the asserted little-oh bound. Since each selected prime costs $`O(\log Y)`$ in logarithmic size, (16) follows.

### A version with just finite descent

**PROVED given (15).** Put $`m=\exp B_q`$, let $`\eta(\chi)=\mathrm{loc}_{q'}s(\chi)`$, and use the subgroup
```math
\mathcal C_q^{\rm fin}=\{\xi\in J_{qq'}[m]:
           \mathrm{loc}_{q'}\xi=\eta(\mathrm{loc}_q\xi)\}
 = A[m]\oplus s(B_q^\vee).
```
This is an equality of subgroups by subtracting $`s(\mathrm{loc}_q\xi)`$. Replacing $`\mathcal C_q`$ by this subgroup in (4) counts $`|A[m]|`$ per passing character. Thus the result equals $`D_q(X)|A[m]|/h`$ when $`A`$ is finite, even though the two selected sets may differ. Its definition requires only finite Selmer data and the image of the points, not the value or exponent of $`A`$. For $`q=q(t)`$ every fixed integer eventually divides $`m`$, since a good prime splitting completely in its division field supplies full torsion of that level in reduction. By finiteness of $`A`$, the two counts therefore agree for all sufficiently large $`t`$, without an effective assertion as to when. In (14) one may consequently use this finite-descent count with periods dividing $`m`$ and congruence modulus dividing $`qq'=q^{1+o_E(1)}`$ under (16). Only the support bound uses Dedekind ERH.

**CONDITIONAL check of the compensation in §3's example.** Here one can split even for the nonsquarefree $`q=45`$, using $`q'=11`$. Direct counting gives $`E(\mathbb F_{11})=C_2^2\times C_3`$ by its order 12 and full rational 2-torsion. Restriction identifies rational torsion with the first summand. Take $`\eta(\chi)`$ to be the negative restriction of $`\chi`$ on that summand and zero on the $`C_3`$. This defines a homomorphism. Under $`h=1`$ the localization map is injective and (2) gives a unique global lift of each pair. Its order equals that of $`\chi`$ since the extra character has order dividing that of $`\chi`$. Explicit enumeration with component orders $`(2,2,3,4,2,2,2,3)`$ and rational image $`(u,v,0,2u,v,u,v,0)`$ gave 288 annihilating characters. Exactly 96 vanish on the last $`C_3`$, giving the graph, and each has the order of its first five components. Exactly 24 on the graph pass (4) for $`\delta=1/4`$, of which 14 have exact modulus 45. This tests (15) here by a direct splitting, without assuming the squarefree theorem for higher powers.

**OPEN next estimate.** A concrete one-sided target is to prove directly for this last family that
```math
b_0\int_U^{U+1}\frac{\#\{\xi\in\mathcal C_{q(t)}^{\rm fin}:
                  \xi\text{ passes the test in (4)}\}}{q(t)}\,dt
 \ \le\ (\sqrt2+o_E(1))\,N(X),\qquad U=4e^{-\gamma}X .
```
This would give $`h\le M_E`$. The other inequality would still be needed. An upper bound has the direction of a packing estimate. It must separate distinct **global lifts of the same localization**, in addition to bounding local characters. The filtration argument in §1 separates large-period differences only, while within each such fibre the differences have orders bounded independently of $`X`$. Applying it to the large periods of the individual lifts instead would miss exactly the factor under study.

## 8. A converse using only the finite counting question

**PROVED (equivalences, without assuming any of the four manuscripts).** There is a useful distinction between a polynomial bound, growth of order one, and the precise constant in (14). We can quantify it by a small enlargement of the allowed periods. Keep $`q=q(t)`$ and put
```math
m(t)=\exp B_{q(t)},\qquad
 m_+(t)=\operatorname{lcm}\big(m(t),1,2,\ldots,\lfloor e^{t/2}\rfloor\big).
```
Both increase under divisibility. The extra factor has logarithm $`O(e^{t/2})`$ by the prime number theorem. In fact $`\log m(t)=o(e^t)`$ by the large-base estimate in §7, which used only classical Chebotarev and open image theorems. To see this, prime bases at most $`\sqrt{2e^t}`$ cost $`O(e^{t/2}t)`$, and the other $`o(e^t/t)`$ bases each cost $`O(t)`$. Thus $`m_+=q^{o(1)}`$.

For $`j(t)=m(t)`$ or $`m_+(t)`$, let $`D^{[j]}_{q(t)}(X)`$ be the count from (4) on the subgroup defined in §7 with $`J_{qq'}[j(t)]`$ in place of $`J_{qq'}[m]`$. By (15) this subgroup is $`A[j(t)]\oplus s(B_q^\vee)`$, since $`m\mid j`$. Thus the count is intrinsic, even if many compensations are available. It is finite unconditionally by ordinary finite descent. Define
```math
\mathcal F_j(U)=\frac{b_0}{\sqrt2\,N(X)}
 \int_U^{U+1}\frac{D^{[j]}_{q(t)}(X)}{q(t)}\,dt ,
 \qquad X=e^\gamma U/4. \tag{17}
```
The only analytic constants in the definition are universal ones and the real period. Write $`\rho=\operatorname{ord}_{s=1}L(E,s)`$ and $`c_\rho=L^{(\rho)}(E,1)/\rho!`$.

| Condition on (17) for the given curve | Equivalent statement |
|---|---|
| $`\mathcal F_{m_+}(U)=O_E(U^C)`$ for some finite $`C\ge0`$ | Elliptic RH for $`E`$ and finite $`A`$ |
| $`U^{-1}=o(\mathcal F_{m_+}(U))`$ and $`\mathcal F_{m_+}(U)=o(U)`$ | Elliptic RH, finite $`A`$ and $`\rho=r`$ |
| $`\mathcal F_j(U)`$ has a strictly positive finite limit, for either choice of $`j`$ | Elliptic RH, finite $`A`$ and $`\rho=r`$ |
| $`\mathcal F_j(U)\to1`$, for either choice of $`j`$ | Elliptic RH and full BSD for $`E`$ |

The RH condition on the right is intentional. A polynomial upper bound on this particular arithmetic mean already has a zero-free consequence. The forward implications below do not invoke the conjectures encoded on the right.

### A polynomial bound forces elliptic RH

**PROVED.** Write $`a_j(t)=|A[j(t)]|`$. The proof of (7) applies with $`h`$ replaced by $`a_j(t)`$ without assuming $`A`$ finite. Indeed there are exactly $`a_j(t)`$ lifts per local character by the split subgroup construction. Each passing restriction has $`|B_q|/i_q`$ extensions, and the remainder is the same lattice count. Thus uniformly for $`U\le t\le U+1`$
```math
\frac{b_0D^{[j]}_{q(t)}(X)}{\sqrt2\,q(t)N(X)}
 =\frac{bR}{\sqrt2\,d^2(e^\gamma U)^r}
 \frac{a_j(t)}{\mathcal P(t)}(1+O_E(U^{-1/2})). \tag{18}
```
This is independent of RH. If $`\mathcal F_j(U)\ll_E U^C`$, then $`a_j(t)\ge1`$ gives
$`\int_U^{U+1}\mathcal P(t)^{-1}dt\ll_E U^{C+r}`$.
By Jensen,
```math
\int_U^{U+1}\log\mathcal P(t)\,dt\ \ge -O_E(\log(2+U)).
```
The difference of $`\log\mathcal P`$ and the sharp prime-power sum $`S`$ of §5 is bounded independently of RH, by Hasse, absolute summability of exponents at least three and the bounded sum of $`1/p`$ on $`e^{t/2}<p\le e^t`$. Choose $`C_1`$ so that
```math
H_1(U)=C_1(1+U)+\int_U^{U+1}S(t)\,dt\ge0
 \quad(U\ge0).
```
For real $`z>1/2`$ its Laplace transform is
```math
\mathscr H(z)=C_1(z^{-1}+z^{-2})
  +\frac{e^z-1}{z^2}\log L(E,1+z)-B(z),\qquad
 B(z)=\int_0^1 e^{zv}\int_0^v e^{-zt} S(t)\,dt\,dv .
```
Indeed $`\int_0^\infty e^{-zt}S(t)dt=\log L(E,1+z)/z`$ by absolute convergence. Substitute $`t=U+v`$ for $`0\le v\le1`$ to get the formula. The correction $`B`$ is entire.

Suppose the abscissa of convergence $`\sigma`$ of $`\mathscr H`$ is positive. In $`\Re z>\sigma`$, solving this formula for the logarithm gives a holomorphic function $`J(z)`$, since $`e^z-1\ne0`$ there. By analytic continuation $`\exp J(z)=L(E,1+z)`$, and $`J`$ is real on the real interval $`z>\sigma`$. If $`L(E,1+\sigma)=0`$ then $`J(z)\to-\infty`$ as real $`z\downarrow\sigma`$, contradicting $`\mathscr H(z)\ge0`$ because the coefficient of $`J`$ is positive and the other terms are regular. Otherwise a local logarithm continues $`\mathscr H`$ across $`\sigma`$, contradicting positivity as follows. For $`z_0>\sigma`$ close enough to $`\sigma`$ that continuation gives a Taylor disk about $`z_0`$ reaching left of $`\sigma`$, expand $`\mathscr H(z_0-w)`$. The coefficients are $`\int_0^\infty H_1(U)e^{-z_0 U}U^k\,dU/k!\ge0`$. For some real $`w>z_0-\sigma`$ within that disk the series converges, so by monotone convergence the Laplace integral converges at $`z_0-w<\sigma`$, a contradiction. This is Landau's argument.

Consequently $`\mathscr H`$ converges on $`\Re z>0`$, and the same exponential identity makes $`L(E,1+z)`$ zero-free there. The completion has no poles or zeros from the gamma factor in that half-plane. The classical modular functional equation now gives elliptic RH.

### The order growth and the leading coefficient

**PROVED.** With elliptic RH established or assumed, apply (8) with **analytic** rank $`\rho`$. Define
```math
K=\frac{bR\,e^{\gamma(\rho-r)}}{d^2c_\rho}>0 .
```
Since $`a_j(t)`$ is nondecreasing, (18), (8), and $`(t/U)^\rho=1+O_E(1/U)`$ give
```math
(1-o_E(1))K U^{\rho-r} a_j(U)
 \ \le\ \mathcal F_j(U)\ \le\
 (1+o_E(1))K U^{\rho-r} a_j(U+1). \tag{19}
```
Here the errors can be chosen nonnegative and are independent of the values of $`a_j`$. We used positivity to take the endpoint bounds **before** averaging, so no uniform bound on $`a_j`$ was presumed.

For $`j=m_+`$, polynomial growth of (17) now forces polynomial growth of $`a_j(U)`$. Every class is torsion, since a closed point on its torsor gives a splitting field of finite degree and restriction followed by corestriction multiplies by that degree. A class of order $`n`$ gives $`a_j(2\log n)\ge n`$ by its $`n`$ distinct multiples. This contradicts any polynomial bound in $`2\log n`$ along unbounded orders. Bounded orders imply finiteness by finite descent. Conversely for finite $`A`$, $`a_j(U)=h`$ eventually for either $`j`$, by cofinality. Under RH, (19) then gives exactly
```math
\mathcal F_j(U)\sim K h U^{\rho-r}. \tag{20}
```
This proves the first row, and the integrality of $`\rho-r`$ proves the second.

For the third row, suppose $`\mathcal F_j(U)\to L_0\in(0,\infty)`$, now allowing the original $`m`$ as well. RH follows as above. The lower inequality at $`U`$ and upper inequality at $`U-1`$ squeeze
$`a_j(U)\sim (L_0/K) U^{r-\rho}`$.
In particular $`a_j(U+1)/a_j(U)\to1`$. This ratio is a positive integer because the subgroups are nested. It is eventually one, so $`a_j`$ stabilizes by monotonicity. Cofinality gives finite $`A`$, and the asymptotic forces $`\rho=r`$. Conversely use (20). When $`\rho=r`$ the constant in (20) is $`h/M_E`$, proving the last row.

**OPEN.** This converse verifies the precise strength of the finite counting problem. Given the three December inputs one already has the first three rows. No step above proves the value one independently. The sharp pointwise analogue of (8) is also not supplied by the mean-square argument. In (10) it would require $`g(t)=o(t)`$, whereas the uniform bound proved here is $`O_E(t^2)`$.
