# Finite Selmer coverings, flat characters and pairs of lifts

Work following [`character-holonomy.md`](character-holonomy.md). We construct a finite groupoid from Selmer coverings and two choices of transport on their source torsors. It has flat characters obtained from the Poincaré lifts. An alternating trace of a complex of these characters gives the arithmetic expectation, including the torsion and component factors. For the distribution in (17) of that note, the two terms admit the same local test on pairs of distinct lifts modulo $`q^2`$ of one point modulo $`q`$. One uses the affine line and the other uses the torsors. The calculation does not identify an isomorphism of the two trace problems.

## 1. Level and finite covering data

Keep the positive rank $`r`$, ordered generators $`P_j`$ modulo torsion, integer $`b`$, normalized lifts $`W_{ij}`$ in the extensions $`G_i`$, and $`m,t,q`$ of the character note. In particular $`q`$ is a large prime of good reduction outside the fixed exceptional set, $`h_q=\#E(\mathbb F_q)`$, and $`T=E(\mathbb Q)_{\rm tors}`$ has order $`d`$. Choose $`n`$ divisible by the exponent of $`T`$ and by the exponents of all $`G_i(\mathbb F_q)`$. We can take a multiple of $`d(q-1)h_q`$ since $`\#G_i(\mathbb F_q)=(q-1)h_q`$. For a choice requiring no knowledge of the order of $`\mathrm{Ш}`$, one may also multiply by $`q!`$. Put
```math
A=E(\mathbb Q)/nE(\mathbb Q),\quad S_n=\operatorname{Sel}_n(E/\mathbb Q),
 \qquad
   g_n=\frac{\#\mathrm{Ш}(E)[n]\prod_p c_p(E)}{d^2}.
```
Then $`|A|=n^r d`$ and $`T`$ injects into $`A`$. Indeed if $`nP`$ is torsion then $`P`$ is torsion and $`nP=0`$. The Kummer sequence gives
```math
0\longrightarrow A\longrightarrow S_n
                \longrightarrow\mathrm{Ш}(E)[n]\longrightarrow0 .       \tag{1}
```
No finiteness beyond the finite-level Selmer group is needed here. Assuming finite $`\mathrm{Ш}`$, the indicated extra factorial makes $`g_n=g_E`$ for all sufficiently large $`q`$.

Use actual locally soluble $`n`$-coverings $`\pi:Y\to E`$ over $`\mathbb Q`$. Thus $`Y`$ is an $`E`$-torsor and $`\pi(y+P)=\pi(y)+nP`$. Their isomorphism classes are $`S_n`$. Indeed $`\pi^{-1}(O)`$ is an $`E[n]`$-torsor, and conversely extending its structure group to $`E`$ constructs the source $`Y`$ with its map. Local solubility of $`Y`$ is exactly the local Kummer condition. Automorphisms of a covering over $`E`$ are translations by $`E[n](\mathbb Q)=T`$. The class of the source is the image of the covering in (1).

At each bad finite prime $`p`$, mark one element of
```math
\mathscr P_p(Y)=Y(\mathbb Q_p)/E_0(\mathbb Q_p),
```
where $`E_0`$ is the subgroup reducing to the identity component. This is a nonempty torsor for the group of rational components and has $`c_p(E)`$ elements. We will also allow an optional finite local marking functor $`\mathscr J(Y)`$ with constant cardinality $`j_q`$ and transport under equivariant isomorphisms of $`Y`$. A singleton suffices until §4.

## 2. Two transports and the mass

Define $`\mathscr X_n(\mathscr J)`$ as follows.

* Objects are the coverings with the preceding component and local marks.
* An arrow from $`(Y,\pi)`$ to $`(Y',\pi')`$, with their marks understood, consists of two transports $`f,g`$. The first is an $`E`$-equivariant isomorphism $`f:Y\to Y'`$ carrying all marks, with
```math
\pi'\circ f=\pi+u,\qquad u\in T .
```
The second is an arbitrary $`E`$-equivariant isomorphism $`g:Y\to Y'`$, taken modulo translation by $`nE(\mathbb Q)`$. No mark condition is imposed on the second transport.
* Compose the two transports separately. Quotienting the second by $`nE(\mathbb Q)`$ is compatible with composition by equivariance.

This is an essentially finite groupoid. As usual choose a finite skeleton for sums. Its mass, defined as the sum of reciprocal automorphism orders over the isomorphism classes, is exactly
```math
\boxed{\,|\mathscr X_n(\mathscr J)|=j_q g_n.\,}       \tag{2}
```
To verify (2), start with the unmarked covering groupoid over $`E`$, of mass $`\#S_n/d`$. Adding the marks multiplies this by $`j_q\prod c_p`$. This holds even for a nonfree action on the marks since the orbit-stabilizer sum on a finite set of size $`h`$ under a group of order $`d`$ is $`h/d`$. Allowing the torsion translation $`u`$ in the target replaces this groupoid by its quotient under the $`T`$-action $`\pi\mapsto\pi+u`$, leaving the source and all marks untouched. This divides mass by $`d`$. In fact the action on unmarked isomorphism classes is free since an isomorphism between $`\pi`$ and $`\pi+u`$ would give $`nP=\pm u`$ with $`P\in E(\mathbb Q)`$, so $`u=0`$.

For each first transport, the second transports are a torsor for $`A`$. More precisely the unique translation taking $`f`$ to $`g`$, modulo $`nE(\mathbb Q)`$, defines
```math
\rho(f,g)=g-f\ \in A .
```
It is additive under composition and induces a surjection from every automorphism group onto $`A`$ by using $`f=\mathrm{id}`$. Hence the second transport leaves the isomorphism classes unchanged and multiplies each automorphism order by $`|A|`$. Combining the factors gives $`j_q\#S_n\prod c_p/(d^2|A|)`$, which is (2).

The two transports have distinct roles. Equivalently one can pair the marked covering modulo target torsion translation with an independent $`E`$-torsor of the same class in $`\mathrm{Ш}(E)[n]`$, whose arrows are taken modulo $`nE(\mathbb Q)`$. There is no chosen identification of the two torsors in this description. A full subgroupoid is obtained by taking that second torsor to be $`Y`$ itself, giving exactly the construction above. The map $`\rho`$ also makes the extra factor transparent. The groupoid is the product of the groupoid of the first transports and $`BA`$, the one-object groupoid with automorphism group $`A`$. This extra transport and the quotient by target translations are choices of the construction. The bare groupoid of $`n`$-coverings over $`E`$ has a different mass and only the fixed group $`T`$ as inertia.

One can present the same arrows using the isogeny $`[n]`$. Take $`g:Y\to Y'`$, a translation parameter $`V\in E(\mathbb Q)`$, and $`u\in T`$, with $`\pi'\circ g=\pi+nV+u`$ and $`g-V`$ carrying the marks. Identify $`(g,V)`$ with $`(g+nR,V+nR)`$ for every $`R\in E(\mathbb Q)`$. Then $`f=g-V`$ and $`\rho=V\bmod n`$. Thus the character loop is the chosen rational lift of the target displacement after subtracting $`u`$.

## 3. Genuine flat characters and a finite complex

The free part basis determines homomorphisms
```math
\lambda_i:A\longrightarrow G_i(\mathbb F_q)/\{\pm1\},
      \qquad
   \lambda_i\left(\sum_j u_j P_j+T_0\right)=
      \sum_j u_j\,\operatorname{red}_q([m]W_{ij})\pmod{\{\pm1\}},
        \qquad T_0\in T .
```
They are well-defined by the exponent condition on $`n`$, and signs in the normalized lifts disappear. Here $`\{\pm1\}`$ lies in the torus of $`G_i`$. One can take $`b`$ divisible by the exponent of $`T`$ as well, in which case the formula is exactly the normalized lift of $`[mb]P`$ modulo signs for every $`P\in E(\mathbb Q)`$. Indeed sums of normalized lifts still have all finite log norms zero and such lifts are unique up to a rational unit, by §2 of [`rational.md`](rational.md).

Before the sign quotient, after a choice of lifts these are local Kummer evaluations. For the connected semiabelian $`G_i`$ over $`\mathbb F_q`$,
```math
G_i(\mathbb F_q)/nG_i(\mathbb F_q)
             \simeq H^1_{\rm fppf}(\mathbb F_q,G_i[n])
```
by the Kummer sequence and Lang's theorem. This applies also when $`q\mid n`$. The left side is $`G_i(\mathbb F_q)`$ by the choice of level. No claim that the lifting homomorphism on rational points is a splitting of the extension as an algebraic group is needed.

For characters under law (2) of [`character-holonomy.md`](character-holonomy.md) the $`\chi_i`$ have a common even torus restriction. Thus $`\varphi_i=\chi_i\lambda_i`$ are characters of $`A`$. On $`\mathscr X_n(\mathscr J)`$ the rank-one local system $`\mathcal L_i`$ sends an arrow to multiplication by $`\varphi_i(\rho(f,g))`$. Its holonomy on the canonical loop
```math
\gamma_j=(\mathrm{id},\text{translation by }P_j)
```
is $`\chi_i(\operatorname{red}_q([m]W_{ij}))`$. These loops commute and form natural automorphisms of the identity functor. They are available at every marked covering even when no nontrivial translation preserves the marks.

There is a two-term complex of local systems on $`\mathscr X_n(\mathscr J)`$,
```math
\underline{\mathbb C}^{\,r}
       \xrightarrow{\ \partial\ }
             \bigoplus_{i=1}^r\operatorname{End}(\mathcal L_i),
  \qquad
   e_j\longmapsto
   \big(\mathrm{id}_{\mathcal L_i}
                  -\operatorname{Hol}_{\gamma_j}(\mathcal L_i)\big)_{i=1}^r .
                                                               \tag{3}
```
The target lines have canonical bases given by the identity. The differential is the evaluation of the degree-one group boundary $`1-[P_j]`$ in the $`r`$ characters, with this sign convention. Its determinant makes sense also on the singular fibers of the differential. It is exactly
```math
\det\partial=\det\big(1-\chi_i([m]W_{ij})\big)
                      =(i_{\rm c}bmt)^r\det D                    \tag{4}
```
in the notation of the character note, with reduction at $`q`$ understood.

For a trace description that retains the local systems themselves, on $`\mathscr X_n(\mathscr J)^r`$ take the finite graded complex with zero differential
```math
\mathcal V=\bigoplus_{\sigma\in S_r^{\rm perm}}
      \left(\boxtimes_{j=1}^r
            (\underline{\mathbb C}\oplus\mathcal L_{\sigma(j)}[1])\right)
                    [\operatorname{parity}(\sigma)] ,
```
where $`S_r^{\rm perm}`$ denotes the permutations. At the diagonal object $`(x,\ldots,x)`$, the supertrace of $`(\gamma_1,\ldots,\gamma_r)`$ equals $`\det\partial_x`$ by expansion over permutations. In particular the character determinant is an actual flat supertrace on a finite groupoid of Selmer data. The mass integral is over the diagonal objects with their original automorphism orders, not the product groupoid's orders. Equations (2) and (4) give
```math
\boxed{\displaystyle
    \frac1{(i_{\rm c}bmt)^r}
       \sum_{[x]\in\pi_0\mathscr X_n(\mathscr J)}
          \frac{\det\partial_x}{\#\operatorname{Aut}(x)}
         =j_q g_n\det D.}                                       \tag{5}
```
This is a finite complex on Selmer data with an ordered evaluation on selected loops. It is not a calculation of the torsion of the usual unmodified global Selmer cochain complex. In particular (3) retains only selected degree-one boundary evaluations. The entire positive-degree group cohomology of a finite group with complex coefficients vanishes by averaging.

## 4. The same local test on two smooth curves

Take a smooth proper model of $`Y`$ over $`\mathbb Z_q`$ using a local point of $`Y`$ to identify it with $`E`$. Any two identifications differ by a translation by an element of $`E(\mathbb Q_q)`$, which extends over $`\mathbb Z_q`$ by good reduction and properness. Hence the model is independent of this choice up to the canonical transition maps, and all first transports extend. In particular
$`\#Y(\mathbb F_q)=h_q`$. The invariant differential $`\omega`$ of the minimal model of $`E`$ gives a nowhere vanishing differential on $`Y`$ independent of the chosen translation.

For $`Z=Y`$ or $`Z=\mathbb A^1_{\mathbb Z_q}`$, with differential respectively $`\omega`$ or $`dx`$, let
```math
\mathscr J^\times(Z)=
  \{(z_1,z_2)\in Z(\mathbb Z/q^2)^2:
       z_1=z_2\bmod q,\quad z_1\ne z_2\bmod q^2\}.
```
The fiber of reduction at any $`\bar z`$ is a torsor for
$`T_{\bar z}Z\otimes(q)/(q^2)`$. Taking the difference $`z_2-z_1`$ in this torsor, using $`q`$ as the generator of the square-zero ideal and pairing with the differential, gives a well-defined nonzero tangent coordinate $`a\in\mathbb F_q^\times`$. On the affine line it is just $`(z_2-z_1)/q\bmod q`$. It is preserved by the first transports of the marked torsors. For each $`a`$ separately there are
```math
\#\mathscr J_a(Y)=q h_q,\qquad
    \#\mathscr J_a(\mathbb A^1)=q^2 .                              \tag{6}
```
Indeed the first lift has $`q`$ choices over each special fiber point, and its companion is then uniquely determined.

Use the unchanged probability law of §2 of the character note. For any function $`K`$ on $`\mathbb R/\mathbb Z`$, use the same local weight $`K(a/q)`$ and normalization $`q^{-3}`$ on both spaces of pairs. On the affine line take the trace $`\chi([a]\Theta_q)`$, where $`\Theta_q`$ is the group-ring modular symbol in that note. On the torsors take the flat supertrace (4) with normalization $`(bm)^{-r}`$. Define
```math
\begin{split}
 \mathscr T_{n,q}(K)=
   \frac{1}{q^3(i_{\rm c}t)^r}\mathbb E_q
     \left[
       \sum_{z\in\mathscr J^\times(\mathbb A^1)}
               K(a_z/q)\chi([a_z]\Theta_q)\right.\\
      \left.\hspace{20mm}
        +\frac{1}{(bm)^r}
          \sum_{[x]\in\pi_0\mathscr X_n(\mathscr J^\times)}
            \frac{K(a_x/q)\det\partial_x}{\#\operatorname{Aut}(x)}
      \right] .
\end{split}                                                       \tag{7}
```
Now $`U_q(K)=q^{-1}\sum_{a\ne0}K(a/q)[a]`$. Applying (5) at each fixed tangent coordinate and using (6) gives the exact equality
```math
\boxed{\displaystyle
  \mathscr T_{n,q}(K)=
    \frac{\mathbb E_q\chi(U_q(K)\Theta_q)}{(i_{\rm c}t)^r}
       +g_n\frac{h_q}{q}\operatorname{aug}U_q(K)\,
                                  \mathbb E_q\det D .}           \tag{8}
```
Thus the finite distribution on the left of (17) of [`character-holonomy.md`](character-holonomy.md) is exactly the sum in (7) for finite $`\mathrm{Ш}`$ and sufficiently divisible $`n`$. More explicitly, (3) and (14) there give in $`H^{-s}`$, $`s>3/2`$,
```math
\mathscr T_{n,q}\ \longrightarrow\
 \frac{C_E}{\Omega_E}\delta_0+
          \left(g_E R_E-\frac{C_E}{\Omega_E}\right)dx .
```
For $`K(x)=1-\cos(2\pi x)`$, the augmentation is exactly one and $`K(0)=0`$, so the limit is $`g_ER_E-C_E/\Omega_E`$. The arithmetic term in (8) comes from a mass integral on finite Selmer data, for each individual $`q`$, before taking this limit.

There is also a direct interpretation of the integer $`q^2 h_q`$ in (19) of that note. Mark one point of $`Y(\mathbb Z/q^3)`$, allowing all lifts. The cardinality is $`q^2 h_q`$ by two smooth lifting steps. Equation (5) gives
```math
\sum_{[x]}\frac{\det\partial_x}{\#\operatorname{Aut}(x)}
           =g_n q^2 h_q\det(1-\chi_i([m]W_{ij})).
```
The $`q^3`$ entries of the analytic integral operator $`V_q`$ can likewise be indexed by the three digits of $`\mathbb A^1(\mathbb Z/q^3)`$, using the specified map of digits to a multiplicative residue. This last map is an added choice of test. Formula (7) instead uses an intrinsic difference of two lifts.

## 5. What happens under a nonconstant local coordinate change

One possible comparison in (7) would map a tangent coordinate from the elliptic curve to the affine line using a rational function. The multiplicative factor contributed by its derivative has a particularly small analytic expectation. Here is a quantitative test, restricted to such a change of the multiplicative character argument.

For each $`q`$ take a multiset $`\mathcal R_q`$ of nonzero residues, of cardinality $`\gg q`$ and multiplicities $`O(1)`$. For a fixed smooth $`K`$ one has
```math
\boxed{\displaystyle
  \frac{1}{(i_{\rm c}t)^r}
   \mathbb E_q\!\left[
    \chi(U_q(K)\Theta_q)
       \frac1{\#\mathcal R_q}\sum_{\lambda\in\mathcal R_q}
                           \chi(\lambda)\right]
          = O_{E,K,\epsilon}(q^{-1/4+\epsilon}).}                 \tag{9}
```
The implied constants also depend on the multiplicity and size bounds. The same conclusion holds with $`\chi(\lambda)^{-1}`$. To prove it, use the Fourier expansion of $`K`$, with absolutely summable coefficients. On a mode $`e_j`$ with $`q\mid j`$ the expression is zero by the zero augmentation of the symbol in positive rank. For $`q\nmid j`$, averaging the Poincaré extensions first leaves the prime part of the weight only. Its expansion has $`q^{o(1)}`$ monomials $`\chi(c)`$ with coefficients of absolute value at most one before integration in $`u`$. By the uniform even-character calculation in §7 of the character note a single such monomial, with the extra $`\chi(\lambda)`$, contributes
```math
2(-1)^r A_q(N|j|/(c\lambda)).
```
Here $`N`$ is the conductor. As $`\lambda`$ varies these arguments still have bounded multiplicity. The additive symbol estimate (2) of [`symbols.md`](symbols.md) therefore bounds their mean absolute value by
```math
O_{E,\epsilon}\left(q^{-1/4+\epsilon}
            +\frac1q\sum_{1\le l\le q/2}\frac{\mathrm d(l)}{\sqrt l}\right).
```
This bound is uniform in $`j,c`$. The second term is $`O(q^{-1/2}\log q)`$. Absorb the monomial count and $`t^{-r}`$ by decreasing the auxiliary exponent, proving (9).

For example, use the integral $`x`$-coordinate on a local trivialization of $`Y`$. At points with nonzero finite derivative, the affine tangent label becomes $`(dx/\omega)(\bar y)\,a`$. The rational function $`dx/\omega=2y+a_1x+a_3`$ on the chosen Weierstrass model has a pole of order three at $`O`$. Thus its nonzero finite values on the smooth special fiber, counted with multiplicity over rational points, meet the hypotheses of (9) for large $`q`$. More generally the same holds for derivatives of bounded positive degree. Consequently transporting just the character argument in the affine trace by this rule, and averaging over the rational special fiber, loses the leading analytic term. This does not cover a map which simultaneously changes the law, the test $`K`$, or the trace itself.

## 6. An exact finite isogeny comparison in mixed bases

There is an isogeny comparison of the two terms in (8) before passing to the limit. It uses compatible mixed choices of row points and column loops on the two curves. It need not identify the original two tests formed from unrelated bases and sections.

Let $`f:E\to E'`$ be an isogeny with dual $`\widehat f:E'\to E`$. Choose bases $`P_i,P_j'`$ modulo torsion, and write $`U,V`$ for the matrices of $`f,\widehat f`$ on the free lattices, in column notation. Orient the two bases with positive $`\det U,\det V`$, possible since $`VU=(\deg f)I`$. For the two height matrices $`B,B'`$, functoriality of the canonical pairing gives
```math
B V= U^{\mathsf T}B',\qquad
        R_E\det V=R_{E'}\det U .                                 \tag{10}
```
For instance $`U^{\mathsf T}B'U=(\deg f)B`$ and $`UV=(\deg f)I`$ imply both identities. The period normalization is the full real period on both sides.

Use the mixed choices
```math
\begin{array}{c|cc|c}
         &\text{row points}&\text{column loops}&
                      \text{determinant divisor}\\ \hline
       E &P_i &\widehat fP_j'&\det V\\
       E'&fP_i&P_j'&\det U .
   \end{array}                                                   \tag{11}
```
For each row the extension $`G_i'`$ attached to $`fP_i`$ on $`E'`$ is the pullback $`\widehat f^*G_i`$ by duality of the Poincaré bundle. The comparison map $`G_i'\to G_i`$ is the identity on the torus. At every place the local logarithmic norm pulls back to the corresponding logarithmic norm. Indeed their difference is a continuous homomorphism trivial on the torus, hence factors through the compact group $`E'(\mathbb Q_v)`$ and vanishes. Choose a common $`b`$ sufficient for both systems. Normalized rational lifts $`W_{ij}'`$ of $`bP_j'`$ in $`G_i'`$ therefore map to normalized lifts $`W_{ij}`$ of $`b\widehat fP_j'`$ in $`G_i`$, up to torus signs which may be removed by choice. For computing the characters only even restrictions are used.

Take the sections used in (2) of the character note first on $`E`$, evaluated at $`mb\widehat fP_j'`$, and pull them back to $`E'`$ at $`mbP_j'`$. Their real norms remain bounded. For example a compact cover for the first set of sections pulls back to one for the second, and the rational torus quotients agree:
```math
w_{ij}'=w_{ij}
```
using matching signs. The rational log heights are $`O(m^2)`$ as before since the column points are fixed rational points before scaling. This works on a common cofinite set of good primes.

The same law (2) is used with the indicated rows, sections and column points on each side. Each set of column points is independent modulo torsion. Thus the proof of conditional character orthogonality in §2 of the character note applies separately. In particular the two laws have exactly the same marginal on $`(\chi,u)`$, and, conditional on those variables, every character monomial of exponents $`|e_{ij}|\le 2`$ in the lifted points has on both sides the same moment
```math
\prod_{ij}\left(1-\frac{|e_{ij}|}{J+1}\right)
                     \chi\left(\prod_{ij} w_{ij}^{e_{ij}}\right).
                                                               \tag{12}
```
Here $`J`$ is the section cutoff of the character note. The orthogonality is exact once $`q`$ is sufficiently large. There is no requirement that $`\widehat f`$ be surjective on $`\mathbb F_q`$-points or that its degree be invertible modulo $`q-1`$. In particular (12) gives equality of the expected mixed determinants at finite $`q`$. The argument also gives equality after inserting any common bounded function of $`(\chi,u)`$.

Form (7) on each side with the data (11), dividing just the determinant by its indicated divisor. The column loop $`\widehat fP_j'`$ on $`E`$ uses the homomorphism on all of $`A`$ from §3, and its normalized lift is obtained by addition from the original generators. The construction on $`E'`$ uses the extensions of its specified row points. Take $`n`$ sufficiently divisible for both systems. Denote the resulting distributions by $`\mathscr T_{n,q,E}^{\rm mix}`$ and $`\mathscr T_{n,q,E'}^{\rm mix}`$. For finite $`\mathrm{Ш}`$ and $`n`$ divisible by the two exponents of $`\mathrm{Ш}`$, one has exactly
```math
\boxed{\displaystyle
       \Omega_E\,\mathscr T_{n,q,E}^{\rm mix}(K)=
       \Omega_{E'}\,\mathscr T_{n,q,E'}^{\rm mix}(K)}
                                                               \tag{13}
```
for every $`K`$ and every sufficiently large good $`q`$.

Indeed the analytic terms agree since $`\Omega_E\Theta_{q,E}=\Omega_{E'}\Theta_{q,E'}`$ for the common normalized newform, and the marginal law is the same. The two special fiber cardinalities $`h_q`$ agree. The classical Cassels isogeny formula, as recalled in lines 72–96 of [exact-low / build/sections/02-classical.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/02-classical.tex), gives
$`\Omega_E g_E R_E=\Omega_{E'} g_{E'} R_{E'}`$ under finiteness. Combined with (10) this says
```math
\frac{\Omega_E g_E}{\det V}
              =\frac{\Omega_{E'}g_{E'}}{\det U}.
```
Apply (12) to the determinants in (8). This proves (13), separately on each summand.

Finally, by the same real estimates as (3) of the character note the two mixed character matrices tend entrywise in mean square to $`BV`$ and $`U^{\mathsf T}B'`$, and the determinant estimate there applies without change to either fixed set of independent columns. Dividing the mixed determinants by their divisors therefore gives the original limiting regulators, by (10). The comparison is compatible with the desired absolute normalization, but the arithmetic and analytic summands agree across an isogeny independently. It does not identify them with each other.

One can evaluate this finite comparison under the original law with the original bases if one uses a conditional expectation for the mixed determinant. Put $`\xi_J=J/(J+1)`$. Conditional on the common $`(\chi,u)`$, its expectation before division by the indicated divisor is exactly
```math
\det\big(1-\xi_J\chi(w_{ij})\big).
                                                               \tag{14}
```
In fact every term of the determinant takes one factor from each row, and those rows are independent given $`(\chi,u)`$. Their single-entry moments are (12). The marginal on $`(\chi,u)`$ is identical to that under the original law with the original bases, so taking the outer expectation there gives the same finite value. The $`w_{ij}`$ in (14) are the mixed section quotients fixed above. This statement concerns evaluation of the expected value, and does not replace the Poincaré determinant in an integral augmentation congruence by a determinant of section quotients.

If desired (14) itself can be written as a rational multiple of a flat supertrace on the same groupoid. Enlarge $`n`$ to be divisible by $`(q-1)\det V`$. On $`E`$, assigning $`\chi(w_{ij})`$ to the mixed loops $`\widehat f P'_j`$ for fixed $`i`$ defines a character on their subgroup in $`A`$, trivial on any torsion intersection. Indeed any relation modulo the torsion image in $`A`$ has coefficient vector $`z`$ with $`Vz\in n\mathbb Z^r`$. Multiplication by the adjugate makes every coordinate of $`z`$ divisible by $`q-1`$. The same assertion on $`E'`$ follows directly for the basis loops. Extend the characters to $`A`$ by finite abelian duality, and use their pullbacks by $`\rho`$ in the complex of §3. Replace the even and odd lines there by $`J+1`$ copies of the trivial line and $`J`$ copies of the corresponding character line, respectively. The supertrace divided by $`(J+1)^r`$ is (14), independently of the chosen character extensions.

The construction leaves two separate questions. The extra transport in §2 realizes the character loops and contributes an explicit mass denominator. It does not arise here from an identification with a modular-symbol complex. Also, (8) alone gives no localization of its limiting distribution at the additive origin. Such localization, or an equivalent comparison of the two traces in (7), remains to be proved.
