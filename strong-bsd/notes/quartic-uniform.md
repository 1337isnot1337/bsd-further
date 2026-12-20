# Quadratic divisors with a growing set of split places

Calculation extending

[`quartic.md`](quartic.md)
[`divisor-count.md`](divisor-count.md)

We use their fixed genus-one curve $`C`$, degree-two line bundle $`L`$, Jacobian $`E`$, minimal differential and discriminant of the order of the divisor. The curve has points over every completion of $`\mathbb Q`$. We allow a fixed finite list of finite nonconstant maps $`g_i:X_i\to C`$ as in §1 of the quartic note. All constants below may depend on these fixed data. The additional input is the quantitative absolute parametric Subspace Theorem specified in §2. The application in §6 uses the finiteness and analytic assumptions of §5 of the divisor-count note.

## 1. Statement

Fix a finite base set $`S_0`$ of primes containing every bad prime of $`E`$, and fix a single basis of sections as in §2 of the divisor-count note over $`\mathbb Z[1/S_0]`$. This basis works for every $`S\supseteq S_0`$. Write $`F`$ for its discriminant quartic, $`P=\prod_{p\in S}p,\ s=|S|`$, and
```math
k_{2,S}=\frac1{4\zeta(2)}
                    \prod_{p\in S}\frac{p}{2(p+1)},\qquad
       V_S=\Omega_E\prod_{p\mid N_E}c_p(E)
                    \prod_{p\in S}\frac{n_p}{p}
```
with the good and bad $`n_p`$ of the divisor-count note.

Count irreducible quadratic divisors in the pencil that split over $`\mathbb R`$ and every $`\mathbb Q_p`$ for $`p\in S`$, with $`\sqrt{\Delta^S}\le B`$, requiring in addition that all $`g_i^*D`$ be irreducible and reduced. No local separation or splitting condition on the higher covers is imposed. For $`B\ge2,\ P\le B`$ and fixed $`\epsilon>0`$, the count satisfies
```math
\boxed{\displaystyle
          N_S(B)=k_{2,S} V_S B
                   +O_\epsilon\big((BP)^\epsilon B^{2/3}P^{1/3}\big).}       \tag{1}
```
For every fixed $`\delta>0`$ this saves a power relative to the main term when $`P\le B^{1-\delta}`$. Indeed each good-prime factor $`n_p/(2(p+1))`$ is bounded above and below by positive absolute constants by Hasse. For every fixed $`C_1\ge1`$, $`C_1^s\ll_\epsilon P^\epsilon`$, since all sufficiently large primes satisfy $`C_1\le p^\epsilon`$. In particular $`(k_{2,S}V_S)^{\pm1}\ll_\epsilon P^\epsilon`$.

For a primitive pair $`z=(x,y)`$ up to simultaneous sign let $`H=\max(|x|,|y|)`$, $`W=S\cup\{\infty\}`$ and $`b_v=|F(z)|_v/\|z\|_v^4`$, using local max norms. The quartic is squarefree by the degree-two branch calculation. Exclude $`F(z)=0`$ throughout. The height condition is
```math
H^4\prod_{v\in W} b_v\le B^2 .                           \tag{2}
```
Splitting is the square test on $`F(z)`$ at each place of $`W`$.

## 2. Heights above $`B^2`$

The precise input used here is the following fixed-data consequence of the absolute parametric Subspace Theorem of Evertse and Ferretti, *A further improvement of the Quantitative Subspace Theorem*, Theorem 2.1, Annals of Mathematics 177 (2013), 513–590. The local discussion identifying this theorem is at lines 425–434 of

[Absolute / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex)

Fix a number field $`K`$, a finite collection of linear forms over $`K`$ in two variables, and $`0<\delta_0<1`$. At each place $`w`$ choose two forms from this collection of determinant one, using the coordinate forms off a finite set. Use weights $`c_{1,w}=-c_{2,w}`$, zero off a finite set, with $`\sum_w\max_i c_{i,w}\le1`$. Normalize $`|\cdot|_w`$ by the local degree divided by $`[K:\mathbb Q]`$. For each choice of forms and weights, the nonzero $`z\in K^2`$ satisfying
```math
\prod_w \max_i\left( |L_{i,w}(z)|_w\, Q^{-c_{i,w}}\right)
                         \le Q^{-\delta_0}
```
for some $`Q`$ above a fixed threshold lie in a union of a bounded number of proper subspaces. The maximum here is over the weighted entries. Both the threshold and the number bound depend only on the fixed data. This is the uniformity in the theorem used below. The local determinants equal one, and the number of distinct forms and the height of their nonzero determinants are bounded by the fixed collection. The finite sets of places do not enter these two bounds.

Take $`K`$ a splitting field of $`F`$. At $`w\mid v\in W`$ we can choose
```math
(L_{1,w},L_{2,w})=(x-\alpha y,y)
                       \quad\text{or}\quad(y,-x)
```
from the four roots, using the second option for a root at infinity. Put $`d_w=[K_w:\mathbb Q_v]/[K:\mathbb Q]`$. The choice can be made so that
```math
|L_{1,w}(z)|_w\le
      (C_v\|z\|_v\min(1,b_v))^{d_w},\qquad
 |L_{2,w}(z)|_w\le\|z\|_v^{d_w}.
```
Indeed off a fixed finite exceptional set the factors have integral coefficients, unit scalar prefactor and distinct projective reductions over the splitting field. At most one factor is small on a normalized vector and $`C_v=1`$ suffices. At the remaining places simple roots and compactness give a fixed constant, which can be taken uniform over the finitely many $`w\mid v`$. We have $`\prod_v C_v\ll_F 1`$.

If $`H\ge B^2`$, (2) gives
```math
\sum_{v\in W}\lambda_v\ge3,\qquad
       \lambda_v=\max(0,-\log b_v/\log H).
```
Put $`r=s+1`$. Choose nonnegative integers $`m_v\le\lfloor 2r\lambda_v\rfloor`$ with sum $`5r`$, possible by rounding down and decreasing entries. The number of tuples is at most $`\binom{6r-1}{r-1}\le 2^{6r}`$. Write $`a_v=m_v/(2r)`$. At each $`w\mid v\in W`$ set
```math
c_{1,w}=-2d_w a_v/5,\qquad c_{2,w}=-c_{1,w},\qquad Q=H^{5/4}.
```
Use weight zero and coordinate forms elsewhere. Now $`\sum_w\max_i c_{i,w}=1`$. At places above $`W`$ both weighted entries are bounded by $`(C_v\|z\|_v H^{-a_v/2})^{d_w}`$. Thus the twisted height is at most
```math
C_F H^{1-\sum_v a_v/2}= C_F Q^{-1/5}.
```
Above an $`F`$-dependent threshold this is at most $`Q^{-1/10}`$. For each tuple and each assignment of the forms the theorem with $`\delta_0=1/10`$ gives $`O_F(1)`$ lines, hence at most that many primitive rational directions. There are at most $`4^{[K:\mathbb Q]r}`$ assignments. The bounded heights below the theorem's threshold give $`O_F(1)`$ more directions. We obtain
```math
\#\{H\ge B^2\text{ satisfying (2)}\}
                        \ll_F C_2^s\ll_{F,\epsilon}P^\epsilon .     \tag{3}
```
This bounds the number of exceptional directions without any upper bound on their heights.

## 3. Valuation tuples and intermediate heights

Write $`e_p=v_p(F(z)),\ J=\prod_{p\in S}p^{e_p}`$. Negative $`e_p`$ are bounded below and possible only at fixed denominator primes. Over all tuples with those lower bounds, for every fixed $`\eta,\epsilon>0`$,
```math
\sum_J J^{-\eta}
             \ll_{F,\eta}\prod_{p\in S}(1-p^{-\eta})^{-1}
             \ll_{F,\eta,\epsilon} P^\epsilon .                     \tag{4}
```
The second estimate follows by separating the finitely many primes for which $`(1-p^{-\eta})^{-1}>p^\epsilon`$. For $`H\le U`$, the numerator of $`F(z)`$ in a fixed denominator is $`O_F(U^4)`$ and nonzero. Thus $`J\le C_F U^4`$. For $`U\le 2 B^2`$ there are $`O_\epsilon((BP)^\epsilon)`$ tuples by (4), taking $`\eta`$ small enough.

Fix $`1\le R\le B^2`$. In a dyadic interval $`L_0\le H<2L_0`$ between $`R`$ and $`B^2`$, take one valuation tuple. At a good prime outside the fixed exceptional set with $`e_p>0`$, primitive vectors in that shell approach one of at most four simple local roots. Within one root choice any two vectors have determinant divisible by $`p^{e_p}`$, by the unit projective chart. At a fixed exceptional prime the same holds with $`p^{\max(0,e_p-O_F(1))}`$, after separating fixed neighborhoods of the roots. This follows from the factorization near a simple root, and bounded valuations need no modulus. After at most $`O_F(C_3^s)`$ choices, distinct directions therefore have nonzero determinant of absolute value $`\gg_F J`$.

At the real place the allowed directions have $`b_\infty\le B^2 J/L_0^4`$. They lie in a bounded number of arcs of length $`O_F(\min(1,B^2J/L_0^4))`$ by simplicity of the real roots. Distinct directions have angular separation $`\gg_F J/L_0^2`$. The number per tuple and root choice is at most
```math
O_F\left(1+\frac{L_0^2}{J}\min(1,B^2J/L_0^4)\right)
               \ll_F 1+B^2/L_0^2 .
```
Combining with (3)–(4) and summing over $`O(\log(2B))`$ intervals, the entire tail above $`R`$ costs
```math
O_\epsilon\big((BP)^\epsilon(1+B^2/R^2)\big).        \tag{5}
```
Here and below we decrease intermediate small exponents before combining the estimates.

## 4. The main box and the square root of the modulus

For $`H\le R`$ keep tuples $`J\le C_F R^4`$ as in §3. At each $`p`$ separate the primitive projective directions of valuation $`e_p`$ with $`F(z)`$ a square into disjoint congruence balls. The following bounds hold uniformly.

* Outside the fixed exceptional set, which now includes 2, there are $`O(p)`$ balls per shell and their total primitive vector measure is $`O(p^{-e_p})`$. For $`e_p=0`$ take classes modulo $`p`$. For $`e_p>0`$ a simple root in a unit chart determines the direction modulo $`p^{e_p}`$. The next digit determines exact valuation and unit square class. This uses at most $`4p`$ balls modulo $`p^{e_p+1}`$.
* At the fixed exceptional primes there are $`O_F(1)`$ balls per shell, with measure $`O_F(p^{-e_p})`$ in total. For large valuations, factor the quartic locally as a simple linear factor times a function of constant valuation and constant unit square class. Only a fixed number of extra digits is needed, including at 2. Compactness handles each bounded valuation.

Each ball specifies a primitive linear congruence and a unit requirement on the chart coordinate. For one tuple the real region is
```math
H\le R,\qquad 0<F(x,y)\le B^2 J .                       \tag{6}
```
There are $`O_F(C_4^s P)`$ tuples of balls at these fixed valuations. Imposing the congruences and using inclusion-exclusion for the unit requirements gives a list of sublattices $`\mathcal D\subset\mathbb Z^2`$, with multiplicities, of size $`O_F(C_5^s P)`$. Write $`\lambda_{\mathcal D}`$ for the shortest nonzero Euclidean length.

For any such lattice and the region divided in length by $`d`$, the area divided by the lattice determinant has counting error
```math
O_F\big(1+R/(d\lambda_{\mathcal D})\big).
```
Indeed the spacing of lines parallel to a shortest vector is at least $`\sqrt3\,\lambda_{\mathcal D}/2`$ by lattice reduction. The slice consists of a bounded number of intervals and its length has total variation $`O_F(R/d)`$ by the algebraic boundary length estimate in §3 of the quartic note. Thus the errors along the lines and in the transverse Riemann sum have this bound. Möbius inversion for the content outside $`S`$ uses only $`d`$ prime to $`P`$, so division by $`d`$ preserves the local lattice conditions. There is no nonzero point when $`d>\sqrt2R/\lambda_{\mathcal D}`$. Summing the errors up to this bound and completing the density series gives total error
```math
O_F(R\log(2R)/\lambda_{\mathcal D}).
```
For the completion use $`\det\mathcal D\gg\lambda_{\mathcal D}^2`$, also when $`\lambda_{\mathcal D}>\sqrt2R`$ and only the area term remains.

To sum these errors, a nonzero vector of content $`c`$ lies in at most $`O_F(C_6^s(c,P))`$ lattices of the list. At $`p\nmid c`$ the congruence forces the chart coordinate to be a unit, so only one of the disjoint balls is possible. At $`p\mid c`$ use the bound $`O_F(p)`$ on all the balls. The inclusion-exclusion costs at most $`2^s`$. Hence for $`L_0\ge1`$,
```math
\#\{\mathcal D:\lambda_{\mathcal D}\le L_0\}
        \ll_F C_6^s L_0^2\sum_{c\ge1}\frac{(c,P)}{c^2}
        \ll_{F,\epsilon} P^\epsilon L_0^2 ,
```
using $`\sum_{a\mid P}1/a\ll_\epsilon P^\epsilon`$. Counting all lattices gives the alternative $`O_{F,\epsilon}(P^{1+\epsilon})`$. Splitting the dyadic sum at $`\sqrt P`$ gives
```math
\sum_{\mathcal D}\lambda_{\mathcal D}^{-1}
                            \ll_{F,\epsilon}P^{1/2+\epsilon}.
```
Summing also over valuation tuples by (4), the main box error is $`O_\epsilon((BP)^\epsilon R\sqrt P)`$.

## 5. Completing the measure

The main term computed in §4 is one half of the area with the corresponding local conditions, summed with their primitive vector measures and multiplied by $`\prod_{p\notin S}(1-p^{-2})`$. The half accounts for simultaneous signs. To remove the truncations, first consider real heights $`L_0\le H<2L_0`$ above $`R`$. The area at one tuple is at most $`O_F(L_0^2\min(1,B^2J/L_0^4))`$, and its finite measure is at most $`O_F(C_7^s/J)`$. For $`0<\eta<1/2`$ and $`u>0`$ use
```math
\sum_J J^{-1}\min(1,uJ)
                          \le u^{1-\eta}\sum_J J^{-\eta}.
```
By (4) the dyadic areas with finite weights sum above $`R`$ to $`O_\epsilon((BP)^\epsilon B^2/R^2)`$ for $`R\le B^2`$, taking $`\eta`$ small. Within $`H\le R`$ the omitted tuples $`J>C_F R^4`$ contribute $`O_\epsilon(P^\epsilon R^{-2+4\eta})`$ by (4). The full measure is exactly $`k_{2,S}V_S B`$ by (5)–(7) of the divisor-count note.

Finally the finitely many irreducibility conditions discard $`O(R)`$ directions in the main box by §4 of the quartic note. This estimate does not depend on $`S`$ since all local conditions can be dropped when bounding the exceptional parameter set. The other directions above $`R`$ were bounded without these conditions. Combining the errors gives
```math
O_\epsilon\big((BP)^\epsilon(1+R\sqrt P+B^2/R^2)\big).
```
Take $`R=B^{2/3}P^{-1/6}`$, which lies in the allowed range when $`P\le B`$. This proves (1).

## 6. The scales of the splitting comparison

Take $`B=B_T=\exp(\exp(3T))`$ and $`S=S(t)`$ the bad primes together with all primes through $`e^t`$, $`T\le t\le2T`$. The Chebyshev bound gives
```math
\log P\ll_E 1+e^{2T}=o(\log B)
```
uniformly. For any fixed data in (1) the relative error is $`O_\epsilon(B^{-1/3+\epsilon})`$ at these scales. This statement does not allow the covers to grow with $`T`$.

For the denominator in §5 of the divisor-count note take $`m=3`$. The residual quadratic system on $`E`$ has sum $`Q-P_0`$ for the rational points $`P_0,Q`$. Choose one representative $`R_i`$ of each class in $`M/2M`$, $`M=E(\mathbb Q)`$. If $`Q-P_0=R_i+2T_0`$, translation by $`T_0`$ carries the pencil of sum $`R_i`$ onto the desired pencil and preserves the local splitting conditions and the order discriminant outside $`S`$. The latter holds because translation extends to the good model. Thus only a fixed finite list of data is needed even when the points vary. Define $`D_3^{\rm raw}(B,S,t)`$ to be the weighted count with the order of the rational summand separated, before division by $`k_{2,S}B`$. With $`Z(t)`$ and the nonnegative weights of the divisor-count note, (1) gives
```math
D_3^{\rm raw}(B,S,t)=Z(t)^2 k_{2,S} V_S B
                                 (1+O_\epsilon(B^{-1/3+\epsilon})).
```

For a related numerator assume finiteness of $`A=\mathrm{Ш}(E)`$ and choose **one fixed** $`n`$ killing it. Use the finite family of covers and the labeled pullback count $`L_n^{\rm raw}(B,S)`$ from §5 of the quartic note. All primes dividing $`n`$ belong to $`S`$ for sufficiently large $`T`$. Let $`N_0(B,S)`$ count a second independent quadratic divisor in $`|2O|`$ with the same restrictions on splitting and discriminant, without pullbacks. Then
```math
\frac{L_n^{\rm raw}(B,S) N_0(B,S)}
      {\sqrt2\, k_{2,S} B\, D_3^{\rm raw}(B,S,t)}
         =\frac{|A|V_S}{\sqrt2\, Z(t)^2}
                       (1+O_\epsilon(B^{-1/3+\epsilon})).
```
This numerator counts ordered pairs from two pencils. It is a replacement producing the same limiting quotient as (9) of the divisor-count note. It does not count irreducible cubic divisors on the torsors. Under the analytic assumptions there, the smoothed logarithm of this simultaneous quotient has the same limit. Proving that the limit vanishes still requires a comparison beyond these volume estimates.

## 7. Recovering the point weights at small height

Use $`|2O|`$ on $`E`$ and the same set $`S(t)`$. Take primitive directions up to sign with $`\log H\le t/8`$ and $`F(z)\ne0`$. For all sufficiently large $`t`$, splitting at $`S(t)`$ and the real place is equivalent to splitting over $`\mathbb Q`$. Indeed choose a fixed positive integer $`c`$ with $`c^2F`$ integral. The positive integer $`c^2F(z)`$ has size $`O_F(e^{t/2})\le e^t`$, so all its prime divisors are in $`S(t)`$. Its valuations there are even by the square test. This also shows $`\Delta^{S(t)}=1`$ for these directions. No prime distribution theorem is needed for this step.

Let $`b_0`$ be the number of rational branch directions, and for $`a=1/3,2/3`$ put
```math
Z_a^*(t)=b_0+2\sum_z
               \exp\!\left(-\frac{\pi\log H(z)}{e^\gamma t^a}\right)
```
over the indicated small directions passing the local tests. The two points of every such divisor are rational. The branch directions correspond to $`E(\mathbb Q)[2]`$ and contribute once each. The logarithmic height $`\log H(z)`$ differs by $`O_E(1)`$ from the canonical logarithmic $`x`$-height of either point. Hence the bounded height change in the Gaussian costs relative error $`O_E(t^{-a})`$. The omitted canonical heights are at least $`t/8-O_E(1)`$, whose Gaussian tail is exponentially small in $`t^{1-a}`$ relative to the wider Gaussian sum. By Poisson summation in the Mordell–Weil lattice, with rank $`r`$, regulator $`R_E`$ and torsion order $`d`$,
```math
Z_a^*(t)=\frac{d(e^\gamma t^a)^{r/2}}{\sqrt{R_E}}
                          (1+O_E(t^{-a})),\qquad
       \frac{Z_{2/3}^*(t)^2}{Z_{1/3}^*(t)}
                        = Z(t)(1+O_E(t^{-1/3})).
```
The last expression recovers the point weight without rank in the definition. It uses the same local tests at much smaller height, allowing globally split divisors. It gives no estimate connecting the number of those directions to the volume at the large cutoff.

## Checks

For the lattice multiplicity step I enumerated projective congruence classes at $`p^j`$, $`p=2,3,5,7,11,13`$ and $`1\le j\le3`$. For all 3,024 nonzero vector and modulus pairs from the box $`[-6,6]^2`$, the number of incident classes was one for primitive vectors at $`p`$, equal to the $`p`$-part of the content below $`p^j`$, and equal to $`p^j+p^{j-1}`$ when the vector vanished modulo $`p^j`$. This tests the incidence calculation only. The quantitative theorem in §2 is an input, and the proof has not been formally verified.
