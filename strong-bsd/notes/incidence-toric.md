# Recovering the local toric coefficient from its poles

We use the good-prime solution $`H`$ of [`incidence-recursion.md`](incidence-recursion.md) with the simultaneous normalization (17). **Assume that neither projection has a ramification point over $`\mathbb F_p`$.** This is stronger than good reduction. In particular, results in §§1–5 below need not apply to the pencil $`|2O|`$ which has a rational branch point.

The finite angular matrices of [`incidence-symmetrizer.md`](incidence-symmetrizer.md) give a meromorphic family on $`0<|q|<1`$ before normalization. We show that the normalization introduces no extra poles, give a reconstruction by rapidly convergent residues from the two known specializations, and compute the dependence of the local toric transform on the character. The transformed series here includes the sum over the first index in (4) of [`incidence-fibers.md`](incidence-fibers.md).

## 1. Coordinates and matrices

Use
```math
x=p^{-b},\quad y=p^{-(b+s-1)},\quad X=\sqrt p\,x,\quad Y=\sqrt p\,y,
 \quad A=q/Y^2,\quad B=X^2,\quad C=Y/X,\quad q=ABC^2,\quad \lambda=1/p .
```
The three reflections $`s_1,s_2,s_3`$ send
```math
Y\mapsto q/Y,\qquad X\mapsto1/X,\qquad (X,Y)\mapsto(Y,X)
```
respectively, leaving the other arguments unchanged. On angular functions use the basis of residue-pair values $`f`$ plus one tail coefficient $`g`$ on each pair reducing to the incidence curve, called an edge. For $`d=v_p(F(v,w))\ge1`$ its value is
```math
f+g\,\frac{(1-\lambda C)C^d-C(1-\lambda)}{C-1}.                 \tag{1}
```
The tail has zero mean on each edge in either variable. For $`d=0`$ the value is $`f`$. The pullback matrices for $`s_1,s_2`$ at $`t=A,B`$ respectively are
```math
f\mapsto \frac{1-\lambda/t}{1-\lambda t}P f
                         +t^{-1}(1-P)f,\qquad g\mapsto t^{-1}g,
```
where $`P`$ averages in the corresponding residue variable. For $`s_3`$ the pullback fixes the nonedge values and on each edge is
```math
M_3(C)=\frac1{1-\lambda C}
                 \begin{pmatrix}
                       C(1-\lambda)&\lambda(C-1)\\
                       C-1&1-\lambda
                 \end{pmatrix}.                                  \tag{2}
```
This uses the basis $`C L_C`$ in the symmetrizer note. Indeed $`C^d=[C(1-\lambda)+(C-1)C L_C]/(1-\lambda C)`$, and solving likewise for $`C^d C^{-1}L_{1/C}`$ gives the second column. We write $`M_1,M_2`$ for the two averaging matrices. The vector equation for a solution $`h`$ is $`h(z)=M_i(z_i)h(s_i z)`$ with $`z=(A,B,C)`$.

Write $`R_v,R_w`$ for the numbers of roots in the opposite coordinate modulo $`p`$. Each takes values in $`\{0,2\}`$. Let $`K_1`$ denote the edge indicator. The subspace
```math
f\in\operatorname{span}(1,R_v,R_w,K_1),
                         \qquad g\text{ constant on the edges}    \tag{3}
```
is preserved by all three matrices. For the first two use the two averages of $`K_1`$. For (2) use $`R_v=R_w=2`$ on every edge. The symmetrizer applied to the constant vector therefore belongs to this subspace, as does its scalar normalization.

## 2. The denominator

For nonzero $`X,Y`$ and $`0<|q|<1`$, set
```math
\mathcal D(X,Y;q)=
   \prod_{n\ge0}\prod_{m\in\mathcal R}(1-\lambda q^n m),\qquad
 \mathcal R=\left\{X^2,Y^2,\frac{q}{X^2},\frac{q}{Y^2},
             \frac YX,XY,\frac{qX}Y,\frac q{XY}\right\}.            \tag{4}
```
The eight entries are taken with multiplicity. The product converges normally on compact subsets. The monomials $`q^n m`$ are precisely the positive real roots in these coordinates. Indeed the group acts by permutations, inversions, and independent shifts by powers of $`q`$ on the two variables. The two end-node orbits give the even and odd shifts of each square or inverse square, and the middle-node orbit gives shifts of the four mixed monomials. Choosing the signs with nonnegative exponents in $`A,B,C`$ gives (4).

**Claim.** In the basis (1), $`\mathcal D H`$ is holomorphic throughout this domain.

We prove this by ruling out poles in $`q`$ alone. Use the sharper symmetrizer $`H^{\rm reg}`$ of §§3–4 of [`incidence-symmetrizer.md`](incidence-symmetrizer.md). Its only possible poles are the simple factors in (4). By formal uniqueness it is $`c(q)H`$ near the origin. Here $`c(0)=1`$, and $`c`$ converges near zero, for example by comparing one scalar component of the two analytic solutions along $`A=B=C=t`$, $`q=t^4`$. The scalar extends meromorphically to the punctured unit disk. To see this restrict $`B=\lambda`$ and compare the second angular mean with
```math
\left.P_w H\right|_{B=\lambda}
       =\frac{G_{\sqrt\lambda C}^*}
        {(1-\lambda^2)(1-\lambda C)(1-\lambda^2 C^2)
                           L(\sqrt\lambda C,q)} ,                 \tag{5}
```
where $`L`$ is (12) of the recurrence note. This right hand side is meromorphic by the explicit series in [`q-hahn.md`](q-hahn.md). Its denominators have no pole divisor in $`q`$ alone, since the scalar for $`h^*`$ is the product $`D(\sqrt p)=(q,\lambda^2 q^3;q^2)_\infty`$ of that note. To form a nonzero quotient use any residue coordinate of $`v`$ for which the right hand side is generically nonzero. It is nonzero initially by the leading coefficient. The quotient is meromorphic in $`C,q`$ and independent of $`C`$ near the initial domain, hence everywhere by meromorphic uniqueness. This gives $`c(q)`$ and a meromorphic continuation $`H=H^{\rm reg}/c`$. Formula (5) also holds with the two end nodes exchanged.

The third simple wall has known residues as well. At $`C=p`$ on an edge, the two components of $`(1-\lambda C)H`$ are equal by (2). The first component is
```math
\lambda^{-1}W(A/\lambda,B/\lambda),                       \tag{6}
```
where $`W`$ is the scalar on the right of (18) of the recurrence note with $`d\omega`$ removed. Indeed the integral of the first component on a residue pair uses mass $`\lambda^2`$, and the incidence measure on an edge has mass $`\lambda`$. The nonedge residues vanish. Formula (6) holds meromorphically by the initial weak identity and continuation. For the initial comparison one may expand near $`A=B=0`$ with $`C`$ bounded near $`p`$, clearing $`1-\lambda C`$. The simple root factors other than $`C`$ are nonvanishing there, and the symmetrizer converges normally after clearing this factor by the root-monomial estimates of its construction. Equivalently use the geometric tails of the fixed-index test integrals in §10 of the recurrence note. The product in (6) has no pole divisor in $`q`$ alone on $`0<|q|<1`$.

Suppose $`H`$ has a pole of order $`r>0`$ along $`q=q_0`$ in the punctured unit disk. The leading coefficient $`h=\left.(q-q_0)^r H\right|_{q=q_0}`$ is meromorphic in $`X,Y`$, satisfies the three homogeneous reflection identities at $`q_0`$, and has at most the denominator (4) there. We show it has no poles. On $`A=p`$ or $`B=p`$, the corresponding matrix has residue supported on the angular mean alone and takes its input at $`A=\lambda`$ or $`B=\lambda`$. Formula (5) and its transpose show that these residues vanish for $`h`$. On $`C=p`$ use (6) likewise. These arguments hold at generic points of the indicated curves on the fixed $`q_0`$ slice. For example on $`B=p`$ the transformed point has $`B=\lambda`$, and no other end root in that coordinate equals $`p`$ there since $`0<|q_0|<1`$.

For any other positive root write it as the pullback of a simple one along a reduced gallery, stopping immediately before crossing its wall. The product of intervening matrices is regular at a generic point of the given root-pole curve. In fact the preceding crossed roots are distinct positive roots. On the fixed $`q_0`$ slice their pole curves have no common component with this one: for parallel equal exponents a coincidence would require $`q_0^k=1`$ for a nonzero $`k`$, and for opposite exponents it would require $`q_0^k=p^2`$ for $`k>0`$. Different directions meet only in isolated points. This reasoning applies separately to the two signs of a square wall. Transport from the simple wall proves that the putative pole vanishes. Holomorphy at intersections follows by removing the distinct local factors from (4). Thus $`h`$ is holomorphic on $`(\mathbb C^\times)^2`$.

For fixed $`X`$ the four-letter translation is
```math
h(X,Y)=M_3(Y/X)\,M_2(Y^2)\,M_3(XY)\,M_1(q_0Y^2)
                                         h(X,q_0Y).             \tag{7}
```
This follows by applying $`s_3,s_2,s_3,s_1`$ in that order. At large $`|Y|`$ each $`M_3`$ is bounded and the two other matrices have norms $`O(|Y|^{-2})`$. Iterating to a fixed compact annulus gives decay at infinity faster than every power. At zero the single equation with $`M_1(q_0/Y^2)`$ and argument $`q_0/Y`$ gives the same conclusion. A holomorphic vector on the punctured line with this decay must vanish. This contradicts the choice of the leading pole coefficient. Thus there are no extra scalar poles. After multiplication by $`\mathcal D`$ all possible poles from $`c(q)`$ are removable also on the real-root loci, by divisibility of the holomorphic numerator by the corresponding powers of $`q-q_0`$. This proves the claim.

## 3. A series using only the two known specializations

For generic fixed $`X,q`$, take all nonzero roots $`r`$ in the $`Y`$-line of (4), ignoring the four factors independent of $`Y`$. With the residue of a vector taken componentwise one has
```math
H(X,Y)=\sum_r
                 \frac{\operatorname{Res}_{t=r}H(X,t)}{Y-r}.     \tag{8}
```
This is an explicit algorithm. For the root monomial $`m_*(Y)`$ taking value $`p`$ at $`r`$, use a shortest gallery as in §2. Compute the vector $`(1-\lambda m_*)H`$ at $`r`$ by multiplying the preceding matrices into the simple-wall value. For $`C=p`$ that value is (6) in both edge components. For a radial wall $`t=A`$ or $`B`$ at $`p`$, the first component is $`1-\lambda^2`$ times the corresponding mean (5) at the transformed argument and the tail component is zero. The required residue is this transported vector divided by $`-\lambda m_*'(r)`$. No scalar quotient of symmetrizers remains in this prescription.

To justify (8) choose exterior circles of radii $`R|q|^{-n}`$, with $`R`$ large enough for the bounds in (7) and avoiding the finitely many classes of pole radii modulo powers of $`|q|`$. The corresponding interior radii are $`|q|^{n+1}/R`$, also avoiding the classes by the same choice of $`R`$. On the exterior circles (7) gives a bound $`K^{n+1}|q|^{2n(n+1)}`$ for some $`K`$, by iterating to radius $`R`$. On the interior circles use $`s_1`$ to obtain the same type of bound. Apply the residue theorem to $`H(X,t)/(t-Y)`$ between these circles and let $`n`$ increase. For absolute convergence, the pole positions consist of finitely many geometric sequences on each end, with a square-root step for square walls. For generic $`X`$ the distinct poles are separated by a fixed positive fraction of their moduli outside a compact annulus, by separating the finitely many progressions modulo multiplication by $`q`$. On small relative circles about them the same iterated estimate applies. Cauchy's bound for each residue gives absolute convergence with Gaussian decay in the progression index. Formula (8) thus computes the normalized solution for all $`0<|q|<1`$, with the usual meromorphic interpretation at collisions and poles.

## 4. The toric coefficient

Fix $`v`$. The quadratic $`Q=F(v,\cdot)`$ is primitive with unit discriminant. Use the integral maximal-order identification and the measure of §1 of [`incidence-fibers.md`](incidence-fibers.md). Denote the full local correction by
```math
\mathcal U_\chi=\frac{M_b(H)}{L_bL_{b'}}
         =\sum_{i\ge0} A^i U_{p,i}(v,\chi;b,b'),\qquad b'=b+s-1.    \tag{9}
```
The series equality initially holds for small parameters in the absolute convergence region. The formulas below continue it with at most denominator (4). A different rational identification can add a character phase as in the fibers note.

If $`Q`$ is inert and $`f_\chi=0`$, the character is trivial on the entire compact torus. Its probability measure gives equal mass to each residue direction, and $`Q`$ has unit value on primitive directions. Thus
```math
\mathcal U_\chi=(1-x^2)(1-y^2)P_w f.               \tag{10}
```
If $`Q`$ is split, use a ratio $`t`$ of two maximal-order coordinates with norm form the product times a unit. The character of conductor zero has parameter $`\omega=\chi(p)`$ in this coordinate. Write
```math
\tau=\omega+\omega^{-1},\qquad E(t)=1-\tau t+t^2 .
```
Let $`f_u`$ be the average of $`f`$ over the $`p-1`$ residue directions excluding the two roots. Let $`f_e`$ be the common value at the two edges in this row of $`f`$, equal by (3). Set
```math
r_0=f_e-\frac{C(1-\lambda)}{C-1}g,\qquad
   r_1=\frac{1-\lambda C}{C-1}g .
```
Then for $`f_\chi=0`$ one has
```math
\boxed{\displaystyle
 \mathcal U_\chi=f_u E(x)E(y)
      +r_0(\tau x-2x^2)E(y)+r_1(\tau y-2y^2)E(x).}               \tag{11}
```
Indeed on the shell $`|v_p(t)|=n\ge1`$ the primitive norm valuation is $`n`$ and (1) gives $`r_0+r_1 C^n`$. Sum the geometric series with coefficients $`\omega^n+\omega^{-n}`$. The shell of units contributes $`f_u`$. The apparent denominator $`C-1`$ cancels because at $`C=1`$ the last two polynomial multipliers agree. In particular the full unramified correction is a polynomial of degree at most two in $`\tau`$, and is unchanged by inversion of the character. A twist still enters through the trace $`\tau`$, with no assertion of independence from it.

For positive conductor the nonunit shells in the split case contribute zero by character orthogonality. In both algebra types only the unit directions remain, with a function constant on residue classes. Consequently conductor above one gives zero. At conductor one the answer is the finite character average of $`f`$ over the units in the appropriate torus, with $`L_b=L_{b'}=1`$.

When $`q`$ is positive real and $`Y=\overline X`$, the unramified coefficients are real wherever regular. Conjugation of the analytic family conjugates its arguments by the real Taylor coefficients, and the divisor reflection interchanges $`X,Y`$. The transform is invariant under that interchange since the multiplier $`C^d`$ changes the norm power from $`b`$ to $`b'`$. The unramified formula is unchanged by conjugating the unitary character. In particular at fixed regular $`X,\overline X`$ where (9) converges near $`q=0`$ its unramified value is positive for sufficiently small positive $`q`$, by the constant term one.

## 5. Limitations on positivity

Even the unramified value need not be nonnegative on the whole conjugate locus of the continuation. Fix an inert row $`v`$, $`q\in(0,1)`$, and $`Y=\overline X`$. Write $`\zeta=X/Y`$, of modulus one, and fix a generic $`\zeta\ne1`$. Vary $`XY=|X|^2`$ across $`q/p`$. The factor $`m_*=q/(XY)`$ crosses $`p`$ there. Under $`s_1`$ this becomes the simple wall $`C=p`$, with transformed arguments
```math
A'=1/A,\qquad B'=X^2,\qquad
      A'/\lambda=1/\zeta,\quad B'/\lambda=q\zeta .
```
Here the symbol $`B'`$ denotes the transformed second coordinate, independent of the exponent $`b'`$ of (9). At this wall the residue vector in the convention $`(1-\lambda m_*)H`$ is given by (6) and then by pulling back with $`M_1(A)`$, $`A=p\zeta`$. In the inert row the direct incidence term is zero. The correction from the first angular mean has scalar
```math
\frac{1-\lambda/A}{1-\lambda A}-A^{-1}
                    =\frac{(1+\lambda)(1-1/A)}{1-\lambda A}.
```
Since the double mean of $`K_1`$ equals $`n_p/(p+1)^2`$ with $`n_p=\#\{F=0\}(\mathbb F_p)`$, (10) gives
```math
\left.(1-\lambda m_*)\mathcal U_\chi\right|_{XY=q/p}
   = |1-x^2|^2\,\frac{n_p}{(p+1)^2}\,
      \frac{(1+\lambda)(1-\lambda/\zeta)}{1-\zeta}\,
                       \frac{W(1/\zeta,q\zeta)}{\lambda}>0 .       \tag{12}
```
The sign follows directly from (18) of the recurrence note. The factor $`1-\lambda/\zeta`$ cancels and the remaining nonreal factors in the denominator are $`|1-\zeta|^2`$ and paired absolute squares $`|D_0(q^n\zeta)|^2`$ for $`n\ge1`$. Thus a simple pole changes the sign on passing through this wall. It lies at $`\Re b=1+u`$ for $`q=p^{-2u}`$, outside the central strip. This example leaves open the unramified sign in $`0<\Re b<1`$.

For a character of conductor one there can already be a negative value at $`b=b'=1/2`$. Take $`p=5`$ and
```math
F=v_0^2w_0^2+2v_1^2w_0^2+2v_0^2w_1^2+v_1^2w_1^2,\qquad v=(1,0).
```
The two diagonal quadratic coefficients have simple disjoint zero sets and no root over $`\mathbb F_5`$, in either projection. The model is smooth and the chosen row is inert. Identify the norm coordinates by $`w_0+w_1\sqrt{-2}`$ and take an order-three character of $`\mathbb F_{25}^\times/\mathbb F_5^\times`$. Exactly the two directions $`w_1/w_0=0,\infty`$ have $`R_w=0`$, and the other four have $`R_w=2`$. The character is one on both exceptional directions since they represent the identity and the element of order two. Hence $`\sum_w R_w\chi(w)=-4`$ on the residue directions.

To compute the coefficient at $`i=1`$ in (9) use the lifted seeds of §3 of the fibers note. Since $`Q`$ is everywhere a unit at primitive arguments, a permissible ball has $`2R+2j-2\le0`$. At $`R=0`$ the seeds have no conductor-one component. The remaining balls have $`j=0,R=1`$, and their amplitudes are $`\lambda(R_w-1)`$. Indeed $`H_{101}=\lambda R_w`$ by §4 of the recurrence note, and the previous ball at $`R=0,j=0`$ supplies $`\lambda`$ there by the seed's degree-zero initial row for $`p^2Q`$. On each depth-one ball the transformed norm has order exponent one and content zero. Its basis may be taken as a representative unit of the residue direction times a basis of $`\mathcal R_1`$. The phase is thus $`\chi(w)`$ with consistent choice of character convention. Formula (2) of the fibers note for $`h=f_\chi=1,m=0`$ has $`P=1/(p+1)`$, $`D(x)=1+B`$, and quotient $`1/(p+1)`$. The monomial before this transform is $`C`$. At the specified center $`A=q,\ C=1`$, giving
```math
\mathcal U_\chi=-\frac{2}{15}q+O(q^2).
```
The value is real by (3) and the real character average just computed. This obstructs a general interpretation by nonnegative squares in this identification. An arbitrary change of the torus origin can also change the phase of a ramified coefficient.
