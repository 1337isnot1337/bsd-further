# The three incidence equations at all finite places

**Claim.** Let $`p`$ be any prime, including $`2`$. Let $`F`$ be an integral bihomogeneous form of bidegree $`(2,2)`$ over $`\mathbb Z_p`$, smooth as an incidence curve over $`\mathbb Q_p`$, with finite projections over $`\mathbb Q_p`$. No condition on its reduction is imposed. There exists a regular solution with constant coefficient one of all three equations in [`incidence-recursion.md`](incidence-recursion.md). It is analytic near $`A=B=C=0`$, and all three equations hold analytically on continuation to overlaps across the individual walls. We give the possible free coefficients and bounds in §§5–6. This is a local result. A simultaneous continuation to the whole region $`|ABC^2|<1`$ is not established here.

The extra issues in residue characteristic two are disconnected sets of prescribed entries and quadratic polynomials taking integral values with a half-integral coefficient. Both are handled by finite sums with signs over reflection orbits. The local group actions and the angular measure are those of [`incidence-braid.md`](incidence-braid.md).

## 1. The recursion and its line extensions

Use primitive representatives, $`d=v_p(F(v,w))`$, $`\lambda=p^{-1}`$, $`A=p^{1-2a}`$, $`B=p^{1-2b}`$, $`C=p^{1-s}`$. Let $`E_r`$ be averaging on projective balls of depth $`r`$, with $`E_0`$ the full mean and $`E_r=0`$ for $`r<0`$. Put $`\Delta_r=E_r-E_{r-1}`$. With $`H=\sum_{i,j,k\ge0}H_{ijk} A^i B^j C^k`$, put all out-of-range coefficients equal to zero. The required identities are
```math
\begin{split}
 \Delta_r^v H_{ijk}&=\Delta_r^v H_{k-r-i,j,k} \quad (r\ge1),\\
 E_0^v(H_{ijk}-\lambda H_{i-1,j,k})
   &=E_0^v(H_{k-i,j,k}-\lambda H_{k-i-1,j,k}),\\
 H_{ijk}&=H_{ij,2i+2j+d-k}\quad (d<\infty),                       \tag{1}
\end{split}
```
and the two Fourier equations with $`v,i`$ exchanged with $`w,j`$. Order the steps by $`(k,i,j)`$, completing $`0\le i,j\le k`$ and then the geometric tails as in §§1–2 of the recurrence note. Put
```math
R=k-2i,\qquad S=k-2j,\qquad M=R+S.
```
At the current step the backward Fourier equations prescribe $`(1-E_R^v)H_{ijk}=X`$ and $`(1-E_S^w)H_{ijk}=Y`$, using only earlier terms. For example
```math
X=\sum_{\substack{r\ge1\\R<r\le k-i}}\Delta_r^v H_{k-r-i,j,k}
 +{\bf1}_{R<0}E_0^v(\lambda H_{i-1,j,k}+H_{k-i,j,k}
                                     -\lambda H_{k-i-1,j,k}).
```
Their compatibility follows by commuting the two backward formulas. In particular
```math
H^*=X+E_R^vY                                                   \tag{2}
```
is a solution of both. If $`R,S\ge0`$, the remaining freedom is a constant on each product $`V\times W`$ of balls of the two indicated depths. Otherwise there is no freedom. The backward divisor identity prescribes
```math
H_{ijk}=H_{ij,k+d-M}\qquad\text{on }U=\{d<M\}.                \tag{3}
```

We maintain the stronger inductive condition that every previously assigned segment on each line can be extended to a full solution of its Fourier and divisor equations. For the $`w`$-line this means fixing $`i,v`$ and varying $`j,k,w`$. Its divisor reversal has degree $`2j+2i+d`$. At a completed earlier $`k`$, geometric tails in the fixed index preserve this condition as far as backward equations and extensions through this segment are concerned. Indeed for fixed $`i>k`$ and levels through $`k`$, there is no backward divisor equation since $`2k'-2i-2j<0`$ for $`k'\le k`$. All balls at any nonnegative free depth are available by the extension rule below. Fourier identities in the varying coordinate persist by linearity. The same statements hold with the variables interchanged.

Here is the extension rule. For the $`w`$-line, fix a ball $`W`$ of depth $`S\ge0`$ and take $`g`$ to be $`\operatorname{diag}(1,p^S)`$ in coordinates centered on this ball, or the identity for $`S=0`$. Write $`Q=F(v,\cdot)`$. We may add an arbitrary multiple of $`\mathbf1_W`$ at this step, preserving extendability, if
```math
p^{-M} Q(g u)\in\mathbb Z_p[u_0,u_1].             \tag{4}
```
To check this, the seed (7)–(9) of §5 of [`incidence-recursion.md`](incidence-recursion.md) works for any nonzero integral quadratic at every prime. Primitivity gives a unit value by testing the two basis vectors and their sum, including at $`2`$. The lattice complement argument, projective counting formula and content factor use no division by two. Thus for the form in (4) there is a seed $`G`$ with constant coefficient one. The shifted seed
```math
B^j C^k \|g^{-1}w\|^{-2b}G(B,C;[g^{-1}w])
```
has first coefficient $`\mathbf1_W`$ at this step and satisfies both line equations by the determinant covariance of the angular Fourier transform, as in §6 of the same note. The norm factor is $`(\lambda B)^\delta`$ with $`\delta=\log_p\|g^{-1}w\|\ge0`$, zero exponent exactly on $`W`$. This proves sufficiency of (4). If $`W`$ meets $`U`$, the correction on it is forced by (3).

For $`S=0`$, vanishing of $`Q\bmod p^M`$ on the whole line implies (4) by the three-vector test. For $`S>0`$ look at $`p^{-M}Q(1,p^S t)`$ in centered coordinates. If the ball avoids $`U`$, evaluation at $`0,1,-1`$ gives integral coefficients at odd $`p`$. At $`2`$ it gives an integral constant term and either two integral remaining coefficients or both remaining coefficients in $`\tfrac12+\mathbb Z_2`$. In the latter case call the ball exceptional on this line. It can occur only for $`M>2S`$, that is $`R>S`$, since the quadratic coefficient before division contains $`p^{2S}`$. The transposed exception requires $`S>R>0`$. Thus both exceptions never arise in one cell.

At every step choose any extensions of the earlier line data as witnesses. Their current coefficients differ from (2) by functions of the appropriate free depth in their line coordinate, or by zero if that depth is negative. The witnesses may be taken locally constant in the other direction at every fixed coefficient. Indeed one constructs them by finite additions of the shifted seeds through the segment in question, starting with zero. Each used seed coefficient depends locally constantly on the other coordinate. Content is locally constant for a nonzero quadratic, and all the remaining tests count lattices of fixed finite index. The special rule below will prescribe exactly the witness value on an exceptional ball, so this construction also runs at $`2`$. No prior choice of witnesses beyond the current finite stage is required.

If $`R<0`$ or $`S<0`$, the witness in that coordinate is forced and equals (2), giving (3). No exception in the opposite coordinate is possible. Its witness can be adjusted to (2) by (4) on the free balls. Henceforth $`R,S\ge0`$.

## 2. Ordinary prescribed values on a cell

On $`U\cap(V\times W)`$, let $`Z=H_{ij,k+d-M}-H^*`$. In any slice varying just one coordinate within its ball, $`Z`$ is constant on the allowed part, by the witness for that line. If either depth is zero, membership in $`U`$ is independent of the lift in the opposite ball, so these slice equalities suffice whenever the set is nonempty.

Suppose $`R\ge S>0`$, with the opposite order obtained by exchange. Use affine coordinates $`v=v_0+p^R t,\ w=w_0+p^S u`$ on the balls. The mixed difference is divisible by $`p^M`$. Therefore
```math
F(v,w)\equiv f(t)-h(u)\pmod {p^M}
```
for two polynomials of degree at most two, and $`f`$ is affine linear modulo $`p^M`$ since $`2R\ge M`$. The allowed pairs have unequal values of the two maps. The bipartite graph of such pairs has at most one component with edges except when both value sets are the same two-element set. In fact if either set has at least three values, any two vertices on the other side have a common neighbor and all nonisolated vertices lie in that component. For sets of size at most two the assertion follows by listing the possible equalities. Hence $`Z`$ is constant except possibly in the two-value case. A nonconstant affine linear image modulo $`p^M`$ has at least $`p`$ elements, so that case requires $`p=2`$.

## 3. The disconnected dyadic cell

In the two-value case the values differ by $`2^{M-1}`$, since the linear image has size two. On all allowed pairs $`d=d_0=M-1`$. Give the two values signs $`+1,-1`$ in the same order for both maps. Let $`\sigma_v,\sigma_w`$ be the resulting signs on $`V,W`$ respectively, extended by zero outside their balls. Then $`\sigma_v`$ has pure depth $`r=R+1`$. Also $`\sigma_w`$ has pure depth $`s=S+1`$ or $`S+2`$. Indeed after subtracting $`h(0)`$ and dividing by $`2^{M-1}`$ the polynomial is integer-valued. Its finite differences at $`0,1,2`$ express its parity as
```math
c_1u+c_2\binom u2\bmod2.
```
If $`c_2`$ is odd, translation by two reverses the sign on each parity class. Otherwise translation by one reverses it. In particular the two parts on either side have equal measure.

Use the test
```math
\Phi=\sigma_v\mathbf1_W-\mathbf1_V\sigma_w .
```
It is supported on $`U`$ in this cell, with opposite equal-magnitude values on the two components. To prove equality of the two values of $`Z`$, it suffices to show that $`Z`$ pairs to zero with $`\Phi`$. At the current index insert (2) provisionally. Put $`c(i',j',k')=\int\Phi H_{i'j'k'}`$, using the product angular measure. Consider the index involutions
```math
\begin{split}
 X_r:(i',j',k')&\mapsto(k'-r-i',j',k'),\\
 Y_s:(i',j',k')&\mapsto(i',k'-s-j',k'),\\
 D_0:(i',j',k')&\mapsto(i',j',2i'+2j'+d_0-k').
\end{split}
```
For brevity these symbols also denote pullback on $`c`$. In every four-term rectangle of indices in the assigned range the Fourier equations imply
```math
(1-X_r)(1-Y_s)c=0.                         \tag{5}
```
The first term of $`\Phi`$ is killed in this difference by $`X_r`$, the second by $`Y_s`$. The divisor equation gives $`(1-D_0)c=0`$ on already checked pairs because $`d=d_0`$ throughout the support.

Here are details ensuring that only earlier equations are needed. In the coordinates
```math
x=2i'+r-k',\quad y=2j'+s-k',\quad z=k'-i'-j'-d_0/2
```
one has $`x+y+2z=r+s-d_0>0`$. The three maps act on $`x,y`$ by changing one sign and by $`(x,y)\mapsto(r+s-d_0-y,r+s-d_0-x)`$, respectively. This is the affine triangle of §2 of [`incidence-symmetrizer.md`](incidence-symmetrizer.md), rescaled by $`r+s-d_0`$. The lifts to indices obey the same Coxeter relations, as is checked by substitution, so reduced words of that triangle group act on the indices. The starting point $`(i,j,k)`$ is strictly inside the positive chamber since $`r>R,\ s>S,\ M>d_0`$. Along any reduced sequence of reflections acting on this point, the simple coordinate about to be reflected is positive. Indeed at each step its pullback is the positive root of the next separating wall in the gallery of inverse chambers. Thus each step decreases precisely one of $`i',j',k'`$ by the positive integer $`x,y,2z`$, respectively. All noninitial terms have earlier indices or are outside the nonnegative range. There are no repeated orbit points since the initial projected point is interior.

Sum $`c`$ on this orbit with signs $`(-1)^{\text{word length}}`$. Only finitely many terms are nonzero, as any length greater than $`i+j+k`$ forces a negative index. Grouping by the four-element subgroup generated by $`X_r,Y_s`$ gives zero by (5). Grouping by $`D_0`$ cancels all pairs except the pair of the initial index and its reflection. All prior relations, including those to negative indices, are enforced by (1) at the larger index. The only possible new discrepancy therefore vanishes. This proves $`\int\Phi Z=0`$, as required.

## 4. The dyadic chart at infinity

Assume a $`w`$-exception occurs on $`W`$ for some $`v\in V`$, so $`p=2`$ and $`R>S>0`$. Choose the centered coordinates for $`g`$ used in (4). Write
```math
Q'_v(u)=2^{-M} F(v,g u)=a_v u_0^2+b_vu_0u_1+c_vu_1^2 .
```
By the divisibility of the mixed terms, $`b_v,c_v`$ are in $`\tfrac12+\mathbb Z_2`$ for every $`v\in V`$, since this holds at one exceptional direction. The exceptional directions are exactly those with $`a_v\in\mathbb Z_2`$. On all other directions the whole $`W`$ belongs to $`U`$. Set
```math
V'=\{v\in V:a_v\in\tfrac12\mathbb Z_2\}.
```
Since $`a_v\bmod\mathbb Z_2`$ varies affinely in the ball parameter, $`V'`$ is a ball containing all exceptional directions. If there are any nonexceptional directions in $`V`$, $`V'`$ contains some with $`a_v\in\tfrac12+\mathbb Z_2`$. Indeed a nontrivial cyclic subgroup of $`\mathbb Q_2/\mathbb Z_2`$ contains the class of $`1/2`$. On $`V'`$ the valuation of $`Q'_v`$ on the infinity chart $`\mathcal I=\{[u]:u_0\in2\mathbb Z_2,\ u_1\in\mathbb Z_2^\times\}`$ is exactly $`-1`$, by the coefficient of $`u_1^2`$. Its complement $`\mathcal A`$ is the affine unit chart $`u_0\in\mathbb Z_2^\times`$ on primitive representatives.

For every integer $`I`$, choose $`w`$-line witnesses at fixed $`i+I,v`$ extending the data already assigned on those lines. For negative $`i+I`$ take zero. Denote the resulting coefficients by $`\widetilde H`$. Put $`w=[g u]`$, $`\delta=-\log_2\|g u\|`$ for primitive $`u`$, and form
```math
L_{I,J,K}(v,u)=\lambda^{-\delta}
         \widetilde H_{i+I,j+J+\delta,k+K}(v,w).                  \tag{6}
```
This is a shifted array with integer indices, possibly negative. At depth $`n>0`$ in $`u`$, its Fourier reversal sends $`J`$ to $`K-J-n`$. Its divisor reversal sends $`K`$ to $`2I+2J+v_2(Q'_v(u))-K`$. For the first assertion apply the inverse of the coordinate change in the shifted seed of §1. The Fourier covariance factor is $`B^S`$, canceled by $`k-2j=S`$. This holds at each fixed $`C`$-degree for the rational angular functions of $`B`$, since the original geometric tails have only the denominator $`1-\lambda B`$ and the shift has $`0\le\delta\le S`$. The second assertion follows by $`v_2(Q'_v)=d+2\delta-M`$.

Write $`P_{\mathcal A}`$ and $`P_{\mathcal I}`$ for normalized means on these two charts. The depth-one Fourier equation at $`J=K=0`$ says that the difference of the two columns $`J=0,-1`$ has the same mean on all depth-one directions. Hence
```math
P_{\mathcal A}L_{I,0,0}
    =P_{\mathcal A}L_{I,-1,0}
              +P_{\mathcal I}(L_{I,0,0}-L_{I,-1,0}).                \tag{7}
```
For $`I=0`$ the left side is the mean of the witness over $`W`$, since $`\delta=0`$ on $`\mathcal A`$ and $`g`$ carries its uniform measure to the uniform measure on $`W`$. On the right the affine term is at the already known $`j-1`$, while on $`\mathcal I`$ and $`V'`$ the two terms equal $`L_{0,0,-1}`$ and $`L_{0,-1,-3}`$ by the divisor reversal. This forces the mean, and thus the entire value on the ball since the difference from (2) is constant on $`W`$. In particular the exceptional correction has no free parameter.

It remains to show that the forced correction agrees across the $`v`$-ball $`V'`$. Take a test $`\sigma`$ of pure depth $`r`$ in $`v`$, supported on $`V'`$, with $`r`$ greater than the depth of $`V'`$. Set $`a=r-R>0`$. The desired $`v`$-Fourier relation for the witness mean is
```math
\int\sigma\,P_{\mathcal A}L_{0,0,0}
             =\int\sigma\,P_{\mathcal A}L_{-a,0,0}.                \tag{8}
```
The right side uses $`i-a=k-r-i<i`$. The corresponding relation for the first term on the right of (7) already holds by the $`v`$-Fourier equation at $`j-1`$, including the zero convention for negative indices.

For either $`J=0`$ or $`-1`$, consider $`c(I,K)=\int\sigma P_{\mathcal I}L_{I,J,K}`$. On these tests the two relevant involutions are
```math
X:(I,K)\mapsto(K-I-a,K),\qquad
                D:(I,K)\mapsto(I,2I+2J-1-K).
```
The divisor equality holds throughout by the line witnesses and the constant valuation on $`\mathcal I`$. The $`X`$-equality holds for all $`K<0`$ since (6) then uses completed levels, with $`\delta`$ independent of $`v`$. These imply $`c(0,0)=c(-a,0)`$. Indeed put $`b=1-2J>0`$. The two points $`(0,0),(-a,0)`$ are connected by the following seven edges, alternately $`D,X,D,X,D,X,D`$,
```math
(0,0),\ (0,-b),\ (-a-b,-b),\ (-a-b,-2a-2b),\
 (-2a-b,-2a-2b),\ (-2a-b,-2a-b),\ (-a,-2a-b),\ (-a,0).
```
All three $`X`$-edges have $`K<0`$. This proves (8) from (7).

Since (2) has the required Fourier projections, (8) means that the witness correction relative to (2) has no variation within $`V'`$. This follows by using all the Haar differences inside $`V'`$. If $`V'`$ is a proper subball or any ordinary directions occur in $`V`$, it meets the ordinary prescribed part by the affine-image argument above. The correction therefore agrees with the common ordinary value on $`U`$. If there is no ordinary part, (8) already gives the full cell. This handles the exceptional case. The calculation with the variables exchanged handles the other possible order of the depths.

## 5. Existence and the free data

At each step use the constant correction on $`V\times W`$ prescribed by §§2–4 whenever such a prescription exists. The ordinary and exceptional corrections preserve the line witnesses in the cells where their values are forced. In every other slice (4) allows adjustment of the witness to the chosen correction. This proves the stronger line-extension induction and hence all of (1). At $`i=j=k=0`$ choose one, and on all later fully free cells one can choose zero correction. All operations at any fixed step are finite after passing to sufficiently deep projective directions. For example a test $`d<M`$ uses only reduction modulo $`p^M`$, also on the bad models.

For $`R,S\ge0`$ a correction is fully free exactly when
```math
p^{-M}F(g_V x,g_W y)\in\mathbb Z_p[x_0,x_1,y_0,y_1],          \tag{9}
```
using the two centered matrices as in (4). Indeed the mixed variable terms of positive degree in both affine parameters are automatically divisible by $`p^{R+S}`$. The other terms are the two individual pure polynomials. With a zero-depth factor, use its whole projective line and the three-vector coefficient test for the constant term in the opposite affine parameter. Terms of positive degree in that opposite parameter already carry $`p^M`$. Thus (9) says precisely that the ordinary and exceptional tests are absent. Conversely any desired value of the correction then extends on both lines. This describes all free choices, as the forced values above also apply to any genuine solution by taking it as the witness.

There are only finitely many free depth pairs and cells up to the scalar shift $`(i,j,k)\mapsto(i+1,j+1,k+2)`$, corresponding to $`q=ABC^2`$. To see this choose $`h\ge0`$ bounding the smaller of the three valuations of $`F,F_v,F_w`$ on primitive unit charts, with $`F_v,F_w`$ the two affine derivatives. Such a bound follows from compactness and smoothness over $`\mathbb Q_p`$. For a free cell with $`R,S>h`$, (9) would force at its center
```math
d\ge R+S,\qquad v_p(F_v)\ge S,\qquad v_p(F_w)\ge R,
```
which is impossible. Also the contents of all individual quadratic fibers in both directions are uniformly bounded by an integer $`c`$ since the projections are finite. If $`R\ge S`$, fix a primitive $`v`$ in $`V`$ and apply (9) in $`w`$ alone. Passing to $`g_W`$ increases coefficient content by at most $`2S`$, giving $`R+S\le c+2S`$. The transposed inequality holds in the opposite order. Thus $`\min(R,S)\le h`$, $`|R-S|\le c`$. The depth pairs determine the indices up to the displayed shift.

In particular the formal solutions form a finite free module over $`\mathbb C[[q]]`$. A basis is obtained by assigning correction one in just the earliest occurrence of any single free cell and zero at all other free choices. To verify this, shift such a solution by $`q`$. Its correction array is the shift of the original array, by (2) with zero indices below the shift. At newly exposed free cells with $`i=0`$ or $`j=0`$ the correction of the shifted solution vanishes as well, since the backward formulas use no larger index in either variable. This gives independent coordinate series at the finitely many cell types and exhausts the freedom by induction. Constant coefficient one fixes the initial value for the whole product of the two depth-zero balls. In the good odd case this reproduces the scalar freedom of §3 of the recurrence note.

## 6. Analytic estimates

For each basis solution just described, or more generally for corrections bounded by one at every free cell, there exist $`D,N>1`$ and an integer $`L\ge1`$ such that
```math
\|H_{ijk}\|_\infty\le D^{i+j+Lk},\qquad
 \sup_{k\ge0}\|H_{ijk}\|_\infty\le N^{i+j+1}.                       \tag{10}
```
The constants may depend on the local model. Analytic linear combinations in $`q`$ then give analytic families near zero.

For the first estimate take $`L=h+2`$ and argue by induction on the recursion order. Write $`n=i+j+Lk`$. Each positive-depth summand in $`X`$ uses a decrease in $`i`$ by at least one, at most one summand for each such decrease. The depth-zero part uses at most three terms with strictly smaller index. The transposed bound holds for $`Y`$. Thus
```math
\|H^*\|_\infty\le 2 D^n\left(\frac2{D-1}+\frac3D\right).
```
If an ordinary prescription is present we use (3) at one point of the cell, at cost at most $`D^{n-1}`$ plus the displayed bound to obtain the correction. In the absence of any ordinary prescription, a forced dyadic correction uses (7). In that case the smaller depth $`S`$ in the notation of §4 satisfies $`S\le h`$. In fact throughout the cell $`d\ge M`$, and the two derivatives at the center have valuations at least $`S,R-1`$ respectively. For the first derivative use the affine linear term modulo $`2^M`$ in the larger-depth variable, and for the second use the half-integral coefficients in §4. Since $`R>S`$, the assertion follows from the choice of $`h`$. In (7) the affine term for $`I=0`$ uses index $`j-1`$, and the infinity terms for $`I=0`$ use $`k-1,k-3`$, with increase in $`j`$ at most $`\delta\le S`$. By the choice of $`L`$ they have weight at most $`n-1`$ in (10). The additional factor $`\lambda^{-\delta}`$ is at most $`2^h`$. This bounds the needed mean by $`(1+2^{h+1})D^{n-1}`$. The transposed case is identical. Hence for $`n>0`$ all prescriptions, including the free ones, cost in total at most
```math
2\|H^*\|_\infty + (1+2^{h+1})D^{n-1}
```
for the value of the coefficient. Choose $`D`$ large enough, for instance $`D=64+2^{h+2}`$. The initial coefficient and geometric tails satisfy the same bound.

For the second estimate take $`t=i+j`$. When $`k\le2t+2h+3`$, the first estimate gives a bound of the form $`D_1^{t+1}`$. When $`k>2t+2h+3`$, both depths exceed $`2h+3`$. In each cell we can choose a point of valuation $`d\le k+h<M`$. Indeed take its center if the valuation is already small enough. Otherwise vary a coordinate whose derivative has valuation at most $`h`$ by $`p^R`$ or $`p^S`$ as appropriate. The linear term has valuation at most $`k+h`$ and the quadratic term has strictly larger valuation than the linear term. For the chosen point (3) uses
```math
k+d-M\le 2t+h .
```
Thus its required value is bounded by $`D_1^{t+1}`$, independent of $`k`$. Induct now on $`t`$, using the first estimate on the short range and the same bound for $`H^*`$ with $`D^n`$ replaced by $`N^{t+1}`$ and $`D`$ by $`N`$ on the long range. Choosing $`N\ge\max(64,2D_1)`$ proves the second estimate.

Here are the analytic meanings of the three equations resulting from (10).

* For fixed $`k`$, the coefficient of $`C^k`$ is a rational function of $`A,B`$ with denominators $`1-\lambda A,1-\lambda B`$ from the geometric tails. Its angular depths are at most $`k`$. After clearing those denominators it has degree at most $`k`$ in each variable. The first bound in (10) gives at most exponential growth in $`k`$ on every compact set of $`A,B`$. Thus we may continue in $`A,B`$ for sufficiently small $`C`$, locally uniformly away from these poles. The exact angular Fourier multipliers of positive depths are $`A^r,B^r`$, and the depth-zero ones are $`(1-\lambda A)/(1-\lambda/A)`$ and its $`B`$-counterpart. These preserve the exponential growth bound on compact subsets of nonzero parameters after clearing the additional poles. By (1), on the resulting overlaps,
```math
H(1/A,B,AC)=T_a^v H(A,B,C),\qquad
 H(A,1/B,BC)=T_b^w H(A,B,C).
```
* For fixed finite $`d`$ the coefficient of $`A^i B^j`$ is polynomial in $`C`$ of degree at most $`2i+2j+d`$ by (1). Put $`C_+=\max(1,|C|)`$. By (10) the summed series is normally convergent off the curve for $`N C_+^2\max(|A|,|B|)<1`$, locally uniformly at bounded $`d`$. On compact subsets of this domain its absolute majorant is at most a constant times $`(1+d) C_+^d`$. The measure of $`\{d\ge l\}`$ is $`O_F(p^{-l})`$ as $`l\to\infty`$, by the implicit function theorem on finitely many small neighborhoods of the smooth compact zero set, with bounded inverse Jacobians, and compactness off these neighborhoods. Thus this continuation also holds as $`L^1`$ angular functions for $`|C|<p`$. For $`C\ne0`$, the reflected parameters obey the same convergence inequality because $`|C|^2\max(1,|C|^{-1})^2=C_+^2`$. Reversing the polynomials gives
```math
H(AC^2,BC^2,1/C)=C^{-d}H(A,B,C)
```
pointwise off the curve, and as $`L^1`$ functions for $`1/p<|C|<p`$ in the stated domain.

Both continuations agree with the same normally convergent germ near the origin, by absolute summation there. For the second continuation the zero set can be discarded as a set of measure zero. These estimates prove the claimed wall identities and specify their range. The finite list (9) describes local boundary data at exceptional primes. It does not select a global normalization or prove a leading-coefficient identity.

## 7. Incidence residue and the bad Euler factor

We can impose $`H_{00k}=\mathbf1_{\{d\ge k\}}`$ for every $`k`$. Indeed at $`i=j=0`$ both depths are $`k`$, so no exception occurs and (2) vanishes. The desired function is constant on those product cells. It satisfies (3) by induction, and any cell with no ordinary prescription has $`d\ge2k`$, where we set the free correction equal to one. All other free corrections can be taken zero. Only finitely many of these choices at $`i=j=0`$ are free by §5.

Write $`\mathcal X=\{F=0\}`$ and $`d\omega`$ for the residue measure obtained from the two angular measures by dividing by $`|dF|`$. Use the unnormalized measures $`d\ell`$ of the braid note, equal to additive Haar measure on unit affine charts, with $`\mathbb Z_p`$ of volume one. For the entire family, including any bounded free corrections in §6, there is a weak meromorphic continuation through $`C=p`$ with
```math
\boxed{\displaystyle
 \left.(1-C/p)\,H(A,B,C)\,d\ell(v)d\ell(w)\right|_{C=p}
   =(1-p^{-1})\,H(p^2A,p^2B,p^{-1})\big|_{\mathcal X}\,d\omega .
 }                                                                    \tag{11}
```
Here $`Np^2\max(|A|,|B|)<1`$, and the identity is tested against locally constant functions. The right side uses the continuous representative of the convergent series.

In fact for $`1<|C|`$ and $`N|C|^2\max(|A|,|B|)<1`$, write
```math
G(C)=H(AC^2,BC^2,1/C).
```
At points in the same product ball of depth $`l`$, the difference of the two values of $`G(C)`$ is $`O(|C|^{-l})`$ locally uniformly in this domain. The terms up through $`C^{-l}`$ in the third argument agree by (1), and the tail is bounded by (10) and absolute summation in $`i,j`$. By the divisor equation $`H=C^d G(C)`$ off the curve. In finitely many disjoint sufficiently small coordinate neighborhoods of the compact zero set take $`t=F`$ as one coordinate, with the other denoted $`u`$. These can be chosen as products of balls in $`t,u`$, with constant absolute Jacobian on each, by the inverse function theorem and subdivision. A given locally constant test can be made constant on each such neighborhood. The points $`(t,u),(0,u)`$ there belong to the same original product ball of depth at least $`d-O_F(1)`$, by the bounded derivatives of the inverse on smaller charts. Consequently replacing $`G(C;t,u)`$ by $`G(C;0,u)`$ after multiplying by $`C^d`$ makes a bounded error, locally uniformly on compact parameter subsets. Its integral is holomorphic. The region away from these neighborhoods likewise has bounded $`d`$. The remaining normal integral for $`v_p(t)\ge l_0`$ is
```math
(1-p^{-1})\frac{(C/p)^{l_0}}{1-C/p}.
```
It first agrees with the ordinary integral for $`1<|C|<p`$, and gives (11) by continuation.

With the leading normalization above, $`H(0,0,p^{-1})`$ on the curve is $`(1-p^{-1})^{-1}`$. Thus at $`A=B=0`$ the right side of (11) is exactly $`d\omega`$. If $`\mathcal X(\mathbb Q_p)`$ is empty the residue vanishes. Otherwise identify this genus-one curve with its Jacobian $`E`$ by any local point. The algebraic residue differential is a nowhere-vanishing regular differential by adjunction for bidegree $`(2,2)`$. On the unit charts it is, up to sign, the residue of $`dv\wedge dw/F`$, since the transition of the degree-two factors cancels the coordinate Jacobians. Let $`u_p\in\mathbb Q_p^\times`$ be its ratio to a minimal invariant differential of $`E`$. The total mass at this face is
```math
\boxed{\displaystyle
         \int_{\mathcal X(\mathbb Q_p)}d\omega
                  =|u_p|_p\,c_p\,L_p(E,1)^{-1}.}                  \tag{12}
```
Indeed the points reducing into the identity component have index $`c_p`$ in $`E(\mathbb Q_p)`$. Each residue disk in that component has minimal-differential volume $`1/p`$ by the smooth integral parameter at the origin and translation. The identity component has $`p L_p(E,1)^{-1}`$ rational points over the residue field, namely $`\#E(\mathbb F_p)`$ in good reduction, $`p-1,p+1`$ in split and nonsplit multiplicative reduction, and $`p`$ in additive reduction. This uses the smooth identity component of the Néron model, including at $`2`$.

Formula (12) isolates the arithmetic factor on the leading face. At general small $`A,B`$ the angular density in (11) is retained. The argument supplies neither a value at the global center nor a continuation of a product over all primes.

## 8. The pencil marginal at all primes

Take $`B=\lambda`$ and use
```math
x=\sqrt\lambda C,\qquad z=\sqrt\lambda x,\qquad z'=\sqrt\lambda/x,
 \qquad q=Ax^2 .
```
With $`P_w`$ the probability mean, put
```math
\begin{split}
 Z&=(1-\lambda^2)(1-z)(1-z^2)P_w H(A,\lambda,C),\\
 J&=Z\prod_{n\ge1}(1-q^n z)(1-q^n z')
                        (1-q^{2n}z^2)(1-q^{2n}(z')^2).
\end{split}
```
The specialization at fixed $`i,k`$ exists by the geometric tails. For the bounded choices of §6 it also gives an analytic germ in $`A,C`$. The $`v`$-Fourier equations (1) hold for $`J`$ since $`x\mapsto q/x`$ interchanges the product strings starting at $`z,qz'`$ and at their squares. Here the string starting at $`z`$ includes the outside factor $`1-z`$, and likewise for $`z^2`$.

Fix a direction $`v`$ with $`Q=F(v,\cdot)`$ nonsingular. Let $`\mathcal O`$ be the maximal order of its quadratic étale algebra, with $`\chi=1,-1,0`$ according as that algebra is split, unramified field or ramified field. Define
```math
H_v=\frac{v_p(\operatorname{disc}Q)
                         -v_p(\operatorname{disc}\mathcal O)}{2}.
```
This integer includes the exponent of the content of $`Q`$. In particular the maximal discriminant exponent has to be subtracted at $`2`$. Then the polynomial identity of (13) in [`incidence-recursion.md`](incidence-recursion.md) extends to the present setting as
```math
f_i(x)=\frac{[A^i]J}{1+\chi z}\in\mathbb C[x],\qquad
                     f_i(x)=x^{4i+2H_v}f_i(1/x).                  \tag{13}
```

Indeed, use the shifted lattice seeds of §1 on the $`w`$-line at fixed $`i,v`$. They span by that argument, including the prescription (7) at exceptional balls. At an admissible step write $`p^m Q_0=p^{-M}Q(g\cdot)`$ with $`Q_0`$ primitive. The exponent of the order index of $`Q_0`$ is
```math
H'=H_v+S-M-m=H_v-k+2i-m\ge0 .
```
For this fact remove the content, choose a direction of unit value and put the quadratic into monic form up to a unit. The root of that polynomial generates an order of the form $`\mathbb Z_p+p^{H'}\mathcal O`$, as seen in the rank-one quotient of $`\mathcal O`$ by $`\mathbb Z_p`$. The discriminant scales by $`p^{2H'}`$. Thus $`k\le H_v+2i`$, and the entire line expansion is finite.

For the primitive form let $`R_l`$ count projective roots modulo $`p^l`$, with $`R_0=1`$. They lie in the affine chart of the monic polynomial. After shifting its variable we may write its root as $`p^{H'}\theta`$ where $`1,\theta`$ is an integral basis of $`\mathcal O`$. For $`l\le2H'`$ the polynomial vanishes modulo $`p^l`$ precisely at arguments divisible by $`p^{\lceil l/2\rceil}`$, by comparing the leading square with the other two terms. For $`l>2H'`$ the argument must be divisible by $`p^{H'}`$, reducing the count to $`p^{H'}`$ times the maximal-order count at $`l-2H'`$. In the split case this last count is two, and in the unramified field case it is zero. For a ramified field choose a uniformizer as basis generator, with Eisenstein minimal polynomial. There is one root modulo $`p`$ and none modulo $`p^2`$. Changing the basis generator by a unit multiple and scalar shift preserves the counts. Thus even at $`2`$,
```math
(1-z)\sum_{l\ge0}R_l z^l
 =(1+\chi z)\left(\sum_{a=0}^{H'}x^{2a}
                         -\chi z\sum_{a=0}^{H'-1}x^{2a}\right).
```
The lattice mean calculation (8), (14) of the recurrence note gives exactly this expression for the normalized mean of the primitive seed. The contribution of its shift to $`[A^i]Z`$ has the additional factor
```math
\lambda^{j+S} C^k(1+C)^m(1+\lambda C)^m .
```
Here $`\lambda^S`$ comes from the projective Jacobian and norm factor at $`b=1`$. After division by $`1+\chi z`$, the reversal degree is $`2k+2m+2H'=4i+2H_v`$. The infinite product in $`J/Z`$ is symmetric under $`x\mapsto1/x`$ at fixed $`q`$, and its $`A^r`$-coefficient is polynomial with reversal degree $`4r`$. This proves (13).

For the choice $`H_{00k}=\mathbf1_{d\ge k}`$ of §7, at any primitive nonsingular $`Q`$ the coefficient $`[A^0]J`$ is precisely the root polynomial just displayed with $`H'=H_v`$. Indeed admissibility requires $`M\le2S`$ for a primitive $`Q`$, hence $`j\le i=0`$ for the possible starting steps. The sole unshifted primitive lattice seed already matches all the $`j=0`$ entries and therefore the entire line. Other contents can admit more initial data.

One can bound the remaining marginal freedom directly. Let $`h_\Delta`$ bound the smaller valuation of the discriminant quartic $`\Delta(v)=\operatorname{disc}_w F(v,w)`$ and its affine derivative on the unit charts. Such a bound exists since the degree-two projection of a smooth genus-one curve in characteristic zero is simply branched. For a solution of the marginal Fourier equations and (13), the following finite list of series determines it:
```math
\sum_{i\ge0} q^i E_t^v [A^i C^{2i+t}]J,
                      \qquad 0\le t\le h_\Delta .                  \tag{14}
```
Indeed for a difference take the first differing $`A^i`$ and then its first nonzero coefficient at $`C^k`$. The Fourier reversal forces $`k=2i+t`$ with $`t\ge0`$, and depth at most $`t`$. At each nonsingular direction where the coefficient is nonzero, (13) gives $`H_v\ge t`$ by the order of vanishing at $`x=0`$. In particular $`v_p(\Delta(v))\ge2t`$. If $`t>h_\Delta`$, moving that direction by $`p^t`$ within its ball gives valuation at most $`t+h_\Delta<2t`$ by the linear term, a contradiction. A locally constant coefficient cannot be supported on the finitely many singular directions alone. Thus the difference is detected by (14). Data here need not be independent. This is a uniqueness test without a smooth-reduction hypothesis.

## 9. A single small parameter and torus characters

The estimate of §7 of [`incidence-symmetrizer.md`](incidence-symmetrizer.md) extends to the bounded free corrections of §6. With constants depending on the local model,
```math
\|H_{ijk}\|_\infty\le K D_2^{\min(i,j,k)}
                                             (1+i+j+k)^{c_2}.       \tag{15}
```
In particular the series converges normally on the portion of the open unit polydisk where $`D_2\min(|A|,|B|,|C|)<1`$. We give details of the changes for the exceptional reductions.

Use the rank-two seed of (9) of that note, in place of the lattice seed. Its existence and bounds (13) there hold for arbitrary integral nonzero quadratics also over $`\mathbb Z_2`$. The proof of that seed uses the angular braid over $`\mathbb Q_p`$, the geometric distribution near a simple root after restriction to a sufficiently small disk, and passage to a coefficientwise limit for repeated roots. These steps work in residue characteristic two. More explicitly, for seed coefficients $`g_{tl}(y)`$ and valuation $`d'`$ of its quadratic $`Q'`$, the needed estimates are
```math
|g_{tl}|\le K_0(1+t+l)^{c_0},\qquad
 g_{0l}=\mathbf1_{d'\ge l},\qquad
 g_{tl}=g_{t,l-1}\quad(2t<l\le d',\ \nabla Q'(y)\in p^t\mathbb Z_p^2).
```
For the last estimate the Taylor bound in that proof uses $`2r-2\ge\ell+1`$ and $`r-1+t\ge\ell+1`$ to force constancy modulo $`p^{\ell+1}`$ on the ball of depth $`r-1`$. The quadratic remainder is an integral quadratic form in the increment, independent of invertibility of two. The first two estimates use the exponent bounds and the constant term in the first variable of the same explicit seed. Thus the argument also gives absolute constants here.

Fix $`i,v`$ and expand in shifted seeds on the $`w`$-line. This is valid for this alternative seed by (4) and the necessity of the exceptional prescription (7). Denote the depth in the varying coordinate by $`s_0=k-2j`$, so $`M=2s_0+2j-2i`$. A ball with nonzero starting coefficient must have $`M\le c+2s_0`$, where $`c`$ bounds the content exponents of the fibers as in §5. Hence $`j\le i+c/2`$. We claim its depth satisfies
```math
s_0\le 2i+2h+4 .                           \tag{16}
```
Here $`h`$ is the smoothness bound in §5. For $`k>2(i+j)+2h+3`$ and $`d\ge k+h`$, varying a coordinate with derivative valuation $`a\le h`$ by $`p^{k+h-a}`$ if needed gives valuation exactly $`k+h`$ within the same depth-$`k`$ cell. Therefore
```math
H_{ijk}=H_{ij,2(i+j)+h}
                    \qquad(d\ge k+h)
```
in that range, by (1). In a proposed starting ball violating (16) one has $`M\ge k+h`$, so the difference at $`k,k-1`$ of the actual coefficients is zero.

To see that this forces the new amplitude to be zero, evaluate the expansion inside this ball. For any preceding starting ball of degree $`j_0\le j`$, depth $`r_0<s_0`$, and matrix $`g_0`$, put $`e=j-j_0,\ L_0=s_0-r_0,\ M_0=2r_0+2j_0-2i`$. At displacement $`\delta`$ the seed for that old ball contributes at
```math
t=e-\delta,\qquad l=L_0+2e,\qquad
                  d'=d+2\delta-M_0\ge2L_0+2e+2\delta .
```
Ignore negative $`t`$. Thus $`2t<l\le d'`$. For the gradient condition take $`y=p^\delta g_0^{-1}w`$, complete $`w,y`$ to bases by $`u,u'`$ respectively and write $`g_0 u'=c' w+p^{r_0-\delta}\epsilon u`$ with $`c'`$ integral and $`\epsilon`$ a unit. The **coefficient** condition (4) on the current ball gives $`v_p(\partial_u Q(w))\ge M-s_0`$, since its lattice is generated by $`w,p^{s_0}u`$. This avoids differencing with a factor two. The derivative of $`p^{-M_0}Q(g_0\cdot)`$ at $`y`$ along $`u'`$ has valuation at least
```math
\min(\delta+d-M_0,\ r_0+M-s_0-M_0)
                \ge \min(\delta+2L_0+2e,\ L_0+2e)\ge t.
```
The radial derivative has valuation at least $`d'`$. Hence the preceding seed contributes zero to the first difference. At the same $`j`$ and same depth distinct balls do not contribute to each other's leading terms. Induction on the starting $`j`$ now proves (16), as all nonzero smaller $`j`$ have smaller depth than a ball violating (16).

For clarity, the same estimates bound the amplitudes. Let $`b_j`$ be their maximal absolute value at this starting $`j`$. In evaluating the first difference at an eligible point, or the coefficient itself when $`s_0=0`$, the only lower terms that may contribute have $`1\le e\le j`$, $`0\le r_0-s_0\le 2e`$, $`0\le\delta\le e`$. For fixed $`r_0,\delta,w`$ there are at most $`2p^\delta`$ balls at that displacement by counting projective lifts. Their contributions carry $`\lambda^\delta`$. Also $`l\le2e`$, so the seed bound above and (10), (16) give constants $`K_1,D_3,K_2`$ with
```math
b_j\le K_1D_3^{i+1}+K_2\sum_{e=1}^j(1+e)^{c_0+2}b_{j-e}.
```
Choosing $`T>1`$ with $`K_2\sum_{e\ge1}(1+e)^{c_0+2}T^{-e}<1/2`$ gives $`b_j\le2K_1 D_3^{i+1}T^j`$. Summing over the $`O_F((i+1)^2)`$ possible starting degrees and depths, and at most $`j+1`$ displacements at the output, yields an exponential bound in $`i`$ times a polynomial in the three indices. Exchange $`i,j`$ for the second bound. Truncating $`i,j`$ at $`k`$ using the geometric tails in (10) gives the exponential bound in $`k`$. This proves (15).

**Torus transforms.** For a nonsingular fiber the order and integral calculations (1)–(3) of [`incidence-fibers.md`](incidence-fibers.md) work at $`2`$ with the same unit-volume convention. Use its notation $`x=p^{-b},\ y=p^{-(b+s-1)}`$ in this paragraph, so $`B=px^2,\ C=y/x`$. Here $`\chi`$ denotes a unitary torus character of order conductor $`f_\chi`$ as defined there. Indeed the monic integral norm form is available as in §8, and the unit indices follow by counting units in the maximal order modulo $`p^l`$. For the split dyadic algebra $`\mathcal R_1^\times=\mathcal O^\times`$, so conductor exactly one is absent in that case. The angular substitution by multiplication in the algebra uses its norm as Jacobian for every $`p`$. In the two applications of (3) the common strip $`0<\Re b,\Re(b+s-1)<1/2`$ gives absolute convergence since multiplication by $`(BC)^d`$ changes the exponent $`1-b`$ to $`b+s-1`$ and conversely interchanges the other exponents in the same way. The split tails are geometric after taking sufficiently small root disks, and the subsequent rational identities are independent of residue characteristic.

For a shifted seed with $`Q'=p^{-M}Q(g\cdot)`$, choose compatible identifications with the same quadratic algebra, so $`g u=\gamma u'`$ there, with $`u'`$ in the order chart of $`Q'`$. Such an identification follows by choosing a unit-value vector for the primitive part of $`Q'`$ and dividing its image in the algebra by that fixed element $`\gamma`$. This transports multiplicative Haar measure on the torus and contributes $`\chi(\gamma)`$. For the primitive representative $`w=p^{-\delta}g u`$, the factor $`|Q(w)|^b`$ contributes $`x^M(\lambda B)^{-\delta}`$ times $`|Q'(u)|^b`$, canceling the shifted norm factor. The remaining monomial satisfies
```math
x^{2i} B^j C^k x^M=p^j(xy)^k .
```
Consequently, with $`L_b,L_{b+s-1}`$ the local Hecke factors and $`M_b`$ the transform in that note,
```math
x^{2i}\frac{M_b([A^i]H)}{L_b L_{b+s-1}}
             \quad\text{is a polynomial in }x,y.
```
It vanishes for $`f_\chi>H_v+2i`$, since the order exponent $`H'`$ of each shifted primitive part is at most $`H_v+2i-k`$ by §8. More precisely for $`H_{000}=1`$ the factor $`U_{p,i}=M_b([A^i]H)/(L_b L_{b+s-1})`$ after cancellation obeys
```math
|U_{p,i}|\le p^{c_{F,M_*}(H_v+i)}
  \quad (|\Re b|,|\Re(b+s-1)|\le M_*),\qquad
 U_{p,0}=\mathbf1_{f_\chi=0}\quad(H_v=0).                            \tag{17}
```
Indeed $`k\le H_v+2i`$ bounds the number of possible shifted balls by $`2(H_v+2i+1)^2p^{H_v+2i}`$. Their amplitudes are at most $`K_F^{i+1}`$ by the bound on $`b_j`$. The seed polynomials have degree and base-$`p`$ logarithm of their absolute coefficient sum bounded by $`O(H_v+2i+1)`$ by the polynomial division in §2 of the torus note. This gives (17) when $`H_v+i>0`$. At $`H_v=i=0`$ the only seed starts at $`j=k=0`$ with amplitude one, and the maximal-order calculation gives the unit assertion. This last calculation concerns a fixed nonsingular fiber. It makes no assertion about interchanging global sums over directions or characters.
