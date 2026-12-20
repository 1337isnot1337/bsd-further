# An affine symmetrizer at primes without rational ramification

> The [local check](incidence-audit.md) covers only its first three sections. It gives no global comparison of residues.

Use the smooth incidence model $`F(v,w)=0`$ of [`incidence-pair.md`](incidence-pair.md) at a good odd prime $`p`$. Assume for now that neither projection has a ramification point defined over $`\mathbb F_p`$. We construct a nonzero meromorphic local family satisfying all three operator relations of [`incidence-braid.md`](incidence-braid.md). Near the origin of the three multiplicative parameters it is given by a normally convergent series with constant term one. This is a local construction, with no global convergence claim.

## 1. A finite space for the operators

Put $`\lambda=1/p`$, and write
```math
A=p^{1-2a},\qquad B=p^{1-2b},\qquad C=p^{1-s},
                       \qquad q=ABC^2=p^{-2(a+b+s-2)}.
```
The three actions on these variables are
```math
X:(A^{-1},B,AC),\qquad Y:(A,B^{-1},BC),\qquad
 D:(AC^2,BC^2,C^{-1}).                                           \tag{1}
```
We use the pullback convention: the operator at a given parameter transports the value at the reflected parameter back to that parameter. Thus for $`X`$ use $`T_{1-a}`$ on the first coordinate, and for $`Y`$ use $`T_{1-b}`$ on the second. For $`D`$ multiply by $`C^d`$ with $`d=v_p(F(v,w))`$ in primitive representatives. On the incidence set itself, powers are interpreted by integration when defined. All identities of ordinary functions can be read off that set.

Let $`V`$ be the space with one coordinate $`f_{ij}`$ for every pair of projective residue directions and one extra coordinate $`g_{ij}`$ for every pair on the reduced incidence curve, called an edge below. On the pair of residue disks indexed by $`i,j`$, take the angular function equal to $`f_{ij}`$ off the edge disks, and equal to
```math
f_{ij}+g_{ij}L_C(d),\qquad
 L_C(d)=\frac{(1-\lambda C)C^{d-1}-(1-\lambda)}{C-1}              \tag{2}
```
on an edge disk. The value at $`C=1`$ is obtained by removing the singularity. The dimension is $`(p+1)^2+\#E(\mathbb F_p)`$. This use of the letter $`L`$ is local to (2).

On an edge disk the two coordinates are related by a graph of an isometric analytic map. Indeed both partial derivatives in affine charts are units and the implicit function theorem works in either direction. Holding either coordinate fixed, the distribution of $`d-1`$ on the other residue disk is geometric with mass $`(1-\lambda)\lambda^j`$ at $`j\ge0`$. Thus $`L_C`$ has mean zero in each of those disks for $`|C|<p`$. More precisely the simultaneous depth-$`(n,n)`$ component, for $`n\ge2`$, is
```math
C^{n-2}\left(\mathbf1_{d\ge n}
                           -\lambda\mathbf1_{d\ge n-1}\right)      \tag{3}
```
on that disk. To verify this, on $`d\ge n`$ the conditional average of $`C^{d-1}`$ at depth $`n`$ is $`C^{n-1}(1-\lambda)/(1-\lambda C)`$, while for $`d<n`$ it already equals the actual value. Subtract the depth-$`(n-1)`$ average. The bracket in (3) has zero average on each depth-$`(n-1)`$ disk of either coordinate. This proves the statement in both variables. All other positive depths of the tail vanish.

Let $`P_v,P_w`$ be uniform averaging over the first or second residue coordinate of the finite array $`f`$. The matrices for the three pullbacks are then
```math
\begin{split}
 M_X(A):\
     f&\longmapsto \frac{1-\lambda/A}{1-\lambda A}P_v f+
                                  A^{-1}(I-P_v)f,\qquad
     g\longmapsto A^{-2}g,\\
 M_Y(B):\
     f&\longmapsto \frac{1-\lambda/B}{1-\lambda B}P_w f+
                                  B^{-1}(I-P_w)f,\qquad
     g\longmapsto B^{-2}g,\\
 M_D(C):\
     \begin{pmatrix}f_{ij}\\g_{ij}\end{pmatrix}
       &\longmapsto
       \frac{C}{1-\lambda C}
       \begin{pmatrix}1-\lambda&\lambda(C-1)\\ C-1&C(1-\lambda)\end{pmatrix}
                  \begin{pmatrix}f_{ij}\\g_{ij}\end{pmatrix}
                    \qquad\text{on each edge}.                    \tag{4}
 \end{split}
```
The last matrix fixes every nonedge coordinate separately. In the two Fourier formulas the exact depth-$`n`$ multiplier is respectively $`A^{-n}`$ or $`B^{-n}`$. The reflected coefficient in (3) has argument $`AC`$ or $`BC`$, giving the common inverse square on all tails. In the divisor formula simply rewrite $`C^d(f+gL_{1/C}(d))`$ in the basis $`1,L_C(d)`$.

Write $`R_i H(z)=M_i(z_i) H(i z)`$ with $`z=(A,B,C)`$ and $`z_i=A,B,C`$ for $`i=X,Y,D`$. The pullbacks satisfy
```math
R_i^2=1,\quad R_XR_Y=R_YR_X,\quad
 (R_XR_D)^4=(R_YR_D)^4=1.                                        \tag{5}
```
For the braid, apply the integral identity of the braid note with the direction in the other pencil fixed. The input can first be taken at $`b`$ near $`3/5`$ and $`s`$ slightly greater than one for the outgoing version of (2) there, so its tails are bounded. All intermediate powers can be integrated against the locally integrable angular kernels: near a quadratic root the exponents introduced by multiplication are close to $`0`$ and $`-1/5`$, and the input is bounded. Equivalently test the two outside variables away from the roots and use the explicit kernel change of variables. The finite formulas agree on this open set and thus as rational matrices. Inversion gives the same relation for the pullbacks. The other braid uses the other coordinate. This also explains why a coefficient space indexed only by $`d`$ is unnecessary.

## 2. Summing the reflected matrices

The group $`W`$ of (1) is the affine reflection group with fundamental triangle
```math
x\ge0,\quad y\ge0,\quad x+y\le1
```
on the plane $`(x,y,z_0)`$ with $`x+y+2z_0=1`$, using additive coordinates for $`A,B,C`$. The two coordinate reflections change the signs of $`x,y`$, respectively, and $`D`$ takes $`(x,y)`$ to $`(1-y,1-x)`$. The angles of the triangle are $`\pi/2,\pi/4,\pi/4`$, giving the presentation (5). A real root is the image of one of the three coordinate forms under these reflections. Its positive choice is the one positive in the interior of the triangle. Such a form has nonnegative integral coefficients in $`x,y,z_0`$, since its values on the three vertices are nonnegative and the coordinate transformations are integral. Let $`m_\beta=A^{b_1}B^{b_2}C^{b_3}`$ for the root $`\beta=b_1 x+b_2 y+b_3 z_0`$.

We recall the elementary facts used in the sum. For a shortest word from one triangle to another, the crossed walls are exactly the walls separating them, each once. This follows by joining generic interior points by a straight segment and perturbing it off the vertices. Thus for a reduced word $`i_1\cdots i_l`$, the successive arguments of the matrices in $`R_{i_1}\cdots R_{i_l}`$ are monomials of distinct positive roots. The multiset is independent of the chosen reduced word, since it records those walls on the initial side. The sign changes of a single simple reflection permute all positive roots except its own, which changes sign. These descriptions may also be checked by following adjacent triangles. Each wall determines its positive root uniquely: the linear parts of the coordinate forms on the plane have two possible lengths, one for the axis walls and the other for the diagonal walls.

Set $`N=3`$, and put
```math
U_i=-z_i^N R_i,\qquad
    \mathcal D(z)=\prod_{\beta>0}(1-m_\beta^N).
```
The involutions $`U_i`$ obey the same braid relations, since the scalar product along either reduced word is the same. Write $`U_w`$ for the operator along a reduced word. Let $`e`$ denote the constant vector $`f_{ij}=1,\ g_{ij}=0`$. Define
```math
\boxed{\displaystyle
          H(z)=\frac{\sum_{w\in W}U_w e}{\mathcal D(z)}.}          \tag{6}
```
The numerator converges normally on the unit polydisk, and the denominator is nonvanishing there. In fact every factor of a reduced word has norm at most $`K|m_\beta|^{N-2}`$ by (4), for uniformly bounded $`K`$ on compact subsets. The number of roots of total degree at most $`n`$ is at most $`(n+1)^3`$, so for $`l`$ distinct positive roots the sum of their degrees is $`\gg l^{4/3}`$ for large $`l`$. On a closed polydisk of radius $`\rho<1`$ this gives a bound $`K^l \rho^{c l^{4/3}}`$, which sums even against $`3^l`$ words. All nonempty words vanish at the origin. Hence $`H(0)=e`$.

For nonzero coordinates the sums and products continue meromorphically to $`|q|<1`$. To see this, the linear parts on the plane of the real roots form a finite set, since the linear actions are signed permutations. Hence for every positive root the exponent vector is $`n(1,1,2)+v`$ for $`v`$ in a fixed finite set and integers $`n`$ bounded below. On any compact subset of this domain all but finitely many root monomials decay geometrically with $`n`$. The exceptional roots occur at most once per word, so their finitely many possible matrix denominators can be cleared simultaneously. The other factors give a normally convergent sum by the same estimate, now using a quadratic lower bound for the sum of the translation indices. This proves the continuation. In particular the reindexing by $`w\mapsto iw`$ is justified away from the poles. The numerator of (6) is fixed by $`U_i`$. As $`\mathcal D(iz)=-z_i^{-N}\mathcal D(z)`$, we conclude
```math
R_X H=R_Y H=R_D H=H.                            \tag{7}
```
Thus, at the primes in this note, the three angular identities hold on one common local family. There is still freedom to multiply the entire solution by a function of $`q`$.

## 3. Removing the artificial wall poles

There is a sharper choice than $`N=3`$. Replace the basis $`L_C`$ in (2) by $`C L_C`$, so $`g_{\rm old}=C g_{\rm new}`$. The two inverse squares in (4) become inverse first powers. On each edge the new divisor matrix is
```math
\frac1{1-\lambda C}
       \begin{pmatrix} C(1-\lambda)&\lambda(C-1)\\
                           C-1&1-\lambda\end{pmatrix}.
```
Thus $`U_X=-A R_X`$, $`U_Y=-B R_Y`$, $`U_D=-C R_D`$ have matrices regular at zero and the last is divisible by $`C`$. Take the same sum as (6) with $`N=1`$, now divided by $`(1+\lambda)^2`$ as well. It still converges normally away from the stated denominators. In any reduced word there are at most two consecutive letters among $`X,Y`$, since they are commuting involutions. Hence there are at least $`(l-2)/3`$ divisor letters. Their distinct monomials alone supply the decay used in §2. The constant term of the numerator now gets contributions precisely from $`1,X,Y,XY`$. The first-coordinate and second-coordinate weighted operations on a constant are both $`\lambda`$ at zero, so that term is $`(1+\lambda)^2 e`$.

The new wall denominator is $`\prod_{\beta>0}(1-m_\beta)`$. All of its apparent poles cancel. At a simple wall $`z_i=1`$ the corresponding $`M_i`$ is the identity, hence the weighted pullback $`U_i`$ negates the value there. Each point of that wall is fixed by the parameter reflection, so the invariant numerator is zero there away from any other poles. An arbitrary real wall is carried to a simple wall by an element of $`W`$. On a dense open subset of the wall the intervening matrices are invertible since the other monomials avoid $`p,p^{-1}`$, and none of the matrices evaluated at one is singular. Thus the numerator vanishes on each wall. Locally clear the finitely many possible matrix denominators and use divisibility by each distinct wall equation in holomorphic germs. The real root monomials are primitive because they are integral invertible transforms of individual coordinates. Their wall equations have no common divisorial factors. This proves cancellation even at intersections, leaving only possible matrix poles $`m_\beta=p`$.

Denote the sharper solution by $`H^{\rm reg}`$. At $`A=B=0`$ it has the particularly simple specialization, for every finite $`d`$,
```math
H^{\rm reg}(0,0,C)(v,w)
                        =1+C+\cdots+C^d.                          \tag{8}
```
Indeed the only positive root monomial surviving there is $`C`$. Every nonzero term in the numerator has at most one $`D`$, which must be the first letter if it occurs. The words with that initial $`D`$ sum to $`-C`$ times the pullback of $`(1+\lambda)^2 e`$, evaluating to $`-(1+\lambda)^2 C^{d+1}`$. Division by the two factors yields (8), first for $`|C|<1`$. This identifies the ordinary divisor sum as the initial condition of a three-reflection solution.

## 4. Which coefficients can have poles?

Remove the two simple radial factors by considering the coefficient of $`C^k`$ in each exact angular bidepth $`(i,j)`$ of
```math
(1-\lambda A)^{\mathbf1_{i=0}}
                (1-\lambda B)^{\mathbf1_{j=0}}H^{\rm reg}.
```
The coefficient is polynomial in $`A,B`$, with degrees at most $`k-i`$ and $`k-j`$ respectively, and is palindromic with respect to each of those degrees. In particular it vanishes if either exceeds $`k`$ in depth. To see this, in the root systems just described the positive roots with zero $`C`$-exponent are precisely the two end roots. This follows by considering the walls through $`x=y=0`$ of the fundamental triangle. The only possible simple denominators at $`A=p`$ or $`B=p`$ affect respectively the constant component in that coordinate. Indeed a reduced word with the root $`A`$ in its wall list can be written starting with $`X`$, by reflecting first across that separating wall. In (4) its simple pole is projected onto $`P_v`$. The other matrix factors have distinct positive roots and hence are regular at the generic point of that wall. The same argument applies to the root $`B`$. Evaluation of the tail in a finite angular projection introduces only nonnegative powers of $`C`$ by (3).

For clarity the argument at $`C=0`$ can be made directly by local normal convergence. With $`A,B`$ bounded in any fixed compact set and $`C`$ sufficiently small, the roots involving $`C`$ are uniformly small, except for a finite list that also tends to zero. This follows from the bounded differences of their exponent vectors from multiples of $`(1,1,2)`$. After clearing the two radial factors on the relevant projections the remaining wall factors $`1-A,1-B`$ cancel as in §3. Thus each indicated coefficient extends holomorphically to the whole finite $`A,B`$ plane. Apply $`R_X`$ in pullback form: the coefficient after radial clearing equals $`A^{k-i}`$ times that coefficient at $`1/A,B`$. The formula for $`i=0`$ uses cancellation of the numerator $`1-\lambda/A`$ against the transformed radial factor. For $`R_Y`$ use $`B^{k-j}`$ similarly. Holomorphy at zero and these two inversion laws prove the assertion. The same reasoning in the $`C`$ variable for fixed finite $`d`$ uses the fact that on evaluating the outermost $`D`$, its potential matrix denominator at $`C=p`$ cancels in the pointwise expression $`C^d H^{\rm reg}(AC^2,BC^2,C^{-1})`$.

The absence of rational ramification was used in (3). On a ramified disk the unequal depths in (9) of [`incidence-pair.md`](incidence-pair.md) can be arbitrarily large. The finite matrices in (4) do not cover those primes.

## 5. A finite construction with arbitrary ramification in one coordinate

For the induction in [`incidence-recursion.md`](incidence-recursion.md) we only need the subgroup $`X,D`$ with the second direction fixed. The polynomial in the first direction is then an integral binary quadratic $`Q`$. Drop $`B`$ from (1) and put $`d(v)=v_p(Q(v))`$ for primitive $`v`$. No assumption on ramification or content is needed for the following seed.

**Claim.** There exists a regular series $`H_Q(A,C;v)`$, with leading coefficient one, satisfying the $`X,D`$ equations in the sense of (2)–(3) of the recurrence note, with $`j=0`$. Here the zero-depth identity uses the same radial denominator. We give an alternative to the sublattice proof, with no choice of cyclic vector.

Write
```math
L_A=\frac{1-\lambda/A}{1-\lambda A}P_0+
                              \sum_{r\ge1} A^{-r}\Delta_r,
       \qquad J(A)=\frac1{1-\lambda A},\quad j(A)=\frac{1-A}{1-\lambda A}.
```
Here $`L_A`$ is the inverse angular transform in the first coordinate. Use $`R_X f=L_A f(1/A,AC)`$ and $`R_D f=C^d f(AC^2,1/C)`$. By (1) of the braid note these generate a group of order dividing eight with the indicated parameter actions. We start with a nondegenerate quadratic. Sum the weighted pullbacks $`U_X=-A R_X,\ U_D=-C R_D`$ applied to $`J`$ over the eight words
```math
\{1,D,XD,DXD\}\{1,X\}.
```
After division by $`(1-A)(1-C)(1-AC)(1-AC^2)`$, the result is invariant under the two unweighted pullbacks by the same wall argument as in §2. In this finite case there is the explicit numerator
```math
\begin{split}
 N={}& j(A)\left[1-A^2 C^{4+d} L_{AC^2}[(AC)^d]\right]\\
    &-j(AC^2)\left[C^{1+d}-A^2 C L_A[(AC)^d]\right].              \tag{9}
 \end{split}
```
Inside $`L`$ the exponent uses the integration direction. Outside it uses the output direction. Indeed $`R_X J=J`$, so the last letter pair sums to $`j(A)`$. Direct substitution in the four left representatives gives (9). For generic directions and parameters all formulas are meromorphic. For example at a fixed nonroot the angular transforms in (9) are finite sums of projections: the input $`(AC)^d`$ is constant on the disk of depth $`d(v)+1`$ about $`v`$, and its integrals at the finitely many other levels continue by geometric sums near the simple roots. The word identity uses Fourier inversion and (2) of the braid note. In the length-four braid applied to the constant input we can begin near the integrable values in that proof. Intermediate angular integrals are continued as distributions, or the final expressions can be tested off the finitely many roots.

Here are details verifying regularity of the expansion, which does not follow just from group invariance. In $`L`$ expand the input as $`\sum_{\ell\ge0}(AC)^\ell I_\ell`$, with $`I_\ell=\mathbf1_{d=\ell}`$. At the output direction
```math
\Delta_r I_\ell(v)=0
                           \quad\text{for }r>\min(\ell,d(v))+1.
```
This holds because $`I_\ell`$ depends only on depth $`\ell+1`$ and is constant on the disk of depth $`d(v)+1`$ about $`v`$. The constant multiplier of $`L`$ has at worst a simple pole at zero. Thus in the last term of (9) the exponents satisfy $`2+\ell-r\ge1`$ in $`A`$ and $`1+\ell\ge1`$ in $`C`$. In the first line's transformed term the corresponding lower bounds are $`2+\ell-r\ge1`$ and
```math
4+d+\ell-2r\ge2+|d-\ell|.
```
Consequently at each finite output valuation every coefficient is a finite sum. Uniform angular depth needs more care. In the first line $`d+\ell-2r`$ can be small for unbounded $`d,\ell`$. The cancellation that restores finite depth is as follows.

At every simple root take a small disk in an affine chart with root coordinate $`v_0`$, on which $`d(v)=b_0+v_p(v-v_0)`$ for a fixed integer $`b_0`$. Set $`Y=AC`$ and $`M=AC^2`$. In the first line the factor $`C^d L_M[Y^d]`$ at a point of depth $`n=v_p(v-v_0)`$ has, for the deep projections at levels $`l`$ up to $`n`$, terms proportional to
```math
C^{b_0+n}Y^{b_0}M^{-l}Y^{l-1},
```
with a fixed coefficient depending on $`Y`$. The last level $`n+1`$ has the same shape with a different fixed coefficient. This follows by averaging the geometric tail: the mean of $`Y^d`$ on the root disk of depth $`l`$ is $`Y^{b_0+l}(1-\lambda)/(1-\lambda Y)`$ once $`l`$ is large enough. Earlier levels have bounded depth and their contribution has a factor $`C^{b_0+n}`$. Since $`Y/M=1/C`$, the deep terms at fixed displacement $`n-l`$ are independent of $`n`$. They form a geometric string in $`C`$. Therefore every coefficient of bounded $`C`$-degree stabilizes for large $`n`$. This proves local constancy including extension to the roots. Away from those finitely many disks the valuations are uniformly bounded. The expansion is normally convergent for sufficiently small $`|A|,|C|`$ by the same bounds, using the geometric string in the root disks. Equivalently one can use the direct bound by the sum over $`\ell,r`$ with the two displayed exponent lower bounds at each output $`d`$, which is uniform in $`d`$.

Each apparent wall pole is removable at fixed finite $`d`$. At $`A=1`$ and $`AC^2=1`$ use $`L_1=1`$ in (9). At $`C=1`$ the two brackets agree. At $`AC=1`$ the input to both transforms is constant and the two scalar terms cancel by direct substitution. Clearing the two radial denominators and the geometric mean denominator $`1-\lambda AC`$ leaves polynomials in $`A,C`$ at fixed finite $`d`$, since there are only finitely many nonzero depth projections there. No other denominators are needed for a simple quadratic root. Thus the coefficient at fixed $`A`$-degree is polynomial in $`C`$ at each finite $`d`$, and the $`D`$ symmetry gives exactly its reversal of degree $`2i+d`$. The $`X`$ symmetry at fixed $`C`$-degree holds after clearing $`1-\lambda A`$ at depth zero. To justify this last comparison as a projection identity, fix $`A\ne0`$ away from $`1,p,1/p`$ and take $`|C|`$ small. Both series in the $`X`$ equation converge as angular functions, by the root-disk calculation above. Fourier inversion on any fixed angular projection involves only its finite multiplier. Comparing the resulting $`C`$-coefficients gives the radial and positive-depth reversals, then the regular Taylor identities at $`A=0`$. In particular the constant coefficient of the seed is one by (9). For a nonzero degenerate quadratic one may instead take a limit of nondegenerate forms, as described below.

For completeness take nondegenerate integral quadratics $`Q_n`$ tending coefficientwise to the given nonzero degenerate $`Q`$. At each fixed bidegree $`i,k`$ the seed coefficients are bounded uniformly in $`Q_n`$. Indeed in the problematic term of (9) there are at most $`2k+1`$ possible $`\ell`$ by $`|d-\ell|\le k`$, and for each such $`\ell`$ at most $`i+1`$ positive depths by the lower bound on the $`A`$-exponent. Each projection has norm at most two. The other terms and the finitely many coefficient operations for the denominators give the same type of uniform bound. The $`X`$ equation already proved bounds the depth by $`k`$, since at higher positive depths the reversed polynomial has negative degree. Thus these coefficients live in fixed finite-dimensional spaces. A diagonal subsequence converges at every bidegree. The linear identities for $`X`$ pass to this limit, and those for $`D`$ pass at any direction of finite $`Q`$-valuation since that valuation stabilizes. This proves existence also for the degenerate fiber. The identically zero quadratic is never needed.

## 6. Convergence from the triangular algorithm

Assume the consistency argument in the recurrence note, choosing zero angular mean at each free positive tie. The full three-variable formal series then converges normally on a polydisk **uniformly in the good prime and the form**. Here is a direct bound. Put $`n=i+j+k`$ and use the supremum norm of each coefficient. Conditional averaging has norm at most one and a depth difference has norm at most two. In (4) of the recurrence note each positive-depth summand in $`X`$ uses a decrease in $`i`$ by at least one, with at most one summand per size of decrease. The constant part uses at most three further terms of strictly smaller total index and coefficients bounded by one. If all smaller coefficients have norm at most $`D^m`$ at total index $`m`$, then
```math
\|X\|_\infty,\|Y\|_\infty
            \le D^n\left(\frac2{D-1}+\frac3D\right).
```
Thus the particular solution $`H^*`$ has at most twice this bound. In each free cell choose a point in the already prescribed part. Its required correction has norm at most $`D^{n-1}+\|H^*\|_\infty`$. At a positive tie subtracting the angular mean costs at most the same bound. In the forced cases no correction is needed. The geometric tails cost no increase. Taking $`D=32`$ yields
```math
\|H_{ijk}\|_\infty\le32^{i+j+k}.                  \tag{10}
```
This controls the solution for $`\max(|A|,|B|,|C|)<1/32`$ even on the ramified disks. It does not justify convergence at the central boundary or meromorphic continuation of the global series.

## 7. Bounds in a single index

For the normalization of §6 there are absolute constants $`K,D,c`$ such that at every good odd prime
```math
\|H_{ijk}\|_\infty\le K D^{\min(i,j,k)}(1+i+j+k)^c.        \tag{11}
```
The issue is uniformity as a quadratic fiber approaches a double root. Write $`m_0=2i+2j`$. For $`k>m_0`$ the divisor reversal gives
```math
H_{ijk}=
 \begin{cases}
    H_{ij,m_0+d-k}, &d<k,\\
    H_{ij,m_0}, &d\ge k .
 \end{cases}                                                    \tag{12}
```
Negative indices have value zero. In the second case smoothness permits a lift with valuation exactly $`k`$, leaving the two directions unchanged through depth $`k`$. Both coefficients have depth at most $`k`$. This gives a bound $`32^{3(i+j)}`$ independently of $`k`$. Conversely the geometric tails in $`i,j`$ give the bound $`32^{3k}`$.

Fix $`i,v`$ and set $`Q(w)=F(v,w)`$, primitive by finiteness of the projection on the special fiber. Use the decomposition of §6 of [`incidence-recursion.md`](incidence-recursion.md) with the seed $`H_{Q'}`$ from (9) above. If $`g_{tl}(y)=[B^t C^l] H_{Q'}(B,C;y)`$ and $`d'=v_p(Q'(y))`$, then
```math
\begin{split}
  |g_{tl}(y)|&\le K_0(1+t+l)^{c_0},\\
  g_{0l}(y)&={\bf1}_{d'\ge l},\\
  g_{tl}(y)-g_{t,l-1}(y)&=0
       \quad\text{if } 2t<l\le d'
       \quad\text{and }\nabla Q'(y)\in p^t\mathbb Z_p^2.          \tag{13}
 \end{split}
```
These hold with absolute constants even for forms with content. The first follows from the counting bounds at the end of §5. Expanding the fixed number of geometric denominators requires at most a polynomial number of operations with coefficients of absolute value at most two. The second follows by putting $`B=0`$ in (9).

For the last identity take $`d'<\infty`$ first. In the transformed terms of (9), a positive depth $`r`$ can contribute at order $`t`$ only for $`r\ge 2+\ell-t`$, by its $`B`$-exponent. If $`2r\ge\ell+3`$, the quadratic on the depth-$`(r-1)`$ disk is constant modulo $`p^{\ell+1}`$ by Taylor expansion, since both $`r-1+t`$ and $`2r-2`$ are at least $`\ell+1`$. This would make the projection vanish. Thus $`2r\le\ell+2`$ for every contributing positive depth. In the term with $`C^{4+d'}`$ the resulting $`C`$-degree is at least $`d'+2`$. In the term with $`C L_B`$ the initial $`C`$-degree $`1+\ell`$ is at most twice the initial $`B`$-degree $`2+\ell-r`$. Both inequalities also hold for the mean multiplier, which starts at exponent $`-1`$. After multiplying by $`1-C`$, all further denominator factors cost at most two powers of $`C`$ per power of $`B`$. The untransformed terms have degrees at most $`2t`$ or at least $`1+d'`$. This proves (13). Local constancy extends the conclusion to roots, and the limiting construction of §5 covers degenerate forms.

At an allowable starting ball of depth $`R`$ and degree $`j`$ put
```math
k=R+2j,\qquad M=2R+2j-2i .
```
The ball is contained in $`d\ge M`$ and contributes the series
```math
b\, B^{j+\delta} C^k\lambda^\delta
                H_{p^{-M}Q(g\cdot)}(B,C;[g^{-1}w]),               \tag{14}
```
where $`g,\delta`$ are as in (11) of the recurrence note and $`b`$ is the scalar chosen at this step. Since $`M\le2R`$, necessarily $`0\le j\le i`$. Indeed, a unimodular change preserves primitivity, and the subsequent diagonal substitution multiplies the three coefficients by $`1,p^R,p^{2R}`$.

We claim that
```math
b=0\quad\text{if }R>2i.                   \tag{15}
```
At a step with $`R>0`$, evaluate within the ball and take the first difference in $`k`$, subtracting the coefficient at $`k-1`$ with the same $`i,j`$. All previous steps have already reproduced that coefficient. An earlier starting ball at the same $`j`$ contributes zero to this difference. Indeed $`\delta=0`$ is necessary, and in this case $`d-M_{\rm old}\ge2(R-R_{\rm old})`$, so the second line of (13) applies at both indices.

Consider a previous ball with $`j_0<j`$, parameters $`R_0,M_0,k_0,g_0`$, and displacement $`\delta`$ at $`w`$. Put $`h=j-j_0`$, $`L=R-R_0`$. The relevant orders in its seed are
```math
t=h-\delta,\quad l=L+2h,\quad
  d'=d+2\delta-M_0\ge 2L+2h+2\delta .
```
Only $`\delta\le h,\ L\ge-2h`$ need be considered. **If $`L>0`$ the previous ball contributes zero to the difference.** Indeed $`2t<l\le d'`$. To check the derivative bound, write $`y=p^\delta g_0^{-1}w`$, complete $`y,w`$ separately to integral bases by vectors $`e,u`$, and write $`g_0 e=cw+p^{R_0-\delta}\epsilon u`$ with $`c`$ integral and $`\epsilon`$ a unit, by determinants. Eligibility of the current ball gives $`v_p(\partial_u Q(w))\ge M-R`$ by differencing $`Q(w\pm p^R u)`$. Hence the derivative of the transformed form in direction $`e`$ at $`y`$ has valuation at least
```math
\min(\delta+d-M_0,\ R_0+M-R-M_0)
                              \ge \min(\delta+2L+2h,L+2h).
```
In the radial direction the valuation is at least $`d'`$. This proves the assertion by (13).

Now induct on $`j`$. If $`R>2i`$, all nonzero lower starting balls satisfy $`L>0`$ by induction. We also have $`k>m_0`$ and $`d\ge M\ge k`$, so the first difference of the actual coefficients is zero by (12). Thus the newly chosen $`b`$ must vanish, proving (15). This argument includes $`j=0`$ without lower terms. In particular the expansion is finite even at a double root.

Let $`b_j`$ be the supremum of the absolute values of the amplitudes at this $`j`$, for the fixed $`i,v`$. We bound these successively. At $`R=0`$ take the coefficient itself instead of a first difference. There is then no earlier ball at the same $`j`$ and every previous $`R_0`$ is at least $`R`$. Thus in both cases the lower terms which can contribute satisfy $`0\le R_0-R\le 2h`$. In particular $`l\le 2h`$. At a fixed $`R_0,w,\delta`$ the number of depth-$`R_0`$ balls with that displacement is at most $`2p^\delta`$. For positive $`R_0-\delta`$ they lie in the depth-$`(R_0-\delta)`$ ball containing $`w`$, and for zero use the total number of balls. The factor $`\lambda^\delta`$ in (14) cancels this growth. Summing over the $`2h+1`$ possible depths and at most $`h+1`$ displacements, and using (10), (13) and (15), gives
```math
b_j\le 2\cdot 32^{6i}
            + K_1\sum_{h=1}^j (1+h)^{c_0+2}b_{j-h}.              \tag{16}
```
Choose $`T>1`$ so that $`K_1\sum_{h\ge1}(1+h)^{c_0+2}T^{-h}<1/2`$. Induction gives $`b_j\le4\cdot 32^{6i}T^j`$.

Finally at arbitrary output $`j,k,w`$, sum (14) over at most $`(i+1)(2i+1)`$ choices of starting index and depth. There are at most $`1+j`$ displacements per pair, with the same cancellation in the number of balls. By (13) this gives a bound exponential in $`i`$ times a polynomial in $`1+i+j+k`$, as claimed. Reverse the two coordinates and use the earlier $`32^{3k}`$ estimate to obtain (11).

In particular the series converges normally where $`|A|,|B|,|C|<1`$ and $`D\min(|A|,|B|,|C|)<1`$. The bound persists, with new constants, after multiplication by any scalar series in $`q`$ whose coefficients are uniformly exponentially bounded. This follows by convolution along $`(1,1,2)`$.
