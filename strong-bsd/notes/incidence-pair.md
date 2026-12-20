# Incidence between two quadratic pencils

Here the two primitive coordinates are independent and symmetric. One can extract the global series of [`global-reflections.md`](global-reflections.md) by taking a residue in either coordinate. A third specialization supported exactly on the incidence curve follows by a one-variable continuation. We also determine the angular depth restrictions imposed by ramification. None of these statements assumes simultaneous continuation to the common boundary.

## 1. The two maps

Let $`X`$ be a locally soluble genus-one curve with distinct rational line bundles $`B_1,B_2`$ of degree two, and write $`x,y:X\to\mathbb P^1`$ for their maps. On the elliptic curve one may use $`|2O|`$ and $`|O+T|`$ for a nonzero rational point $`T`$. The two maps together embed $`X`$ as a smooth curve of bidegree $`(2,2)`$, say $`F(v,w)=0`$ for an integral primitive form. Indeed over the algebraic closure the two involutions have the form $`P\mapsto T_i-P`$ with distinct $`T_i`$. No pair of distinct points is identified by both, and the two sets of fixed points are disjoint, so the map separates points and tangent vectors. The degrees give the bidegree.

Write $`F_1,F_2`$ for the binary quartic discriminants of the two fibers, choosing the usual quadratic discriminant. Enlarge the finite exceptional set $`S`$ so that $`p\notin S`$ implies odd characteristic, good reduction of the data, both projections finite flat of degree two and disjoint ramification. In particular the two local joint weights have the same scalar functions, depending only on $`p`$ and the common trace $`a_p`$.

Let $`a,b`$ denote the exponents for the two height variables and $`s`$ the ideal variable. Put $`u=a+b+s-2,\ q=p^{-2u},\ X_s=p^{1/2-s},\ z=p^{-s}`$. Using $`h^*,C`$ as in the global calculation, put
```math
h=h^*(X_s),\qquad e=C(X_s)(h^*(1/X_s)-h^*(X_s)).
```
These depend on $`p,s,u`$. At a good place set
```math
V_p(v,w)=(1-z)h
          \left(1+(1+p^{-1})\sum_{j=1}^{v_p(F(v,w))}(pz)^j\right)+e.
                                                                    \tag{1}
```
At $`F=0`$ use the infinite geometric sum, initially $`\Re s>1`$. All representatives at $`p`$ are primitive. Elsewhere use the compact split tests for the respective pencils.

If $`P_j^v,P_j^w`$ are the two conditional averaging operators given the projective direction modulo $`p^j`$, with $`P_0`$ full averaging, then
```math
P_0^w V_p=G_{1,X_s}^*(v),\qquad
          P_0^v V_p=G_{2,X_s}^*(w).                               \tag{2}
```
For fixed $`v`$, the number of directions $`w\bmod p^j`$ on the curve is $`R_j(F_1(v))`$ in the notation of the pencil note. In fact the quadratic can be moved to an affine chart missing all its roots modulo $`p`$, with unit leading coefficient. Completing the square gives the asserted count. There are $`p^j(1+1/p)`$ directions, so averaging (1) gives (2) by the local root series. Interchange the two projections for the other equality.

## 2. Two residues

For primitive integral directions $`(v,w)`$ modulo signs write $`H_i,\rho_i`$ for the pencil heights and angular cutoffs of the global note. Initially take $`\Re a,\Re b>1,\ \Re s>6`$. Set
```math
\mathcal I(a,b,s)=\sum_{v,w}
 \frac{\rho_1(v)\rho_2(w)}{H_1(v)^a H_2(w)^b}
                  \prod_{p\notin S}V_p(v,w),                      \tag{3}
```
including the incidence directions. Here $`u`$ has large real part, and the estimates of the global note apply with effective height exponent $`a+b-1`$. In particular each $`V_p=1+O(p^{-2})`$ uniformly on compact subsets, also on incidence. For example $`1-p^{-2(a+b-1)}`$ stays away from zero uniformly and $`h^*(1/X_s)=1+O(p^{-2\Re(a+b-1)}+p^{-\Re(s+2(a+b-1)-1)})`$; in (1), $`C(X_s)=1+O(|X_s|^2)`$. These estimates give a summable bound $`O(p^{-2})`$ for the constant error, which suffices even when $`\Re(a+b-1)`$ is just above one.

Let $`c_i(\rho_i)`$ be the real residue of the unweighted primitive pencil Dirichlet series $`\sum \rho_i H_i^{-b}`$ at one, and use a radial test of Mellin transform $`\widetilde\psi`$ as before. With $`\mathcal F_i`$ the corresponding global series, for real $`b\downarrow1`$,
```math
\boxed{\displaystyle
       \lim_{b\downarrow1}(b-1)\mathcal I(a,b,s)
           = c_2(\rho_2)\,\frac{\mathcal F_1(a,s)}{\widetilde\psi(a)}.} \tag{4}
```
There is also the exchanged identity with $`a\downarrow1`$. These are real residues in the initial range of the other variables. To prove (4), first fix $`v`$. Primitive residue counting on the compact split support makes the $`w`$ directions at any fixed good primes independent with projective probability measure. This follows by primitive lattice counting with the Chinese remainder theorem and partial summation. The series in (1) can be truncated uniformly in $`w`$ at each fixed prime. Summable uniform bounds permit passage through the whole product and the $`v`$ sum. Equivalently freeze $`u`$ at its limiting value at $`b=1`$ by uniform continuity of these products up to that boundary. Apply (2) and then the primitive expansion of $`\mathcal F_1`$. This proves (4).

## 3. Exceptional factors with prescribed marginals

To take a value at $`s=1`$ while keeping both residues, insert a factor $`V_p`$ also at each finite $`p\in S`$. Use nonnegative product cutoffs of positive mass. On each projective coordinate at $`p`$ let $`\mathbb E_i`$ be averaging against the probability proportional to
$`\rho_{i,p}|F_i|_p^{-1/2}`$ times primitive projective probability. This is its local measure in the primitive residue at one. Set
```math
T_p(v,w;s)=\sum_{j=1}^{v_p(F(v,w))}p^{(1-s)j},\qquad
 V_p=1+(1-\mathbb E_1)(1-\mathbb E_2)T_p.                         \tag{5}
```
This is one explicit choice. Both marginal averages are one. Consequently (4) and its exchanged version hold unchanged with these extra factors. The finite-place averages in that proof now include the compact exceptional cutoffs with their indicated measures.

Each of the three averaged terms in (5) is holomorphic and bounded uniformly in the directions on compact subsets of $`\Re s>0`$. Indeed on both compact supports every zero of $`F`$ in the integrated coordinate is simple, since both discriminants stay away from zero. A finite collection of local charts on the compact zero set gives a uniform $`O(p^{-j})`$ bound for the measure of $`v_p(F)\ge j`$ in the integrated coordinate. This follows in each chart by the inverse function theorem with the other coordinate as parameter. On the remaining compact set the valuation is bounded. The geometric series after integration proves the assertion.

Use $`\mathcal I`$ henceforth with (5) included. For sufficiently large $`\Re a,\Re b`$ its continuation in $`s`$ from (3) satisfies
```math
\boxed{\displaystyle
 \mathcal I(a,b,1)=\frac{-1}{2\zeta^S(2)}
  \prod_{p\notin S}h^*_{p,q_p}(p^{-1/2})
  \sum_{P\in X(\mathbb Q)}
    \frac{\rho_1(x(P))\rho_2(y(P))}
     {H_1(x(P))^a H_2(y(P))^b},\quad q_p=p^{-2(a+b-1)} .}         \tag{6}
```
Here terms outside the compact supports are omitted as before. In particular this is zero for a nontrivial torsor. The proof uses the integral incidence model to identify the rational pairs without an orientation multiplier, since the two projections together embed $`X`$.

### Pairs off the curve

Work on $`3/4<\Re s<7`$ and take $`\Re a,\Re b`$ large. For $`p\notin S`$, write $`B_p=(1-z)h+e`$. Uniformly in this strip, increasing both real height exponents if necessary, we have $`h=1+O(p^{-5})`$, $`e=O(p^{-5})`$. This follows from the small-$`q`$ bounds on the annulus in the global note. Both errors tend to zero uniformly also at every fixed prime as $`\Re(a+b)\to\infty`$. Thus $`B_p\ne0`$ and its inverse is bounded in this range. If $`M=F(v,w)\ne0`$ the good product continues as
```math
\frac1{\zeta^S(s)}\prod_{p\notin S}\frac{B_p}{1-z}
                  \prod_{p\mid M,\ p\notin S}\frac{V_p(v,w)}{B_p}. \tag{7}
```
The first product converges normally. The second and the finitely many exceptional factors together are $`O((1+|M|)^c)`$ for an absolute exponent $`c`$ after allowing constants for fixed data. Indeed a valuation $`r`$ contributes at most $`O((1+r)p^{r/4})`$, up to fixed constants, by the finite geometric sum. Since $`|M|\ll\|v\|^2\|w\|^2`$, the whole off-curve sum after stripping $`1/\zeta^S(s)`$ converges normally. The zero of that reciprocal at one removes all these terms.

### Pairs on the curve

Here (1) gives $`(1-z^2)h/(1-pz)+e`$. The continued good product equals
```math
\frac{\zeta^S(s-1)}{\zeta^S(2s)}
          \prod_{p\notin S}\left(h+\frac{1-pz}{1-z^2}e\right).
```
The product of brackets converges normally on the stated strip. At an exceptional prime (5) is $`p^{1-s}/(1-p^{1-s})`$ plus a uniformly holomorphic term, so $`(1-p^{1-s})V_p`$ takes the value one at $`s=1`$. These factors cancel precisely the omissions in $`\zeta^S(s-1)`$. Now $`\zeta(0)=-1/2`$ and every good bracket becomes $`h`$, proving (6). All residue and specialization assertions used only convergence in the large-exponent domains.

Formula (5) is a source of freedom. Multiplying its centered summand by an arbitrary constant at just one exceptional place preserves the two coordinate residues and multiplies (6) by that constant. Thus a comparison that used only the two marginals would lose a necessary normalization. Additional symmetry or arithmetic information is required.

## 4. Depths in the two projective coordinates

Fix a good prime. Normalize the measure $`\nu`$ on the incidence curve by assigning mass $`p^{-j}`$ to each smooth residue class of level $`j\ge1`$. This is compatible by smooth lifting. View it as a measure on the product of the two projective probability spaces. Its simultaneous conditional density at depth $`j`$ is
```math
M_{jj}=(1+p^{-1})^2 p^j\,\mathbf1_{p^j\mid F(v,w)}
                       \quad(j\ge1).
```
Write $`M_{ij}=P_i^vP_j^w\nu`$ and $`\Delta_i=P_i-P_{i-1}`$ for $`i>0`$, $`\Delta_0=P_0`$. Formula (1) is a scalar plus
$`(1-z)h(1+p^{-1})^{-1}\sum_{j\ge1} z^j M_{jj}`$.
For a pair of depths $`(i,j)\ne(0,0)`$ the corresponding component therefore equals
```math
\frac{h}{1+p^{-1}}\,z^{\max(i,j)}
                                \Delta_i^v\Delta_j^w\nu.           \tag{8}
```
Indeed the conditional averages commute and a given component appears exactly from $`\max(i,j)`$ onward.

On the residue disks of the incidence curve where both projections are étale, the only nonzero components with $`i,j\ge2`$ have $`i=j`$. Near ramification of the first projection the only possibilities with $`i,j\ge2`$ have $`i>j`$. At the other ramification they have $`j>i`$. To see this, on an étale disk in both coordinates $`M_{ij}=M_{kk}`$ with $`k=\min(i,j)`$, since the graph maps congruence disks isometrically. At ramification of the first projection write $`v=f(w)`$ in local coordinates. Congruence of $`w`$ to depth $`l\ge1`$ gives congruence of $`v`$ to at least $`l+1`$ by the derivative condition. Hence $`M_{ij}=M_{i,i}`$ whenever $`i\le j+1,\ j\ge1`$, with both sides evaluated on this disk. Taking the differences shows that $`i\le j`$ gives zero for $`i,j\ge2`$. The case $`j>i`$ at the other ramification follows by interchange. Outside the incidence disks all components of depths at least two in both coordinates vanish. The restrictions to depths at least two avoid replacing a depth-one conditional average by the global mean.

For a more precise formula at the first ramification, use coordinates giving $`v=w^2`$ on the disk after translation and unit changes. Such coordinates follow by completing the square in the second coordinate and using the simple discriminant as first coordinate, all with unit Jacobians. For $`i\ge j\ge1`$ and $`d=v_p(w)`$ the density divided by $`(1+p^{-1})^2`$ is
```math
\begin{cases}
 p^{l}\mathbf1_{p^l\mid(v-w^2)},\quad l=\min(i,j+d),&j>d,\\
 p^i\mathbf1_{p^i\mid v},&j\le d,\ i\le 2j,\\
 p^{2j}\mathbf1_{p^{2j}\mid v}\,R_{i-2j}(v/p^{2j}),&j\le d,\ i>2j,
 \end{cases}                                                       \tag{9}
```
where $`R_k(c)`$ counts solutions of $`t^2=c\bmod p^k`$. For the first line, squaring the disk $`w+p^j\mathbb Z_p`$ gives the uniform measure on $`w^2+p^{j+d}\mathbb Z_p`$. In the remaining cases this disk is $`p^j\mathbb Z_p`$, so substitute $`w'=p^j t`$ before counting. In particular both the equal-depth part and the unequal-depth corrections can be calculated without any unspecified angular transforms.

## 5. An incidence kernel with exact divisor reflection

We can instead impose an extra symmetry on the good-prime kernel, for pairs off the incidence curve. Use the involution
```math
\iota(a,b,s)=(a+s-1,b+s-1,2-s).
```
It fixes $`u`$. In this section use
```math
T=p^{1-a},\quad U=p^{1-b},\quad r=p^{1-s},\quad Q=rTU=p^{1-u},
 \quad M=(1-T)(1-U),\quad M'=(1-rT)(1-rU).
```
Write $`V_s(k)`$ for (1) at valuation $`k\ge0`$, with $`q=p^{-2u}`$ always held fixed. Set
```math
\mathcal V_p(k)=
    \frac{M'V_s(k)-r^{k+1}M V_{2-s}(k)}
                  {(1+p^{-1})(1-r)(1-Q)} .                       \tag{10}
```
This has two exact interpolation properties:
```math
\mathcal V_p(k) =r^k(\mathcal V_p(k)\circ\iota),\qquad
 \mathcal V_p(k)\big|_{a=1\ {\rm or}\ b=1}
               =\frac{V_s(k)}{1+p^{-1}}.                         \tag{11}
```
Indeed $`\iota`$ interchanges $`M,M'`$ and inverts $`r`$, and
$`M'-rM=(1-r)(1-Q)`$. Both assertions are meromorphic identities. At $`r=1`$ with $`u`$ large the two numerator terms agree, giving the removable value. The dependence of $`V`$ on $`X_s`$ is by powers of $`p^{-s}`$, so this cancellation holds for all arguments with $`p^{1-s}=1`$.

For distinct coordinates in the sense $`F(v,w)\ne0`$ define the globally invariant size
```math
N(v,w)=\prod_{p\notin S}p^{v_p(F(v,w))}
             =|F(v,w)|_\infty \prod_{p\in S}|F(v,w)|_p,
 \quad
     \Delta(v,w)=\frac{N(v,w)}{H_1(v)H_2(w)}.
```
The representatives are separately primitive. The quantity $`\Delta`$ depends only on the exceptional and real directions, by homogeneity. Include a scalar weight $`f(v,w)`$, initially bounded, and define
```math
\mathcal J_f(a,b,s)=
 \sum_{F(v,w)\ne0}
  \frac{\rho_1(v)\rho_2(w)f(v,w)}{H_1(v)^a H_2(w)^b}
               \prod_{p\notin S}\mathcal V_p(v_p(F(v,w))).         \tag{12}
```
Here we use no factors (5). Then
```math
\boxed{\mathcal J_f(a,b,s)
      =\mathcal J_{f\Delta^{1-s}}(a+s-1,b+s-1,2-s).}              \tag{13}
```
The identity holds by absolute convergence in the initial region below, interpreting the right side with its indicated weight. The equality of the products term by term follows from (11) and the definition of $`N`$. There is also a common continuation through $`s=1`$ when the two height exponents are large.

### The coordinate boundary is now a value

For $`\Re a,\Re b>1,\ \Re s>6`$, (12) is absolutely convergent. At fixed $`\Re a>1,\ \Re s>6`$ and real $`b\downarrow1`$ one has
```math
\boxed{\displaystyle
   \lim_{b\downarrow1}\mathcal J_1(a,b,s)
     =\frac{c_2(\rho_2)\zeta^S(2)}
             {\prod_{p\in S}(1-p^{-1})}
          \frac{\mathcal F_1(a,s)}{\widetilde\psi(a)}.}            \tag{14}
```
The same holds on interchanging the two variables. The pole of the primitive count has canceled in this normalization.

For the estimates write $`\lambda=p^{-1}`$. Uniformly for $`k\ge0,\ \Re a,\Re b\ge1,\ \Re s>6`$, the defining series bounds give
```math
V_s(k)=1+O(p^{-2}),\qquad
             r^{k+1}V_{2-s}(k)=-\lambda+O(p^{-2}).
```
To check the second bound, $`X_{2-s}=p^{s-3/2}`$, and
$`\lambda q X_{2-s}^2=p^{-2a-2b}`$. In the numerator series for $`h^*(X_{2-s})`$ at most the initial factor of $`(\sqrt\lambda X_{2-s};q)_n`$ is large. Its cost is multiplied by $`O(\sqrt\lambda |q|)`$ for $`n>0`$, by the explicit recurrence. Thus $`h^*(X_{2-s})=1+O(p^{-4})`$. The same bound holds for $`h^*(1/X_{2-s})`$. The reversed finite sum $`r^k[1+(1+\lambda)\sum_{j=1}^k r^{-j}]`$ equals $`1+O(\lambda+|r|)`$, and $`r(1-p^{s-2})=r-\lambda`$. This proves the estimate. The first estimate was used in §2 and holds up to the stated boundary. It follows that
```math
\mathcal V_p(k)=1-\lambda(T+U-TU)+O(p^{-2}).                 \tag{15}
```
For $`\Re a,\Re b>1`$ the bound is summable after subtracting one. With fixed $`\Re a>1`$ the quotient $`\mathcal V_p(k)/(1-p^{-b})`$ differs from one by $`O(p^{-2}+p^{-\Re a})`$ even at $`\Re b=1`$. In (12) extract $`1/\zeta^S(b)`$. The remaining factors converge uniformly to their values as $`b\downarrow1`$, and at that point the product on each pair equals $`\zeta^S(2)\prod_{p\notin S} V_s(k)`$ by (11). Fixed finite factors extend continuously to $`F=0`$ in this initial range: in the reversed geometric sum the $`r^k`$ term tends to zero. The excluded incidence directions have zero density for each fixed first coordinate, since there are at most two such second directions. The averaging proof of (4), with
```math
1/\zeta^S(b)\sim (b-1)/\prod_{p\in S}(1-p^{-1}),
```
now proves (14).

### Continuation between the two sides at large height exponents

For $`-6<\Re s<8`$ and both $`\Re a,\Re b`$ sufficiently large, all factors at $`k=0`$ are $`1+O(p^{-2})`$ uniformly. Indeed in the limit $`T=U=0`$ and $`h^*=1,\ e=0`$, the numerator of (10) at $`k=0`$ becomes
```math
1-\lambda r-r(1-\lambda/r)=(1+\lambda)(1-r).
```
The errors for $`p^{-7}\le |r|\le p^7`$ before division by $`1-r`$ are $`O(p^{-4})`$ by making the real height exponents large, as in §3. Near $`r=1`$ the error vanishes at one and division preserves a uniform bound by Cauchy's estimate on a fixed circle. Here one can vary $`r`$ holding $`u`$ and $`T`$ fixed and $`U=Q/(rT)`$. For $`k>0`$, the same estimates with the finite geometric sums give $`O(p^{c(k+1)})`$ for an absolute $`c`$, including the removable value. For example a disk $`|r-1|\le1/4`$ is covered by Cauchy's estimate on radius $`1/2`$, at a cost at most exponential in $`k`$. This bounds the product of the positive-valuation factors by a fixed power of $`|F(v,w)|`$. The argument of §3 proves normal convergence of (12) and (13) across that strip for large height exponents. An identity of separate sums on disconnected domains is therefore unnecessary.

## 6. Scope of the extra symmetry

The two coordinate limits in (14) give back the globally reflected pencils. The map $`\iota`$ sends the second coordinate face $`b=1`$ to $`b'+s'=2`$, with $`s'=2-s`$ here. It does not exchange that face with $`a=1`$. In fact every map used above preserves $`u`$ when restricted to its stated variables, including the two pencil reflections on a face. Formula (13) does not yet compare the rational point coefficient at $`s=1`$ of the individual pencil to its height residue at small $`u`$. The incidence-only value (6) uses the earlier factors (1), (5). It has not been proved for (12), which omits the incidence points.
