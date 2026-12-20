# A compact operator for the local incidence equations

Let $`F`$ have smooth reduction and finite projections at a good odd prime $`p`$. Rational branch points in either projection are allowed. We use the solution of [`incidence-recursion.md`](incidence-recursion.md) in the normalization of zero angular mean at the positive diagonal ties, with $`H_{000}=1`$.

**Result.** Put $`A=z^2,\ B=w^2,\ C=t/(zw)`$, so the invariant is $`q=t^2`$. On the torus $`|z|=|w|=1`$ the local series has a meromorphic continuation in $`|t|<1`$ with values in angular and torus $`L^2`$. On every closed subdisk, after removing finitely many possible scalar poles, the series also continues to an open annulus in each of $`z,w`$ about that torus. The poles in $`t`$ in this assertion concern the chosen mean normalization. Below, $`v_1,v_2`$ are the projective directions, and $`w`$ is a complex parameter.

## 1. Compressing the two Fourier equations

Use the Hilbert space $`\mathcal L=L^2(\mathbb P^1(\mathbb Q_p)^2)`$ for the two angular probability measures. Set $`d=v_p(F(v_1,v_2))`$, ignoring the measure-zero curve itself. The sequence space $`\mathscr H`$ is the square sum of copies of $`\mathcal L`$ indexed by integers $`l,m`$ of equal parity. In the initial range write
```math
H(z^2,w^2,t/(zw))=\sum_{l,m}h_{lm}(t)z^{-l}w^{-m},\qquad
 h_{lm}(t)=\sum_{k\ge0}t^k H_{(k-l)/2,(k-m)/2,k}.                 \tag{1}
```
Use zero for invalid subscripts. At fixed $`k`$ in (1), the indices $`i,j`$ up through $`k`$ cost at most $`32^{3k}`$ per term in supremum norm by (10) of [`incidence-symmetrizer.md`](incidence-symmetrizer.md). The indices beyond $`k`$ are geometric tails with ratio $`\lambda=1/p`$. Thus this formula gives an analytic $`\mathscr H`$-valued germ at zero with absolute convergence even in the sum of the angular norms.

Let $`E_r^i,\Delta_r^i`$ be the angular averages and differences of the recurrence note in coordinate $`i`$, with $`E_r^i=0`$ for $`r<0`$. The closed subspace $`\mathscr W\subset\mathscr H`$ is defined by the two Fourier equations. In the first coordinate these read, for every $`l,m`$,
```math
\begin{aligned}
  \Delta_r^1 h_{lm}&=\Delta_r^1 h_{2r-l,m}\quad(r\ge1),\\
 E_0^1(h_{lm}-\lambda h_{l+2,m})
              &=E_0^1(h_{-l,m}-\lambda h_{2-l,m}).
 \end{aligned}                                                     \tag{2}
```
Use the transposed equations in the second. These are exactly the coefficient comparisons in (2) of the recurrence note at fixed $`k`$, followed by summation in $`k`$. Define
```math
(\Pi h)_{lm}=E_l^1 E_m^2 h_{lm}\qquad(l,m\ge0).
```
Let $`\mathscr C`$ be the square sum over these nonnegative indices of equal parity, with each component restricted to the range of its displayed projection.

**Lemma.** The map $`\Pi:\mathscr W\to\mathscr C`$ is a bounded isomorphism. Its inverse $`J`$ uses for output $`l,m`$ only inputs with indices $`L\ge\max(0,l),\ M\ge\max(0,m)`$. When $`l,m\ge0`$ the contribution of the identical input index to $`Jc`$ is exactly $`c_{lm}`$.

In one coordinate, at positive depth $`r`$, extend the given values at $`l\ge r`$ by reflection about $`r`$. By orthogonality of depths this has norm at most $`\sqrt2`$. At depth zero form $`g_l=h_l-\lambda h_{l+2}`$ from the prescribed half $`l\ge0`$, extend $`g`$ evenly, and recover
```math
h_l=\sum_{a\ge0}\lambda^a g_{l+2a}.
```
This is bounded with norm at most $`\sqrt2(1+\lambda)/(1-\lambda)`$ and recovers the prescribed half by telescoping. Uniqueness follows from invertibility of the geometric shift on square-summable sequences. Both constructions preserve parity. The two extensions commute in different coordinates, yielding the asserted inverse. For nonnegative indices the only contributions outside the given component involve at least one positive-depth reflection from a strictly larger index. This proves the lemma.

## 2. The divisor constraint is compact after compression

Set $`g=l+m-d`$ and define
```math
(\mathcal D h)_{lm}=h_{d-m,d-l}.
```
Here and below a varying subscript is evaluated pointwise at the same pair of directions. This operation preserves parity and is an isometric involution of $`\mathscr H`$. For $`g>0`$, divisor reversal at fixed $`i,j`$ sends $`k`$ to $`k-g`$. Hence in (1) it becomes exactly
```math
{\bf1}_{g>0}h={\bf1}_{g>0}t^g\mathcal D h .        \tag{3}
```
The other half follows by the involution off $`t=0`$. Define the operator on $`\mathscr C`$
```math
K(t)c=\Pi\big({\bf1}_{g\le0}Jc+
                            {\bf1}_{g>0}t^g\mathcal D Jc\big).    \tag{4}
```
Equation (3) implies $`c=K(t)c`$ for $`c=\Pi h`$. We need only this implication. Recovery of all the original identities later will use analytic continuation.

For $`L=l+m`$, $`l,m\ge0`$, fix a product cell of depths $`l,m`$. The conditional probability on this cell satisfies
```math
\Pr(d\ge n)\ \le\
 \min\big(1,\ 2p^{\max(l,m)-n},\
                          4p^{\min(l,m)-\lceil n/2\rceil}\big).     \tag{5}
```
For the middle bound, refine both coordinates to the larger depth and use simple lifting on the smooth curve. For larger depth zero use the fact that at most two directions of each fiber are roots modulo $`p`$. For the last bound hold fixed the direction belonging to the deeper cell. The other variable gives a primitive quadratic since the projection is finite modulo $`p`$. Over a splitting field this is a product of two primitive linear forms times a unit, by the Gauss norm. At valuation at least $`n`$ one factor has valuation at least $`n/2`$. Any two rational directions satisfying this for the same primitive linear form have bracket divisible by $`p^{\lceil n/2\rceil}`$, by eliminating with a unit coefficient. Each factor thus gives at most one ball of that depth. Comparison with the conditioning cell proves (5), including a possible depth zero.

For $`g\le L/8`$ take $`n=\lceil7L/8\rceil`$. If $`\min(l,m)\le L/3`$ the last bound in (5) is at most $`4p^{-5L/48}`$. Otherwise the middle bound is even stronger. By conditional Cauchy–Schwarz,
```math
\left\|E_l^1 E_m^2\,{\bf1}_{g\le L/8}\right\|_{\mathcal L\to\mathcal L}
                       \le 2p^{-5L/96}.                           \tag{6}
```
On $`g>L/8`$ the other term in (4) has the factor bounded by $`|t|^{L/8}`$. Consequently truncating (4) at output $`L\le N`$ incurs operator norm at most
```math
\|J\|(4p^{-5N/96}+|t|^{N/8}) .
```
Each truncated range is finite dimensional. The truncations are polynomial in $`t`$, since $`0<g\le L`$ in the second term, proving compactness and operator-norm holomorphy throughout $`|t|<1`$.

## 3. Inversion at zero and continuation

The index $`(0,0)`$ is a scalar component. The equation there in (4) is the identity, since $`g=-d\le0`$. Replace that row of $`K`$ by zero to obtain $`K_*(t)`$, and let $`e_{00}`$ be the unit vector in this component. The normalization at the ties in (1) gives the equation
```math
(1-K_*(t))c=e_{00}.                             \tag{7}
```
At zero, the inverse exists. To prove it first suppose $`c=K_*(0)c`$. For any large $`N`$ the outputs with $`L>N`$ use only inputs of total index greater than $`N`$ by the support assertion of §1. The estimate of §2 makes this tail a strict contraction, so this part of $`c`$ vanishes. Now descend in $`L`$. At the current index the higher terms in $`J`$ are zero. On each cell the equation for $`L>0`$ is therefore just
```math
c_{lm}=\Pr(d\ge L\mid\text{cell})\,c_{lm}.
```
The probability is strictly smaller than one. For positive depths a unit partial derivative allows valuation less than $`L`$ in the cell, by changing the corresponding argument at its prescribed depth if necessary. At a zero depth one may avoid the at most two roots in that direction modulo $`p`$. The remaining scalar row was set to zero. Thus the kernel is zero, proving invertibility by the Fredholm alternative.

By the analytic Fredholm theorem (7) has a meromorphic solution on the disk. Alternatively, on each closed subdisk take $`N`$ so that the tail block is a strict contraction throughout. Invert that block by a geometric series. The remaining Schur complement is a finite analytic matrix invertible at zero. Its determinant gives isolated possible poles, and the formulas agree as the subdisk grows. Near zero this solution coincides with the convergent series (1), whose projected component at $`(0,0)`$ is one. Consequently
```math
h(t)=J(1-K_*(t))^{-1}e_{00}                        \tag{8}
```
satisfies (3) as an identity of meromorphic $`\mathscr H`$-valued functions by uniqueness of continuation. This avoids inferring the unaveraged equation from a projected equation for an arbitrary vector.

## 4. Weights and ordinary variables

For each coordinate $`l`$ put
```math
W_{\eta,\delta}(l)=\exp\big(\eta\max(l,0)+\delta\max(-l,0)\big),
                 \qquad 0\le\delta\le\eta,\quad
                            \lambda e^{2\delta}<1 .
```
Use parameters $`\theta,\epsilon`$ in the second variable with the same restrictions. Weight a sequence before taking the square sum by the product of the two weights. On $`\mathscr C`$ this is just $`e^{\eta l+\theta m}`$. The inverse $`J`$ remains bounded. At positive depth the reflected index $`2r-l`$ for $`l<r`$ is at least $`|l|`$. At depth zero the even extension is bounded because $`\delta\le\eta`$, and each shift $`g_{l+2}`$ costs at most $`e^{2\delta}`$. The geometric inversion still converges.

In the second term of (4) the input index is $`(l-g,m-g)`$. The ratio of output weight to input weight is at most $`e^{(\eta+\theta)g}`$ when $`g>0`$. Thus the compactness estimate holds with $`|t|`$ replaced by $`|t|e^{\eta+\theta}`$, and (7)–(8) continue in the weighted spaces throughout
```math
|t| e^{\eta+\theta}<1.                 \tag{9}
```
The germ belongs to these spaces sufficiently near zero by its geometric tails. Solutions in the different spaces agree by the continuous inclusions into the unweighted space and uniqueness of meromorphic continuation. Any Laurent principal part that vanishes there vanishes in the weighted space as well.

By Cauchy–Schwarz, (1) now sums normally with values in $`\mathcal L`$ on
```math
e^{-\eta}<|z|<e^\delta,\qquad
    e^{-\theta}<|w|<e^\epsilon,\qquad |t|e^{\eta+\theta}<1 ,
```
after clearing the possible poles on compact subsets. In particular this covers the entire open unit polydisk in $`A,B,C`$ away from the coordinate axes, as well as a neighborhood of $`|z|=|w|=1`$ at every $`|t|<1`$. For $`|z|,|w|\le1`$ and $`|C|<1`$, take $`\eta,\theta`$ strictly larger than $`-\log|z|,-\log|w|`$ with sum less than $`-\log|t|`$ when $`t\ne0`$. The choices of square roots give the same series by (1) near zero and then by continuation. The divisor equation in the reflected variables is an $`L^2`$ identity where both series converge and its multiplier is bounded, or on tests supported off the curve wherever the two sides are defined by these expansions. The coefficient version (3) requires no pointwise restriction of an $`L^2`$ class to the curve.

## 5. Crossing the interior of the divisor wall

The restriction (9) can be relaxed strictly for any $`\eta,\theta>0`$. This gives angular $`L^2`$ continuation through $`|zw|=|t|`$ when $`|z|,|w|<1`$. The multiplier $`C^d`$ is unbounded on one side of that wall, so a direct substitution in an unweighted identity would be insufficient.

Use the norms of §4, put $`\mu=\min(\eta,\theta)>0`$, and group the second term of (4) by its positive integer $`g`$. After removing the factor $`t^g`$ the output of that group at $`l,m\ge0`$ is
```math
E_l^1 E_m^2\big({\bf1}_{d=l+m-g}(Jc)_{l-g,m-g}\big).      \tag{10}
```
This group is compact for fixed $`g`$, by (6) for $`L\ge8g`$ and the weight ratio bound. Its weighted norm is at most
```math
K_{\eta,\theta,\delta,\epsilon}
              \exp\big((\eta+\theta)g\big)
                     \big(e^{-\mu g/8}+p^{-g/8}\big).             \tag{11}
```
Here $`0<\delta<\eta,\ 0<\epsilon<\theta`$ with the shift restrictions of §4.

If $`\min(l,m)\le 3g/4`$, the weight ratio gains $`e^{-\mu g/4}`$ over $`e^{(\eta+\theta)g}`$, since at least one index is shifted well past zero. Otherwise let $`l'=l-g,\ m'=m-g`$. Split the input at depths
```math
r_0=\max(l',0)+\lfloor g/8\rfloor,\qquad
             s_0=\max(m',0)+\lfloor g/8\rfloor .
```
The complementary part has $`r>r_0`$ or $`s>s_0`$. In the first case it comes from the positive-depth reflection of index $`2r-l'`$. If $`l'\ge0`$, the loss relative to this input in the weighted $`J`$ estimate is at most $`e^{-2\eta(r-l')}`$. If $`l'<0`$ it is at most $`e^{-2\eta r-(\eta-\delta)|l'|}`$. Each is bounded by $`e^{-\mu g/4}`$. Orthogonality of depths and injectivity of the reflection at fixed depth give the same gain in the full norm, with the bounded second-coordinate extension. The case $`s>s_0`$ uses the transposed estimate.

For the remaining part the input is constant on cells of depths $`r_0,s_0`$. On these cells
```math
l+m-g-\max(r_0,s_0)\ge 3g/8.
```
If both original indices are at most $`g`$, use $`l+m-g\ge g/2`$. Otherwise subtract the larger index minus $`g`$ and use the lower bound on the smaller. By (5), restricting this function to $`d=l+m-g`$ costs a norm factor at most $`\sqrt 2\,p^{-3g/16}`$. Summing squares over the indices is valid because the shift by $`g`$ is injective. This proves (11).

Consequently (7) is a compact analytic problem in the weighted spaces for
```math
|t|e^{\eta+\theta}<\exp(\min(\mu,\log p)/8),
                   \qquad |t|<1.
```
The same finite matrix argument and inclusion of spaces apply. For any $`|z|,|w|<1`$ with $`|zw|=|t|>0`$, choose $`\eta,\theta`$ slightly larger than the two positive numbers $`-\log|z|,-\log|w|`$. This proves continuation through that point. On either side one may project to any fixed finite $`d`$ and use (3) to obtain the divisor identity. Equality on every such shell identifies the angular functions almost everywhere. In particular if both sides without the multiplier are in $`L^2`$, the equality proves that the multiplied function is in $`L^2`$ too.

## 6. Angular projections farther from the torus

For the component of depths $`r,s\ge0`$ and indices $`l,m`$, use the square-sum weight
```math
\exp\{\alpha(|l-r|+|m-s|)+\beta(l_++m_+)\},\qquad
                    l_+=\max(l,0).
                                                                    \tag{12}
```
Take $`0<\alpha<\tfrac12\log p,\ \beta>0`$. We claim that (8) gives a meromorphic vector in this space for
```math
|t|e^{2\beta}<1.                     \tag{13}
```
On $`\mathscr C`$ we use the restricted weights, so $`0\le r\le l,\ 0\le s\le m`$. The extension $`J`$ is bounded. Indeed the reflection at a positive depth preserves distance to that depth and goes from a larger to a smaller index. At depth zero the shift in §1 costs at most $`e^{2\alpha}`$ and the even extension costs at most $`\sqrt2`$. The projection $`\Pi`$ simply selects components.

A useful block estimate is the following. For a pair of depth indices $`r,s`$ and a shell of valuation $`d_0`$, let $`P_{rs}=\Delta_r^1\Delta_s^2`$, including the two depth-zero projections. Then
```math
\begin{split}
 \|P_{rs}{\bf1}_{d=d_0}P_{ij}\|
  &\le 2p^{-\frac12[(d_0-\max(r,s))_+
                                 +(d_0-\max(i,j))_+]},\\
 \|P_{rs}{\bf1}_{d=d_0}P_{ij}\|
  &\le 4p^{-\frac12[b(d_0,r+s)+b(d_0,i+j)]},\qquad
     b(d_0,R)=\max(0,d_0-R,3d_0/4-R/2).
 \end{split}
```
Both inequalities follow by factoring the indicator as its own square and taking the square roots of the conditional probability bounds (5) on the two sides. For the second use
```math
\max(d_0-\max(r,s),d_0/2-\min(r,s))
                             \ \ge\ 3d_0/4-(r+s)/2 .
```

At output $`l,m\ge0`$ of total $`L`$, put $`R=r+s,\ I=i+j`$, with $`i,j`$ the input depths. For (10), $`d_0=L-g`$. The exponent multiplying $`\alpha`$ in the weight ratio is
```math
D=L-R-|d_0-m-i|-|d_0-l-j|
                      \le 2d_0-R-I.                              \tag{14}
```
The block estimate therefore absorbs the entire factor $`e^{\alpha D}`$ when $`D\ge0`$. More precisely if
```math
M_0=\max((d_0-\max(r,s))_+,b(d_0,R))
        +\max((d_0-\max(i,j))_+,b(d_0,I)),
```
the block estimate holds with $`4p^{-M_0/2}`$, since the best conditional estimate may be taken on each side independently. We have $`M_0\ge D`$. After including $`t^g`$ and the remaining weights the block is bounded by
```math
4(|t|e^{2\beta})^g e^{-(\frac12\log p-\alpha)M_0}.
                                                                    \tag{15}
```
For $`0<g\le L/8`$ one has $`b(d_0,R)\ge 5L/32`$ since $`R\le L`$. For $`g>L/8`$ use (13). In either case there is exponential decay in $`L`$, uniform on compact subdisks. For $`I>4L`$ one may retain an additional factor $`e^{-\alpha(I-2L)}`$ since $`D\le2L-I`$.

For the first term of (4) use the event $`d\ge L`$ in place of a single shell. The block estimates are unchanged with $`d_0=L`$ by (5). Equation (14) now uses the unshifted input indices $`l,m`$, and (15) applies with $`g=0`$. Hence the same exponential bound holds. The number of index, shift and depth tuples with $`I\le4L`$ grows polynomially in $`1+L`$. The remaining tail is exponentially summable also in $`I`$. Each block is finite rank. This proves norm convergence of the block sum, compactness, and holomorphy on (13). The argument at zero and analytic inversion of §3 now give the claim. The formal solution belongs to this weighted space near zero, since its depths are at most $`k`$, and $`\lambda e^{2\alpha}<1`$ controls the two geometric tails.

In particular every fixed-depth projection of $`H`$ is meromorphic on
```math
0<|t|<1,\qquad
       \sqrt{|t|/p}<|z|,|w|<\sqrt p .                            \tag{16}
```
Indeed at fixed $`r,s`$ the weight (12) controls the positive indices with exponent $`\alpha+\beta`$ and the negative ones with exponent $`\alpha`$. We may take $`\alpha`$ arbitrarily close to $`\tfrac12\log p`$ and $`\beta`$ arbitrarily close to $`-\tfrac12\log|t|`$. All the series on smaller annuli converge normally after clearing the same scalar poles. This is a statement on tests of finite angular depth. The pointwise evaluations at branch points do not follow from (16).
