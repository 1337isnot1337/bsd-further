# Eliminating spectral insertions in a fixed arithmetic background

> [Review of the modes](modes-audit.md). The derivation of (1) in the modes note depends on (4). The system construction in (4)–(5) still needs verification.

Research note. I assume the centered volume and energy arguments of [`modes.md`](modes.md), §§1–4 and 8, and the arithmetic category and projection statements in the following source, denoted by III.

- [bsd-rank / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex), Chapter 8, especially lines 46775–48185, commit da599f2cecbc41da346df8a6f7af76ef37f27771.

There are two formulas. With a specific finite repetition count one obtains an exact equality of centered volumes. With many small copies one obtains a limit. Both permit central couplings to an arbitrary fixed background. The arithmetic normalization required for strong BSD remains open.

## 1. Data and hypotheses

Take a nonempty finite set $`S`$ of modes of positive weight. Omit the zero frequency if it has weight zero. Use either of the following choices.

* In the quaternionic case take Hermitian matrices over $`\mathbb H`$, weights $`w_\nu=r_\nu`$ as in §4 of the modes note, and its determinant convention.
* In the projected case use real symmetric matrices, with every edge entry multiplied by $`e_\nu`$ as in §8 there. Thus $`e_0=1`$, $`e_\nu=(1+iI)/2`$ at positive frequencies, $`I`$ is a unit imaginary quaternion and $`i`$ is the commuting complex scalar. The weights are $`w_\nu=r_\nu|e_\nu|^2`$, the multiplicities of the corresponding zeros. Use the ordinary real determinant.

Put $`R=\sum_{\nu\in S}w_\nu`$. Let $`\mathcal B`$ be a background permitted in III, §8.1, on the original vertices. It may include ordinary profiles, additional conditions and spectator cuts. All appended vertices are untouched by it. Write $`V_\mathcal B(D)`$ for the centered volume of a tuple $`D=(D_\nu)`$. Only the weighted diagonal
```math
k_i=\sum_\nu w_\nu (D_\nu)_{ii}
```
and the off-diagonal entries prescribe the additions and effective widths. The original matrices may be indefinite. All statements about exact volumes refer to the centered limit of §3 of the modes note, even for a finite number of vertices.

As in the modes note, the target on the edge from $`i`$ to $`j`$ belongs to entry $`(j,i)`$. For columns $`x=(x_\nu)`$ put $`[x]_\nu=x_\nu x_\nu^*`$ and adjoin a probe with column $`x_\nu`$ in mode $`\nu`$ and diagonal $`t/R`$ in every component. Denote the tuple by $`D[x,t]`$, and use
```math
R_t(D,x)=tV_\mathcal B(D)-V_\mathcal B(D[x,t]),\qquad
 R_\infty(D,x)=\lim_{t\to\infty}R_t(D,x).
```
Here $`R_\infty`$ is the left derivative in direction $`[x]`$. We use also the two-probe monotonicity and linearity of the left derivative on sums of positive directions from III, §8.12. The projection inequalities, monotonicity in widths and derivative arguments hold with the original background because they operate on the new profiles while retaining the old cuts. The explicit coefficient determinant for positive semidefinite tuples will be used **only with empty background**.

### Phases on individual vertices

We need a version in which each vertex has fixed unit complex phases $`\omega_{\nu i}`$, with $`\omega_{0i}=1`$. Multiply each target entry in row $`i`$, column $`j`$ by $`\omega_{\nu i}\overline{\omega_{\nu j}}`$, leaving the effective widths unchanged. Regard the volume as a function of the original real or quaternionic coordinates on this copy of the parameter space. There is no assumption that changing the phases leaves an arbitrary background volume invariant.

The same statements of §§3–4 of the modes note hold on each such copy. To see this, use probe entries $`\omega_{\nu i}x_{\nu i}`$ for a probe with unit phase. In the mean off-diagonal increment the phases at the common index cancel, leaving exactly $`\omega_{\nu i}\overline{\omega_{\nu j}}`$ in entry $`ij`$. The diagonal increments are unchanged since the norm is unchanged. In the projected case this uses $`e_\nu^\dagger=e_\nu^2=e_\nu`$. Intermediate random increments are controlled in the whole complexified space, as in that note. The simultaneous recurrence used in its proof of (5) still applies. All amplitude and error bounds are uniform in these phases. To prescribe a different phase at the probe, divide all the old vertex phases in that mode by the proposed probe phase. This leaves every old entry unchanged. The same calculation applies to two probes, extending the old phases consistently. The derivative, positive order and propagation arguments now take place on the original matrices before multiplication by phases. With empty background on the positive cone the resulting polynomial is the same in these coordinates.

At an untouched vertex, scaling its effective width by $`a>0`$ multiplies the volume by $`a`$. The outgoing target acquires $`\sqrt a\,e^{i\nu\log a}`$ and the incoming target its conjugate, by III, lines 47095–47111 and the definition of the mode. This is a move between the phased copies above. We will need it for arbitrarily small $`a`$.

## 2. Exact repetition of a pivot

Let $`d\ge1`$ and let $`U`$ have $`d`$ disjoint columns, each the indicator of a block of $`R`$ new vertices. These columns are **unnormalized**. For Hermitian tuples $`D_\nu`$ on the original vertices, coupling matrices $`B_\nu`$ with $`d`$ columns and positive definite matrices $`C_\nu`$ of size $`d`$, one has
```math
\boxed{\displaystyle
 V_\mathcal B\left(\left(
 \begin{matrix}D_\nu&B_\nu U^*\\ UB_\nu^*&U C_\nu U^*\end{matrix}
 \right)_{\nu\in S}\right)
 =(R!)^d\prod_{\nu\in S}\det(C_\nu)^{w_\nu}
     V_\mathcal B\left((D_\nu-B_\nu C_\nu^{-1}B_\nu^*)_{\nu\in S}\right).
} \tag{1}
```
On a phased copy use the same phases on the surviving original vertices. We only need the case where the $`R`$ repetitions of any one index have the same phase.

**Polynomial calculation.** For one block let the common pivot be $`u_\nu>0`$ and each coupling column be $`b_\nu`$. With $`T`$ diagonal in the old variables and $`Y`$ the sum of the $`R`$ new variables, the germ in the coefficient determinant for mode $`\nu`$ is
```math
\det(I+TD_\nu)
 \big(1+(u_\nu-b_\nu^*(I+TD_\nu)^{-1}T b_\nu)Y\big)
```
before raising to $`w_\nu`$. This follows by Schur elimination as in III, (8.48). The scalar in parentheses multiplying $`Y`$ is real since $`(I+TD_\nu)^{-1}T`$ is Hermitian for small real variables. The coefficient using all new variables requires degree $`R`$ in $`Y`$. Thus every mode supplies its top degree $`w_\nu`$, giving $`R!\prod_\nu u_\nu^{w_\nu}`$ times the old germ with $`D_\nu`$ replaced by $`D_\nu-[b_\nu]/u_\nu`$. This proves the one-pivot formula with empty background whenever the Schur complements are positive semidefinite.

**Projection for arbitrary background.** Write $`X_\nu(\lambda)=\operatorname{diag}(D_\nu,0_R)+\lambda[q_\nu]`$, $`\lambda>0`$, where $`q_\nu=(p_\nu,\sqrt{c_\nu}\mathbf1_R)^t`$ denotes a stacked column, $`c_\nu>0`$, and $`p_\nu`$ is a column on the old vertices. We claim
```math
V_\mathcal B(X(\lambda)[q,t])
       =(t-R/\lambda)V_\mathcal B(X(\lambda))
                   \qquad(t>R/\lambda). \tag{2}
```
For the polynomial calculation the repeated pivot in mode $`\nu`$ is $`\lambda c_\nu`$. Eliminating it leaves the original $`D_\nu`$, zero coupling to the probe, and probe diagonal $`t/R-1/\lambda`$, the same for every mode. This gives (2) with empty background and positive semidefinite $`D`$, including equality at $`t=R/\lambda`$. In particular it gives zero volume at the threshold for the **internal** system of repetitions and probe alone.

Here are the details needed to transfer the projection proof of III, lines 47884–47977. If an effective width is nonpositive, (2) follows by vanishing. Otherwise center with the internal vertices first. Keep their effective widths in the internal problem equal to $`\lambda\sum_\nu w_\nu c_\nu`$ at each repetition and $`t`$ at the probe. Couplings to the old vertices have vanishing cost at the internal ends because the forward comasses tend to zero.

Remove all old background conditions and enlarge the old diagonals until every $`D_\nu^+`$ is positive definite. Take the effective width increases larger than the costs of the old common profiles. In the resulting empty-background section $`E`$, keeping the full spectator product $`S_0`$ as a free factor, recover the old conditions by a cut $`H`$ on the original factors and spectators only. Restore the common profiles along with all additions between old vertices, the additional conditions and the spectator cut. Use fixed evaluation kernels to subtract the remaining excess widths, as in III, Proposition on deletion in §8. The new condition implies the old one on each restored edge. Thus $`|E\cap H|`$ tends to the left side of (2).

Project at the probe onto disjoint small cell quotients of total mass $`t-R/\lambda`$. On the internal problem the kernel has rank tending to zero by deletion and the threshold calculation. At each stage first choose the waves incident to original vertices, fixing their actual widths $`a_i`$. Then choose the internal waves so that the internal projection kernel $`K`$ has rank less than
```math
\big(N(1+|S_0|)\prod_{\rm old}(1+a_i)\big)^{-1}
```
at stage $`N`$. This order is essential because actual widths can diverge. The rank constraint is possible by deletion since the kernel depends on the cells only through their total mass. It gives a negligible kernel even after tensoring with all original factors and spectators.

Use in each component the target from the projection of III, §8.9, imposing at the remaining vertices the kernels of translated smaller incident profiles. Choose the cell centers so that at the old vertices these are disjoint from the fixed kernels subtracting the excess widths. Their masses add. Exhausting the incident profiles at each fixed stage restores the deleted costs. By continuity and deletion the sum $`Y`$ of the target spaces and its cut $`Y_H`$ satisfy
```math
|Y|\longrightarrow(t-R/\lambda)|S_0|V_\emptyset(X^+),\qquad
 |Y_H|\longrightarrow(t-R/\lambda)V_\mathcal B(X).
```
The empty-background calculation on $`D^+`$ gives the same limiting rank for $`E`$ as for $`Y`$. Thus the projection has negligible image colength as well. For the inverse image $`P`$ of $`Y_H`$ in $`E`$, reduction modulo $`H`$ embeds $`P/(E\cap H)`$ into $`K\otimes(A/H)`$, where $`A`$ is the product of original factors and spectators. This follows by tensor exactness because all projected coordinates are zero modulo $`H`$. The target has vanishing limiting rank by the choice of $`K`$. This proves (2).

By the left derivative identity, (2) gives
```math
\frac{d^-}{d\lambda}V_\mathcal B(X(\lambda))
          =\frac R\lambda V_\mathcal B(X(\lambda)).
```
Local Lipschitz continuity gives constancy of $`\lambda^{-R}V_\mathcal B(X(\lambda))`$ on the positive axis. Scale every repeated vertex by $`1/\lambda`$. The phases on the mutual edges cancel, the repeated block becomes $`c_\nu\mathbf1\mathbf1^t`$, and the old couplings have size $`O(\sqrt\lambda)`$ regardless of phase. As $`\lambda\downarrow0`$, continuity and splitting give the constant $`R!\prod_\nu c_\nu^{w_\nu}V_\mathcal B(D)`$. Taking $`\lambda=1,\ c_\nu=u_\nu,\ p_\nu=b_\nu/\sqrt{u_\nu}`$, and replacing the initial $`D_\nu`$ by the Schur complement proves (1) for one block.

Eliminating one block leaves the same repeated shape with the remaining $`C_\nu`$ replaced by their Schur complements. Their successive pivots multiply to $`\det C_\nu`$. This proves (1).

## 3. A uniform estimate at a new vertex

The next formula permits many copies with small coefficients, including exactly the weights $`1/\sqrt n`$ used in the modes note. We need the approximation to a derivative to be uniform as the number of old vertices increases. Keep $`S`$ fixed throughout this section and the next. Define
```math
M(D)=|B_0|\exp\Big(\sum_i(k_i-1)\Big),\qquad
 \|p\|_w^2=\sum_\nu w_\nu\|p_\nu\|^2 ,
```
where $`B_0`$ is the prescribed spectator cut. We have $`0\le V_\mathcal B(D)\le M(D)`$. Convexity and monotonicity in the direction $`[p]`$ give uniform bounds on the secants on bounded intervals if $`M(D),\|p\|_w`$ are bounded. Indeed $`M(D+v[p])=M(D)e^{v\|p\|_w^2}`$ bounds the volume a unit beyond the interval.

With these bounds and $`h=t^{-1/8}`$, one has
```math
R_t(D,p)\ge
   \frac{V_\mathcal B(D)-V_\mathcal B(D-h[p])}{h}-o(1)
                    \quad(t\to\infty). \tag{3}
```
The error is uniform in the dimension, background and vertex phases. The upper bound is the left derivative in the same direction.

First recall which constants enter the small-support estimate from III, (8.38). For a probe supported on a fixed number of bounded-width indices, the total loss is bounded by a constant times the volume with these indices deleted, by (8.37) and the secant bound on each of these indices. In the replacement and averaging proof only these widths vary. The mixed-mode bounds of §4 of the modes note give a summable error $`O((\log t)^{-1/6})`$ at the scales $`t\mapsto t^{1.3}`$, times the same deletion volume. The constants depend on the fixed mode set, the number of supported indices and bounds for their widths and entries. The unit phases have norm one throughout. Hence $`R_t`$ is bounded below by $`R_\infty`$ at the base with the supported effective widths decreased by $`t^{-1/4}`$, up to this error. This is the version of III, (8.4), needed here.

To reduce to this case, append $`R`$ repeated vertices to $`D+[p]`$ with column $`p_\nu`$ at each and common mutual entries $`u>0`$ in every mode. Call this tuple $`X_u`$. Formula (1) gives
```math
V_\mathcal B(X_u)=R!\,u^R V_\mathcal B(D+(1-1/u)[p]).
```
Attach to $`X_1`$ a probe of width $`t+R`$ coupled by $`-1`$ to each repeated vertex in every component and zero elsewhere. Write $`b`$ for this column. The Schur complement after elimination of the repetitions is precisely $`D[p,t]`$. It follows that
```math
R_{t+R}(X_1,b)=R!\left(R V_\mathcal B(D)+R_t(D,p)\right).
```
Here and below the displayed entries are in phased coordinates, so the actual profiles include their prescribed phase factors. The supported widths equal $`R`$ and deleting these vertices leaves $`D+[p]`$ with bounded volume. Apply the small-support estimate. Convexity bounds the derivative from below by the backward secant of length $`h`$. Restoring the decreased widths costs $`O(t^{-1/4}/h)`$ in the secant by the deletion bounds, since there are exactly $`R`$ such widths.

Now $`X_1-h[b]=X_{1-h}`$. The restored secant is
```math
R!\frac{V_\mathcal B(D)-(1-h)^R
                     V_\mathcal B(D-h[p]/(1-h))}{h}.
```
The uniform secant bounds permit replacement of $`h/(1-h)`$ by $`h`$ at cost $`O(h)`$ in the quotient. Expanding the prefactor cancels $`R V_\mathcal B(D)`$, giving (3).

## 4. Small coefficients on many copies

Let $`U`$ now have pairwise disjointly supported **unit** real columns, with maximum absolute entry tending to zero. The number $`d`$ of columns is fixed. Define
```math
Z_\nu(U)=
 \begin{pmatrix}
 D_\nu&B_\nu U^*\\
 UB_\nu^*& I/R+U(C_\nu-I_d)U^*
 \end{pmatrix}.
```
Then
```math
\boxed{\displaystyle
 V_\mathcal B((Z_\nu(U))_\nu)
 =\prod_\nu\det(C_\nu)^{w_\nu}
    V_\mathcal B\big((D_\nu-B_\nu C_\nu^{-1}B_\nu^*)_\nu\big)+o(1).
 } \tag{4}
```
Convergence is uniform for bounded $`M(D)`$, bounded weighted Frobenius norms of the couplings and $`C_\nu`$ in fixed compact positive definite sets. One may distribute the baseline diagonal $`I/R`$ differently among modes so long as its weighted sum is $`I`$.

### One column

Write $`C_\nu=1+\kappa_\nu`$ and let $`y`$ consist of the first $`j`$ entries of the column. Put
```math
g_\nu(s)=1+\kappa_\nu s,\quad z_\nu(s)=s/g_\nu(s),\quad
 G(s)=\prod_\nu g_\nu(s)^{w_\nu},\quad
 a_{j,\nu}=\binom{B_\nu}{\kappa_\nu y}.
```
Let $`D_j(s)_\nu`$ be $`Z_\nu(y)-z_\nu(s)[a_{j,\nu}]`$, where $`Z_\nu(y)`$ uses the truncated column, and put $`F_j(s)=G(s)V_\mathcal B(D_j(s))`$. All $`g_\nu`$ stay positive and bounded away from zero on a common fixed neighborhood of $`[0,1]`$. The added baseline diagonals cancel the $`-1`$'s in $`M`$, and the extra total diagonal is bounded there. The matrices vary in bounded positive directions with a minus sign. Thus $`F_j`$ are uniformly bounded and Lipschitz by the preceding secant bounds.

Suppose the next entry is $`\sigma\sqrt m`$, $`\sigma=\pm1`$, $`m>0`$. A zero entry gives a disjoint vertex of width one. The next column of $`D_{j+1}(s)`$, above its diagonal, is $`\sqrt m\,p_\nu`$, where $`p_\nu=\sigma a_{j,\nu}/g_\nu(s)`$. Its effective width is $`mt`$, where
```math
t=m^{-1}+\sum_\nu w_\nu\kappa_\nu/g_\nu(s).
```
Before scaling this last vertex by $`m`$, take the probe column $`\widetilde p_\nu=e^{-i\nu\log m}p_\nu`$ in the actual target coordinates, including $`e_\nu`$ in the projected case. This is a phased copy with the original vertices unchanged. The resulting derivative in base coordinates is still along $`[p]`$. The exact scaling formula gives
```math
V_\mathcal B(D_{j+1}(s))
      = mt\,V_\mathcal B(D_j(s))-mR_t(D_j(s),\widetilde p). \tag{5}
```
This compensates the phase before taking a limit. No quantitative simultaneous recurrence in the number of copies is needed.

The displacement of the base over the interval of length $`m`$ in parameter $`s`$ is
```math
D_j(s)_\nu-D_j(s+m)_\nu
      =\frac{m}{1+\kappa_\nu m/g_\nu(s)}[p_\nu].
```
Thus replacing this difference by $`m[p]`$ costs $`O(m^2)`$ in volume by sandwiching between $`(m\pm C m^2)[p]`$ and using the uniform secant bounds.

We justify uniformly the use of this shorter backward secant in (5). Write $`L_D`$ for the linear left differential and let $`H_\nu`$ denote the tuple supported just in mode $`\nu`$, with entry $`[a_{j,\nu}]`$. Then $`f_\nu(s)=L_{D_j(s)}(H_\nu)`$ is bounded and nonincreasing since $`D_j(s)`$ decreases in the product order. For $`h=t^{-1/8}`$ small,
```math
D_j(s+2h)\preceq D_j(s)-h[p].
```
This follows componentwise from the displacement formula with $`2h`$ in place of $`m`$. Both $`R_t`$ and the backward secant of length $`m<h`$ are between the derivative at $`D_j(s)`$ and the derivative at $`D_j(s+2h)`$ in direction $`[p]`$, allowing the uniform $`o(1)`$ in (3) on the lower side. The difference is bounded by
```math
\sum_\nu g_\nu(s)^{-2}
       \big(f_\nu(s)-f_\nu(s+C m^{1/8})\big)+o(1)
```
on a slightly smaller neighborhood, since $`2h\le C m^{1/8}`$. The integral of each difference is $`O(m^{1/8})`$ by cancellation except on the two end intervals. This treats unequal $`\kappa_\nu`$ without a common affine reparametrization of the matrices.

Finally $`G(s+m)/G(s)=mt+O(m^2)`$. Substitution in (5) yields
```math
F_{j+1}(s)=F_j(s+m)+o(m)\qquad\text{in }L^1(ds)
```
uniformly. Summing backwards with successive shifts by the squared entries, whose sum is one, gives $`F_{\rm full}(s)-F_0(1+s)\to0`$ in $`L^1`$ near zero. The uniform Lipschitz bound yields convergence at zero. This proves (4) for one column.

For fixed modes the preceding estimates give an error bound. If $`\delta`$ is the largest squared entry of the unit column, (3) costs $`O((\log t)^{-1/6}+t^{-1/8})`$. Since $`t=m^{-1}+O(1)`$, the $`L^1`$ error after summation is $`O((\log(1/\delta))^{-1/6}+\delta^{1/8})`$. To evaluate at zero, average on a centered interval of radius equal to the square root of that bound and use uniform Lipschitz continuity. This gives $`O((\log(1/\delta))^{-1/12})`$ as $`\delta\downarrow0`$. The implied constant here may depend on the finite mode list.

### Several columns

During elimination of the last column regard the remaining expanded vertices as original ones. In each mode write $`C_\nu`$ in blocks $`C,c,c^*,d_0`$, with scalar last pivot $`d_0`$, and let $`b`$ be the corresponding last column of $`B_\nu`$. The new coupling into the remaining expanded vertices is $`U_{\rm rem}c`$. The one-column formula gives the three unexpanded blocks
```math
D_\nu-[b]/d_0,\qquad B_{\rm rem}-bc^*/d_0,\qquad
                   C-[c]/d_0.
```
The disjoint supports make this another instance of (4) with one fewer column. The remaining weighted diagonal excess stays bounded, and taking Schur complements only decreases $`M`$. The pivots and new columns stay in bounded sets, with pivots bounded away from zero by compactness. A fixed number of iterations proves (4).

## 5. Only the central frequency couples to the background

Suppose $`0\in S`$, $`B_\nu=0`$ for all $`\nu>0`$, and $`B_{\rm c}`$ denotes the central coupling. Write $`C_{\rm c}`$ for its pivot block. In formulas (1) and (4), the old tuple after elimination becomes
```math
D'_0=D_0-B_{\rm c} C_{\rm c}^{-1}B_{\rm c}^*,
          \qquad D'_\nu=D_\nu\quad(\nu>0).
```
In particular, changes of the noncentral pivot blocks multiply the result by exactly the separate determinant factors, even if the central couplings are large and the old tuple is indefinite. The background itself may contain fixed arithmetic profiles. The condition of zero coupling refers to the new vertices and the specified modes of the additions.

For the projected rule take one real unit column $`y=n^{-1/2}\mathbf1`$, a fixed old background and old additions only at the center. Take $`C_{\rm c}=1`$, $`B_{\rm c}=b`$, and $`C_\nu=1+q_\nu`$ at positive ordinates with $`q_\nu\ge0`$. Put all the common width-one baseline on the central diagonal. Formula (4) gives
```math
\boxed{\displaystyle
 \lim_{n\to\infty} V_\mathcal B((Z_\nu(y))_\nu)
     = V_\mathcal B(D_0-[b])\prod_{\nu>0}(1+q_\nu)^{m_\nu}.
 } \tag{6}
```
Here $`m_\nu`$ is the multiplicity at the positive ordinate. For a zero-rank curve omit the central component and coupling, retain the fixed old effective widths, and allocate the new baseline to any mode of positive weight.

**Infinitely many modes.** Equation (6) holds when $`\sum_{\nu>0}m_\nu q_\nu=K<\infty`$, even if the mode limit is taken first. Indeed extend a truncated tuple by zero components before comparing two finite lists. A tail of weighted trace $`\eta\le1`$ adds a positive direction $`H`$ with component $`q_\nu yy^t`$ at the extra indices in those modes, regardless of the old couplings. By positive-order monotonicity and convexity along $`H`$,
```math
0\le V(D+H)-V(D)
     \le \eta\big(V(D+H/\eta)-V(D)\big)
     \le e\,\eta M(D)
```
for $`\eta>0`$. Here $`D`$ denotes the full truncated tuple. Its $`M(D)`$ is at most the old bound times $`e^K`$, uniformly in $`n`$ and in the mode set. The bound follows from the weighted diagonal alone and is independent of the constants in (3). Thus the tails tend to zero uniformly in $`n`$. At fixed $`n`$ the additions converge also in the spectral norm of the modes note since $`\sum m_\nu q_\nu^2<\infty`$, and the widths converge. This identifies the inner limit with the centered volume there.

In particular, for $`q_\nu=s^2/\nu^2`$ with fixed $`s>0`$, (6) equals the central background term times $`\mathcal W(s)`$ of §8 of that note. If the central term is nonzero, taking the ratio with the limiting volume at $`q_\nu=0`$ cancels it. This ratio is then independent of the old point and torsor data retained by the common background. Keeping the absolute value requires evaluating that central term.

**Finite copies with other weights.** The distinction between (1) and (4) matters. For example, take empty background, one original vertex of width 1, central weight $`r>0`$ and a positive-frequency component of weight $`m`$. In (4) use one new vertex, $`D_0=1/r,\ C_{\rm c}=1,\ B_{\rm c}=b`$ with $`0<|b|<1/r`$. Give both vertices their width-one baseline entirely in the central mode. In the other mode take old diagonal and coupling zero and $`C_\nu=1+q`$ with $`q>0`$. The two expanded component matrices are positive semidefinite. The exact two-vertex coefficient is $`1+mq-r|b|^2`$. The limiting rule would give $`(1+q)^m(1-r|b|^2)`$. Their derivatives at $`q=0`$ differ. Thus a general finite system with a shared central coupling cannot be treated as an already completed determinant factor.

## 6. What generic ranks can miss

Here is an algebraic test for any attempt to read separate torsion and fixed-lattice indices purely from generic ranks. It even preserves the rational pairing and a semisimple isometry.

Over $`\mathbb Q_p`$ take a plane $`U`$ with basis $`e,f`$ and $`A=\operatorname{diag}(1,1+p^n)`$ for $`n\ge1`$. On $`U\oplus U^*`$ take the symmetric hyperbolic pairing
```math
\langle(v,\phi),(w,\psi)\rangle=\phi(w)+\psi(v)
```
and $`F=A\oplus A^{-t}`$. For $`0\le a\le n`$ take
```math
L_a=\mathbb Z_p e+\mathbb Z_p(f+p^{-a}e),\qquad
 T_a=L_a\oplus L_a^\vee ,
```
where $`L_a^\vee`$ denotes the integral dual inside $`U^*`$. Each $`T_a`$ is unimodular and $`F`$-stable. Indeed the off-diagonal entry of $`A`$ in the displayed basis is $`-p^{n-a}`$ and the determinant is a unit. The fixed lattice is
```math
\mathbb Z_p e\oplus p^a\mathbb Z_p e^\vee ,
```
of Gram determinant valuation $`2a`$. The only nonzero elementary divisor of $`1-A`$ on $`L_a`$ has valuation $`n-a`$, by taking the gcd of its entries. Dualizing preserves this valuation since $`A`$ is invertible over $`L_a`$. Thus
```math
\operatorname{length}(\operatorname{coker}(1-F:T_a\to T_a))_{\rm tors}
       =2(n-a).
```
All statements include $`p=2`$. The rational labeled spaces, operator and form are identical for every parameter. Any rank of a construction from those rational data alone, including finite systems of kernels, images, intersections and projections, stays unchanged. The fixed-lattice determinant and the torsion length vary, while their valuation sum remains $`2n`$.

This obstruction concerns recovery of the **separate** indices. It is compatible with a formula for their product, as in [`frobenius.md`](frobenius.md), §3. The geometric system also has integral reductions and degree data beyond generic ranks. The example gives no counterexample to a method using such data and no impossibility result for the strong BSD formula. The remaining task is an independent identification of the absolute arithmetic normalization with the analytic one.

## 7. Scope of checks

I compared the projection and uniformity arguments with III, §§8.10–8.17. I also tested (1) for the empty background with exact integer arithmetic by expanding each determinant into principal minors and multiplying the resulting polynomials modulo the squares of the variables. I used all 36 combinations of $`1,2,3`$ original vertices, $`d=1,2`$ and weight vectors $`(1),(2),(1,1),(1,2),(2,2),(1,1,2)`$. In each case I took integer $`A_\nu`$, positive definite integer $`H_\nu,C_\nu`$ formed as identity plus a Gram matrix, and set $`D_\nu=H_\nu+A_\nu C_\nu A_\nu^t,\ B_\nu=A_\nu C_\nu`$. All 36 coefficients agreed with the right side of (1) using $`H_\nu`$. These checks test the polynomial identity and its normalization only. The background and asymptotic arguments rely on the inputs listed at the start.
