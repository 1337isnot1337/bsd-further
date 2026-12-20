# The height boundary in the rank-two character count

The logarithm of the denominator gives a second, arithmetically computable trace from the primitive character counts of [`character-flow.md`](character-flow.md). Pairing it with the dual height lattice gives the predicted integer $`d`$. The missing step is equality with the constant deficit of the original count. Sections 3–6 measure the effect of the other divisors at the boundary and identify the threshold for exponential agreement with the center mean.

## 1. A Gaussian shell of denominators

Assume only that $`E/\mathbb Q`$ has algebraic rank two. Write $`M=E(\mathbb Q)`$, $`d=|M_{\rm tors}|`$, $`H`$ for the height matrix in the logarithmic $`x`$-height convention and $`R=\det H`$. For $`P\ne O`$ write $`x(P)=a_P/b_P^2`$ in lowest terms, $`b_P>0`$, in a fixed minimal integral equation. Put
```math
U(P)=\tfrac12 k^{\mathsf t}Hk,\qquad
G_T(x)=\frac{1}{\sqrt{4\pi aT}}\exp\left(-\frac{(x-T)^2}{4aT}\right),
\qquad a=1/64,
```
where $`k\in\mathbb Z^2`$ gives the free coordinates of $`P`$. Then
```math
\boxed{\displaystyle
\sum_{P\in M\setminus\{O\}}G_T(\log b_P)=
\frac{2\pi d}{\sqrt R}+O_E(T^{-1/4}).}
```
We give details since replacing the canonical height by the denominator in a thin shell requires control of the real place.

**Quadratic shell.** For any positive two-by-two matrix $`H`$ representing a symmetric form, Poisson summation gives
```math
\sum_{k\in\mathbb Z^2}G_T(k^{\mathsf t}Hk/2)=
\frac{2\pi}{\sqrt{\det H}}+O_H(T^{-1/4}).
```
After a linear change consider $`f_T(x)=G_T(|x|^2/2)`$ on $`\mathbb R^2`$. The integral is $`2\pi\int_0^\infty G_T(u)\,du=2\pi+O(e^{-cT})`$. For nonzero frequencies in a fixed dual lattice, apply the radial Fourier formula to $`(1-\Delta/(4\pi^2))^2 f_T`$. Its radial profile in $`u=|x|^2/2`$ has bounded $`L^1(du)`$ norm and exponentially small mass on $`u\le T/2`$. Indeed the radial Laplacian is $`2u\partial_u^2+2\partial_u`$, and each Gaussian derivative costs $`T^{-1/2}`$ times a polynomial in $`(u-T)/\sqrt T`$. On $`u\ge T/2`$, the Bessel factor $`J_0(2\pi|\xi|\sqrt{2u})`$ is $`O_H(T^{-1/4})`$ by the usual large-argument bound. Dividing back gives $`O_H(T^{-1/4}(1+|\xi|^2)^{-2})`$, summable on the dual lattice.

**Real-place estimates.** Write $`L(P)=\frac12\log^+|x(P)|`$, interpreted as zero when $`x(P)=0`$. Bounded difference of heights gives
```math
U(P)=\log b_P+L(P)+O_E(1).
```
There are two useful controls.

1. Except for finitely many points, $`L(P)\le U(P)/4`$. Here is a Roth argument. If the inequality fails infinitely often, write $`P=[8]Q+D`$ with $`D`$ fixed from a finite set of representatives modulo $`8M`$ after passing to a subsequence. In a local real group coordinate $`P`$ is within $`O_E(e^{-L(P)})`$ of $`O`$. Since $`[8]`$ is étale, $`Q`$ approaches a fixed algebraic preimage $`Q_0`$ of $`-D`$ within $`O_{E,D}(e^{-L(P)})`$ on a further subsequence. Use $`x`$ near a finite $`Q_0`$ and $`1/x`$ near $`O`$. These rational values approach a fixed algebraic number with error $`O_{E,D}(e^{-L(P)})`$. Their logarithmic height is $`2U(Q)+O_E(1)`$, whereas $`L(P)>U(P)/4=16U(Q)+O_{E,D}(\sqrt{U(Q)}+1)`$. This contradicts Roth's theorem, or the elementary rational lower bound if the limit is rational. Equality to the limit occurs for at most finitely many $`Q`$. Only the tails outside a fixed multiple of the height range use this ineffective input.
2. For two distinct points with $`L(P),L(Q)\ge J`$ large, the same local coordinate gives $`L(P-Q)\ge J-O_E(1)`$, hence $`U(P-Q)\ge J-O_E(1)`$. In particular their free coordinates in the metric $`U^{1/2}`$ are separated by $`\gg_E\sqrt J`$. In an annulus $`|U(P)-T|\le W`$ with $`W\ll T`$, the number of such points is
```math
O_E\left(1+W/J+\sqrt{T/J}\right).
```
This follows by packing disjoint disks of radius a small multiple of $`\sqrt J`$ in the enlarged annulus.

**Replacing the height.** Contributions outside $`T/2\le U(P)\le2T`$ are exponentially small for both shells, by estimate 1 and the elementary $`O_E(1+Y)`$ bound for the number with $`U(P)\le Y`$. Inside this annulus, the points with bounded $`L(P)`$ contribute $`O_E(T^{-1/2})`$ to the difference by the Gaussian derivative bound. Indeed strips of $`U`$-width $`\sqrt T`$ contain $`O_E(\sqrt T)`$ lattice points by disk packing, and the strip bounds decay as a Gaussian in the strip index.

For the remaining points divide $`L(P)`$ into dyadic ranges $`[J,2J)`$ from a sufficiently large fixed threshold up to $`O_E(T)`$. First take $`J\le\sqrt T`$. In each strip of width $`\sqrt T`$ the error per point is at most $`O_E(J/T)`$ times a Gaussian in its strip index, since the shift of the argument is $`O_E(J)`$. The same packing as in estimate 2 applied to a strip centered at any $`U\asymp T`$ bounds the total over all strips for that $`J`$ by
```math
O_E\left(\frac{J}{T}\left(1+\frac{\sqrt T}{J}+\sqrt{\frac TJ}\right)\right).
```
For $`J>\sqrt T`$, use strips of width $`J`$ instead. The bound per point is $`O(T^{-1/2})`$ times a Gaussian in the strip index after enlarging the central strip by a fixed factor to allow the shift $`O_E(J)`$. The total for that $`J`$ is $`O_E(T^{-1/2}(1+\sqrt{T/J}))`$. Summation over dyadic $`J`$ gives $`O_E(T^{-1/4})`$ in both ranges. Together with the quadratic shell estimate and $`d`$ choices of torsion coordinate, this proves the formula.

## 2. The terminal contribution as a trace of the same finite characters

Now assume finite $`\mathrm{Sha}`$ of order $`h`$ to use the primitive sums $`A_n^{\rm prim}`$ of [`character-flow.md`](character-flow.md). Let $`B_m`$ be the product of the Néron quotients there and $`B_1`$ trivial. Fix a smooth $`0\le\eta\le1`$ supported in $`(1/2,2)`$ and equal to one on $`[3/4,7/4]`$. Define the test by
```math
\widehat\Phi_T(w)=\eta\left(\frac{w^{\mathsf t}H^{-1}w}{2T}\right).
```
Poisson summation and summing exact conductors gives
```math
\frac{1}{|B_m|}\sum_{n\mid m}A_n^{\rm prim}(\Phi_T)
=\frac{hR}{d}\sum_{P\ne O}\eta(U(P)/T)\mathbf1_{m\mid b_P}.
```
Indeed all characters of $`B_m`$ occur exactly once when summing their exact conductors. Their sum divided by the group order is the indicator of the identity. In a minimal equation the formal parameter gives $`P\in E_j(\mathbb Q_p)`$ precisely when $`p^j\mid b_P`$. The test removes $`O`$ and all torsion points.

Form the finite statistic
```math
\mathcal B_T=\sum_{m\le e^{3T}}
\left(\sum_{j\mid m}\mu(m/j)G_T(\log j)\right)
\frac{\sum_{n\mid m}A_n^{\rm prim}(\Phi_T)}{|B_m|}.
```
For any contributing $`P`$, $`\log b_P\le2T+O_E(1)`$, so the full divisor sum is present. Möbius inversion selects exactly $`j=b_P`$ and gives
```math
\mathcal B_T=\frac{hR}{d}
\sum_{P\ne O}\eta(U(P)/T)G_T(\log b_P)
=2\pi h\sqrt R+O_E(hT^{-1/4}).
```
The omitted part of the shell is exponentially small by section 1. Alternatively, the annular version follows by the same packing argument inside $`[T/2,2T]`$ alone, without Roth.

For an intrinsic normalization choose a Schwartz test $`\Psi`$ whose Fourier transform has value one at zero and vanishes on every nonzero element of $`H\mathbb Z^2`$. For a good prime $`p_0\ge3`$, reduction on rational torsion is injective by the torsion-free formal group at that prime. Thus the same character identity gives
```math
V_*=\frac{A_1^{\rm prim}(\Psi)+A_{p_0}^{\rm prim}(\Psi)}{|B_{p_0}|}=\frac{hR}{d}.
```
Finally the real dual lattice is $`H^{-1}\mathbb Z^2`$. By section 1,
```math
\mathcal D_T=\sum_{y\in H^{-1}\mathbb Z^2}G_T(y^{\mathsf t}Hy/2)
=2\pi\sqrt R+O_E(T^{-1/4}).
```
We have obtained the prescribed integer from a different combination of the same arithmetic distribution,
```math
\boxed{\displaystyle\frac{\mathcal B_T\mathcal D_T}{4\pi^2 V_*}
=d+O_E(T^{-1/4}).}
```
In particular the normalization uses no elliptic $`L`$-value. To prove strong BSD by this route one still has to match this trace to the adjacent-time difference in section 7 of [`character-flow.md`](character-flow.md). Möbius inversion has altered the contributions of the proper divisors.

## 3. The contribution of proper divisors at the boundary

For $`P\ne O`$ the original primitive Fourier mode, without truncating the Gaussian tails, is exactly
```math
\mathcal W_T(P)=\sum_{j\mid b_P}u(j)K_T(\log j),\qquad
u(j)=|B_j|/j,\qquad
K_T(x)=\sum_{k\ge1}\frac{\mu(k)}{k}G_T(x+\log k).
```
This follows from the primitive local character sums in section 7 of the character note. There is a fixed $`c>0`$ such that, for $`0\le x\le T`$ and $`\sigma=(x-T)/(2aT)`$,
```math
K_T(x)=
\begin{cases}
G_T(x)\big(1/\zeta(1+\sigma)+O(1/T)\big)+O(e^{-cT})
& -\eta_0\le\sigma\le0,\\
O(e^{-cT}) & \sigma<-\eta_0
\end{cases}
```
with a small fixed $`\eta_0>0`$. This uses no Riemann hypothesis. Invert the bilateral Gaussian transform on $`\Re s=1/T`$ with integrand
```math
\frac{\exp((T-x)s+aTs^2)}{\zeta(1+s)} .
```
Choose $`\eta_0`$ small enough that the reciprocal is holomorphic on $`|\Re s|\le2\eta_0`$, $`|\Im s|\le2\eta_0`$, and real negative on $`-\eta_0\le s<0`$. The tails above $`|\Im s|=\eta_0`$ are exponentially small since the reciprocal on the initial line is $`O(T)`$. Shift the central segment to $`\Re s=\max(\sigma,-\eta_0)`$. The joins are exponentially small, since on their nonpositive portions the quadratic exponent in $`\Re s`$ is maximized at zero. For $`\sigma<-\eta_0`$ the displaced segment gives exponential decay. Otherwise the vertical integral on the new segment is a centered Gaussian in the imaginary coordinate times $`\exp(-(T-x)^2/(4aT))`$. The first-order imaginary term in the Taylor expansion of the reciprocal integrates to zero. Bounded second derivative gives the stated relative-scale error.

In particular if $`T-2\sqrt T\le x\le T-\sqrt T`$, then $`K_T(x)`$ is negative of order $`1/T`$ since $`1/\zeta(1+\sigma)=\sigma+O(\sigma^2)`$. For every $`0\le x\le T-\sqrt T`$ its positive part is $`O(e^{-cT})`$. It follows that for points in this inner boundary shell one has
```math
-\mathcal W_T(P)\gg_E
\frac{1}{T}\sum_{\substack{j\mid b_P\\T-2\sqrt T\le\log j\le T-\sqrt T}} u(j)
-O_E(e^{-c'T}).
```
The exponential remainder follows since $`\sum_{j\mid b_P}u(j)=\exp(o(T))`$ at this scale.

**A sequence with a large boundary contribution.** Fix a nontorsion $`P_0`$. Write $`b_m=b_{[m]P_0}`$ for this paragraph. For all sufficiently large $`m`$, $`b_m`$ has a prime not dividing any earlier $`b_i`$. Here is a short justification. At each prime $`p`$, the indices of points in the formal group are multiples of the first such index. For odd $`p`$ the formal logarithm on the first kernel shows that multiplying such an index by $`l`$ adds $`v_p(l)`$ to the denominator valuation. At $`2`$ there is an extra bounded error depending on $`P_0`$ by passing once into the second kernel. If every prime divisor of $`b_m`$ had appeared earlier, for each choose a prime $`l\mid m`$ with the given prime already dividing $`b_{m/l}`$. The valuation comparison implies
```math
\log b_m\le\sum_{l\mid m,\ l\ {\rm prime}}\log b_{m/l}+\log m+O_E(1).
```
The coefficient on the right of $`m^2U(P_0)`$ is at most $`\zeta(2)-1<3/4`$, contradicting the lower estimate in section 1 for large $`m`$. Constants in this paragraph may depend on $`P_0`$.

Let $`k`$ be the product of the first $`s`$ primes and take $`P=[k^3]P_0`$. Choose $`T`$ by $`\log b_{k^3}=T-\tfrac32\sqrt T`$. Then $`T\asymp_{E,P_0} k^6`$ and $`\log b_k=O_{E,P_0}(k^2)=o(\sqrt T)`$. Every divisor $`g`$ of $`b_k`$ gives a distinct $`j=b_{k^3}/g`$ contributing in the inner shell. The first-appearance primes for all sufficiently large divisors of $`k`$ are distinct and divide $`b_k`$, so $`\omega(b_k)\ge2^s-O_{E,P_0}(1)`$. With $`C_E\ge1`$ an upper bound on all $`u(p)`$ we have $`u(b_{k^3}/g)\ge u(b_{k^3})C_E^{-\omega(g)}`$. Restricting to squarefree $`g`$ shows that
```math
\frac{-\mathcal W_T(P)}{u(b_{k^3})\,|K_T(\log b_{k^3})|}
\gg_{E,P_0}(1+C_E^{-1})^{\,2^s-O_{E,P_0}(1)}.
```
The exponential error is negligible since $`u(b_{k^3})\ge\exp(-o(T))`$ by the divisor bound and the uniform positive lower bound on $`u(p)`$. Since $`\log T=O(s\log(2s))`$, this ratio exceeds every fixed power of $`T`$ eventually. This is a comparison of **individual modes**. It gives no conclusion about cancellation between different points in the full trace.

## 4. A sharp threshold for averaging over rational translates

The previous calculation can be strengthened to an absolute statement for the **whole** primitive count. Use $`\mathcal N_T(y)`$ from section 7 of [`character-flow.md`](character-flow.md) with variable center $`y`$, the same finite level cutoff and $`\Phi_T(x)=T\Phi(\sqrt T(x-y))`$. Write
```math
\|w\|_*^2=\tfrac12w^{\mathsf t}H^{-1}w,\qquad
u_0=\min_{P\in M\setminus M_{\rm tors}} U(P)>0.
```
Here we allow Fourier support in the **closed** unit ellipse $`\|w\|_*\le1`$. The function of $`y`$ is periodic on $`Y=\mathbb R^2/H^{-1}\mathbb Z^2`$. Let $`\overline{\mathcal N}_T`$ be its Haar probability mean, and for a positive integer $`q`$ put
```math
\mathcal N_{T,q}=q^{-2}\sum_{y\in Y[q]}\mathcal N_T(y).
```

**Theorem.** Whenever $`q>\sqrt{T/u_0}`$, one has $`\mathcal N_{T,q}=\overline{\mathcal N}_T`$ exactly. There is a fixed nonnegative Schwartz test $`\Phi`$ with integral one and nonnegative Fourier transform supported in the closed unit ellipse, and a sequence of integers $`q\to\infty`$ with
```math
T=u_0q^2+\tfrac32\sqrt{u_0}\,q ,
```
such that for each fixed $`A>0`$, eventually
```math
\overline{\mathcal N}_T-\mathcal N_{T,q}>T^A,\qquad
\|\mathcal N_T-\overline{\mathcal N}_T\|_{L^1(Y)}>T^A .
```
Thus $`q/\sqrt{T/u_0}\to1`$ from below along the sequence. This uses the rank-two lattice and finite $`\mathrm{Sha}`$, without elliptic RH. With the additional analytic hypotheses in the character note the mean still has the same two-term expansion there. Indeed averaging kills all nonzero free coordinates, so the mean depends on $`\Phi`$ only through its integral and can be calculated with a strictly smaller Fourier support.

**Fourier expansion.** By section 3 of the character note,
```math
\mathcal N_T(y)=\frac{\Omega hR}{d}
\sum_{P\in M}
e(-\lambda(P)\cdot y)\,
\widehat\Phi(\lambda(P)/\sqrt T)\,
\mathcal W_T^{\rm cut}(P),
```
where $`\mathcal W_T^{\rm cut}(P)`$ is the primitive Fourier sum restricted to $`e^{T/2}<n<e^{2T}`$. For $`P\ne O`$ one may use $`\mathcal W_T(P)`$ of section 3 in its place with error $`O_E(e^{-cT})`$ per point. This follows directly by bounding each primitive character sum by $`|B_n|\ll_E n^{1+1/10}`$ in the Gaussian tails. Use the truncated formula itself for all exact cancellation statements. Grid averaging retains precisely the $`P`$ with free coordinates divisible by $`q`$, whereas the mean retains the torsion. This gives the first assertion by support. For the stated choice of $`T`$ and all large $`q`$, the only extra terms retained by grid averaging are $`q`$ times shortest free vectors, with all their torsion translates. Indeed the next distinct positive value of $`U`$ on the lattice is separated from $`u_0`$ by a fixed gap.

**The test.** Set $`F(w)=\exp(-\log^2(1-4\|w\|_*^2))`$ on $`\|w\|_*<1/2`$, extending it by zero. It is smooth with all derivatives zero on the boundary. Let $`\widehat\Phi=(F*F)/\int F^2`$. This is an even nonnegative function with value one at zero, and $`\Phi`$ is the normalized square modulus of the inverse transform of $`F`$. If $`\|w\|_*=1-\rho`$ with $`0<\rho<1/2`$, integrating over $`\|v-w/2\|_*\le\rho/4`$ gives
```math
\widehat\Phi(w)\gg_E \rho^2\exp(-2\log^2(\rho/2)).
```
For all the extra grid modes the loss is therefore at most a factor $`\exp(O_E((\log q)^2))`$.

**Choosing a shortest-vector multiple at the boundary.** Fix $`P_0`$ of height $`U(P_0)=u_0`$. Let $`k`$ be the product of the first $`s`$ primes. Choose $`q`$ from $`k^3,k^3+k`$ so that
```math
L([q]P_0)\le u_0 k^2+O_E(1).
```
Such a choice is possible since the two points differ by $`[k]P_0`$, using the real-coordinate inequality from section 1. Write $`P=[q]P_0`$ and $`b=b_P`$. We have $`\log b=u_0q^2+O_E(k^2)`$, so $`T-\log b=(3/2+o(1))\sqrt T`$. Every divisor $`g`$ of $`b_{[k]P_0}`$ gives a divisor $`j=b/g`$ in the inner shell of section 3 since $`k\mid q`$. The number of distinct such $`g`$ is at least $`\exp(c_0 2^s)`$ for some $`c_0>0`$, by the first-appearance argument there.

**Removing the local-weight loss.** We show
```math
\sum_{\substack{g\mid b\\\log g\le\sqrt T/8}}u(b/g)
\ge\exp(c_1 2^s)
```
for some $`c_1>0`$. Let $`J`$ be the number of distinct primes at most $`q^4`$ dividing $`b`$. The total number of prime factors without multiplicity is $`O_E(q^2/\log q)`$, by the factorial lower bound on their product. For any $`g\mid b`$, Hasse and the fixed bad factors give
```math
u(b/g)\ge \exp(-C_E(1+\sqrt J)).
```
Indeed the sum of $`p^{-1/2}`$ over the $`J`$ smaller primes is $`O(\sqrt J)`$ even using all integers in place of primes, and the larger primes contribute $`O_E(1)`$ in total.

Put $`l=\lfloor c_2q/\log q\rfloor`$ with a sufficiently small fixed $`c_2>0`$. Every product of at most $`l`$ distinct smaller primes is admitted since $`4l\log q\le\sqrt T/8`$. If $`J\le l`$ there are at least $`\max(2^J,\exp(c_0 2^s))`$ admissible divisors, using both families above. Their log count dominates $`C_E(1+\sqrt J)`$ with a remainder $`\gg_E 2^s`$. If $`l<J\le q^{3/2}`$, the $`2^l`$ products of any fixed $`l`$ primes suffice, since $`\sqrt J=o(l)`$. If $`J>q^{3/2}`$, the log count is at least $`\log\binom{J}{l}\ge l\log(J/l)\gg_E q`$, while $`\sqrt J=O_E(q/\sqrt{\log q})`$. This proves the asserted lower bound in all cases.

**The sign and the mean.** The saddle estimate gives $`-\mathcal W_T(P)\ge\exp(c_3 2^s)`$ for large $`s`$ after absorbing the factor $`1/T`$. For **every** shortest-vector multiple retained by the grid, including every torsion translate, one has $`\log b_{P'}\le U(P')+O_E(1)\le T-\sqrt T`$. Each such mode has positive part at most $`O_E(e^{-cT})`$ by section 3. There are boundedly many of them. The term at $`P`$ therefore cannot be canceled. Since $`\log q=O(s\log(2s))`$, its contribution even after the Fourier loss exceeds every fixed power of $`T`$. This proves the grid assertion. The individual Fourier coefficient of the mean-subtracted function at frequency $`\lambda(P)`$ also exceeds every fixed power in magnitude, since only torsion translates coincide in frequency. Its magnitude is bounded by the $`L^1`$ norm, proving the other assertion.

The conclusion concerns absolute errors on the scale of the constant secondary term. The leading positive count is exponentially larger. No conclusion about the value of the center mean follows from the failure of this grid approximation below the threshold.

## 5. The minimum and fixed translates

For **every** fixed real Schwartz test with nonnegative Fourier transform supported in the closed unit ellipse, the count is minimized at zero up to an error smaller than every power of $`1/T`$. More precisely, write $`c_T(w)`$ for the coefficient multiplying $`e(-w\cdot y)`$ in the expansion of section 4. For every $`A>0`$,
```math
\sum_{w\ne0}\max(c_T(w),0)\ll_{E,\Phi,A}T^{-A},\qquad
\overline{\mathcal N}_T-\mathcal N_T(0)
=\|\mathcal N_T-\overline{\mathcal N}_T\|_\infty+O_{E,\Phi,A}(T^{-A})
=\sum_{w\ne0}|c_T(w)|+O_{E,\Phi,A}(T^{-A}).
```
The second and third comparisons follow from the first by the triangle inequality and the value at zero. In particular $`\mathcal N_T(y)\ge\mathcal N_T(0)-O_{E,\Phi,A}(T^{-A})`$ uniformly in $`y`$.

**Proof of the sign estimate.** Every contributing nontorsion point satisfies $`\log b_P\le T+C_E`$ for fixed $`C_E>0`$. The saddle estimate of section 3 extends to $`T\le x\le T+C_E`$ by the same contour shift to $`\sigma=O_E(1/T)`$, whose horizontal joins still have exponential decay. Choose a fixed large $`C_0`$ so that the positive part of $`K_T(x)`$ is exponentially small for $`0\le x\le T-C_0`$. Indeed $`1/\zeta(1+\sigma)\le-c|\sigma|`$ on the small negative interval, and $`|\sigma|\ge C_0/(2aT)`$ absorbs the $`O(1/T)`$ error. In the remaining interval $`[T-C_0,T+C_E]`$ we have $`K_T(x)=O_E(T^{-3/2})`$.

It suffices to consider $`b=b_P`$ with $`\log b\ge T-C_0`$. Among the terms $`j=b/g`$ of section 3 only $`g\le e^{C_0+C_E}`$ can give nonnegligible positive contributions. These have $`u(b/g)\ll_E u(b)`$, so their total positive part is $`O_E(u(b)T^{-3/2})`$. If there is a prime $`p\mid b`$ with $`B\le\log p\le\sqrt T/8`$, the single term $`j=b/p`$ satisfies
```math
-u(b/p)K_T(\log(b/p))\gg_E u(b)(\log p)T^{-3/2}
```
for $`B`$ sufficiently large. In fact $`T-\log(b/p)`$ is comparable to $`\log p`$ and at most $`\sqrt T/4`$, and $`u(b/p)\gg_E u(b)`$. Choose $`B`$ large enough that this one negative term absorbs the previous total. If there is no such prime, then $`u(b)=O_E(1)`$. The primes below $`e^B`$ contribute boundedly, and the $`O_E(\sqrt T)`$ primes above $`e^{\sqrt T/8}`$ have factors $`1+O_E(e^{-\sqrt T/16})`$ by Hasse. In either case the whole mode has positive part $`O_E(T^{-3/2})`$. It is exponentially small except when $`U(P)\ge T-C_0-C_E`$. In this last range the smooth Fourier test vanishes to all orders at the boundary, giving a further $`O_{E,\Phi,A}(T^{-A})`$ factor. Summing over $`O_E(T)`$ points and restoring the exponentially small cutoff error proves the claim.

**Obstruction for atomic averages.** Use the single explicit test of section 4 for the rest of this section. Let $`\nu`$ be a fixed probability on $`Y`$. Suppose that for some nontorsion $`P_0`$ the projection
```math
\theta(y)=\lambda(P_0)\cdot y\pmod{1}
```
pushes $`\nu`$ to a probability with an atom. This includes any probability with an atom on $`Y`$, in particular arbitrary weighted averages of countably many rational or irrational translates. Write
```math
f_T=\nu*(\mathcal N_T-\overline{\mathcal N}_T),\qquad
\Lambda=e^{1+a},\qquad D_T=\frac{f_{T+1}-\Lambda f_T}{\Lambda-1}.
```
For each such $`\nu`$ there are $`T\to\infty`$ and $`T'=T+o(T)`$ along which both $`\|f_T\|_1`$ and $`\|D_{T'}\|_1`$ exceed every fixed power of their respective time parameters. When all the Fourier coefficients of $`\nu`$ are nonnegative, one can instead take the quantities $`-f_T(0)`$ and $`D_{T'}(0)`$. In particular this covers evaluation at the single center zero and averaging on any fixed complete torsion grid.

**Finding a surviving multiple.** Suppose the atom at $`\theta_0`$ has mass $`\alpha>0`$. Let
```math
K_J^*(t)=\sum_{|j|\le J}\left(1-\frac{|j|}{J+1}\right)e(jt)
```
be the nonnegative Fejér kernel. For every large $`k`$ and a fixed $`J>8/\alpha`$,
```math
\int_Y K_J^*(k^3(\theta-\theta_0)) K_J^*(k(\theta-\theta_0))\,d\nu
\ge \alpha(J+1)^2.
```
There must be a $`1\le j\le J`$ with two distinct $`l\in[-J,J]\cap\mathbb Z`$ such that
```math
|\widehat\nu((jk^3+lk)\lambda(P_0))|\ge\alpha/4 .
```
Otherwise the $`j=0`$ terms and at most one large coefficient per nonzero $`j`$, using conjugacy for negative $`j`$, contribute at most $`3(J+1)`$, and the other terms at most $`(\alpha/4)(J+1)^2`$. Apply the real-place separation bound to these two multiples to choose $`q=jk^3+lk`$ satisfying
```math
k\mid q,\qquad q\asymp_\nu k^3,\qquad L([q]P_0)=O_{E,\nu}(k^2).
```
With $`k`$ the product of the first $`s`$ primes and $`T=u q^2+\tfrac32\sqrt u\,q`$, $`u=U(P_0)`$, all the estimates of section 4 for the chosen multiple follow. Only the grid argument required a shortest vector. In particular $`-c_T(q\lambda(P_0))\ge\exp(c\,2^s)`$ for large $`s`$. The multiplier has magnitude at least $`\alpha/4`$, so this single coefficient proves the $`L^1`$ assertion for $`f_T`$. For nonnegative multipliers, all other coefficients together have total positive part $`o(1)`$ by the sign estimate. This proves the stronger assertion at zero.

**Comparison with every other probability.** There is also a conclusion without any assumption on atoms. For every fixed $`\nu\ne\delta_0`$, along a sequence depending on $`\nu`$,
```math
\int_Y\mathcal N_T(y)\,d\nu(y)-\mathcal N_T(0)>T^A
```
eventually for every fixed $`A>0`$. Choose $`P_0`$ from a free basis with
```math
d_\nu(1)>0,\qquad
d_\nu(n)=\|e(n\theta)-1\|_{L^2(\nu)}.
```
This is possible because the basis characters separate zero from every other point. The function $`d_\nu`$ is even and subadditive by the triangle inequality. Let $`K_1,K_2`$ be products of the first and second blocks of $`s`$ consecutive primes. Choose $`aK_1+bK_2=1`$ with $`|a|\le K_2`$, $`|b|\le K_1`$. For at least one of $`k=|a|K_1, |b|K_2`$ we have $`d_\nu(k)\ge d_\nu(1)/2`$. Among $`k^3+lk`$ for $`l=0,1,2,3`$, each adjacent pair contains an index with $`d_\nu(k^3+lk)\ge d_\nu(1)/4`$. Thus there are two distinct choices. Real-place separation selects one such $`q`$ with $`L([q]P_0)=O_E(k^2)`$. The section 4 argument still works because $`k`$ has at least $`s`$ distinct prime factors and $`\log k=O(s\log(2s))`$. Take $`T=u q^2+\tfrac32\sqrt u\,q`$ as above.

In the difference of counts each real coefficient $`-c_T(w)`$ is multiplied by $`1-\Re\widehat\nu(w)\in[0,2]`$, using evenness. At $`w=q\lambda(P_0)`$ this multiplier equals $`d_\nu(q)^2/2`$, bounded away from zero. The sign estimate bounds the total adverse contribution by $`o(1)`$, proving the comparison. This result concerns comparison with the single center zero. A diffuse probability can still reproduce the Haar mean exactly.

**Passing to adjacent times.** Uniformly in the probability $`\nu`$,
```math
\|f_T\|_\infty\le\exp(O_E(T/\log T)).
```
Indeed every nonzero free mode has $`\log b_P\le T+O_E(1)`$, so the usual divisor bound and bounded $`u(p)`$ give $`\sum_{j\mid b_P}u(j)\le\exp(O_E(T/\log T))`$. Apply section 3 and the trivial bound $`K_T(x)=O(1)`$ for $`T\le x\le T+O_E(1)`$ by absolute summation. The number of modes is $`O_E(T)`$. For $`m=\lceil T/\sqrt{\log T}\rceil`$ iterate the definition of $`D_T`$ to obtain
```math
f_T=\Lambda^{-m}f_{T+m}-(1-\Lambda^{-1})\sum_{j=0}^{m-1}\Lambda^{-j}D_{T+j}.
```
The first term tends uniformly to zero. The weights in the sum are nonnegative and sum to less than one, so one $`T'=T+j`$ has the asserted lower bound, either in norm or at the stated center. This also applies to the varying grid in section 4 by holding its $`q`$ fixed in the iteration, and $`q/\sqrt{T'/u_0}`$ still tends to one from below.

These results obstruct an argument that requires all such translate averages to reproduce the constant term at the closed support boundary. They leave intact both exact Haar averaging and the strictly interior support estimates of [`character-flow.md`](character-flow.md).

## 6. Exactly when the error is exponentially small

For a nonzero Schwartz test with Fourier support in the closed unit ellipse put
```math
r_*=\max_{\operatorname{supp}\widehat\Phi}\|w\|_*,\qquad
I(r)=\frac{(1-r^2)^2}{4a},\qquad
F_T=\mathcal N_T-\overline{\mathcal N}_T,\qquad
H_T=\frac{F_{T+1}-\Lambda F_T}{\Lambda-1}.
```
For every $`1\le p\le\infty`$, the norms $`\|F_T\|_p`$ and $`\|H_T\|_p`$ decay exponentially if and only if $`r_*<1`$. More precisely, whenever $`r_*`$ is sufficiently close to one, including one itself,
```math
\boxed{\displaystyle
\limsup_{T\to\infty}\frac{\log\|F_T\|_p}{T}
=\limsup_{T\to\infty}\frac{\log\|H_T\|_p}{T}
=-I(r_*).}
```
Here $`\log0=-\infty`$. No sign condition on $`\widehat\Phi`$ and no elliptic RH are needed for these comparisons to the mean.

**Upper bound.** In each retained nonzero free mode, $`\log j\le\log b_P\le r_*^2T+O_E(1)`$. The saddle bounds of sections 3 and 5 and the cutoff error give
```math
\|F_T\|_\infty\le\exp\big(-\min(I(r_*),c)T+o(T)\big)
```
for some fixed $`c>0`$, since the weighted divisor sum and the number of points are subexponential. The same holds for $`H_T`$. Decrease $`c`$ if necessary so that $`c<1+a`$ and $`I(r)<c`$ implies $`(1-r^2)/(2a)<\eta_0`$.

**Lower bound.** Suppose $`I(r_*)<c`$. For $`r<r_*`$ arbitrarily close to $`r_*`$ we can choose a nontorsion $`P_0`$ with
```math
\widehat\Phi\big(r\lambda(P_0)/\sqrt{U(P_0)}\big)\ne0.
```
Indeed, directions of the nonzero lattice vectors are dense in the unit ellipse boundary, and the set on which the test transform is nonzero is open. Fix one such $`r`$ with $`I(r)<c`$. For each large integer $`k`$ the separation inequality of section 1 gives $`q=k`$ or $`k+1`$ with $`L([q]P_0)=O_{E,P_0}(1)`$. Put $`P=[q]P_0`$ and $`T=U(P)/r^2`$. Thus $`\log b_P=r^2T+O_{E,P_0}(1)`$. The saddle for $`j=b_P`$ converges to the strictly negative number $`(r^2-1)/(2a)`$, so
```math
-u(b_P)K_T(\log b_P)\ge\exp(-I(r)T-o(T)).
```
Here $`u(b_P)\ge\exp(-o(T))`$ by the uniform positive lower bound on local factors and the divisor bound. For every divisor of $`b_P`$ and of each torsion translate's denominator the positive part of the kernel is $`O_E(e^{-cT})`$, since all their logarithms are at most $`r^2T+O_E(1)`$. Hence the term displayed survives in the coefficient at $`q\lambda(P_0)`$, multiplied by a fixed nonzero transform value. Its absolute value is bounded above by $`\|F_T\|_1`$. Letting $`r`$ approach $`r_*`$ proves the first equality. The adjacent-time equality follows by the iteration in section 5 with $`m=\lceil T\rceil`$. An eventual bound $`\|H_T\|_p\le e^{-(I(r_*)+\epsilon)T}`$ would force a strictly better exponent for $`F_T`$ as well.

**Arbitrary subexponential accuracy at the boundary.** For every increasing function $`L(T)\to\infty`$ with $`L(T)=o(T)`$ one can choose a single nonnegative Schwartz test of integral one with nonnegative Fourier transform supported on the entire closed unit ellipse such that
```math
\|F_T\|_\infty+\|H_T\|_\infty=O(e^{-L(T)}).
```
For a sequence $`1/2\le r_i\uparrow1`$ with all $`r_i<1`$, take $`\Phi_i(x)=r_i^2\Phi(r_i x)`$ using section 4. For each $`i`$ the upper bound gives a finite $`C_i=\sup_{T\ge1}e^{L(T)}\|F_T(\Phi_i)\|_\infty`$. Normalize the weighted sum of these tests with weights $`2^{-i}/(1+C_i)`$ to have integral one. All Schwartz seminorms of the summands before weighting are uniformly bounded by scaling. Positivity gives the asserted full support and linearity gives the bound. Thus the exponential threshold alone does not decide convergence at the scale of a constant.
