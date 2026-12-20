# A second height range in the congruences for genus-one curves

> [Counterexamples in the secant review](secants-audit.md). The proposed extrapolation of the relative density to shorter radii fails. At the fifth layer, nonsplit supports can contribute on the same scale as rational tuples.

This note studies the same projective tests as [`dual-series.md`](dual-series.md), now at prime powers. In the first height range every accepted vector represents a rational point of the curve. Just beyond the square root of the modulus, the new vectors determine **secant lines through two rational points**. Their number, counting each line once, has a leading constant containing the full reciprocal regulator. This is a statement about a particular counting problem. It does not evaluate the ratio to the large-radius density.

## 1. Fixed data and statement

Let $`E/\mathbb Q`$ have positive algebraic rank $`r`$, rational torsion order $`d`$, height $`H`$ equal to the canonical logarithmic $`x`$-height and regulator $`R_E`$ in that metric. Fix $`l\ge4`$ and put $`m=3l`$. Take one everywhere locally soluble torsor $`X_a`$ in each class $`a\in\mathrm{Ш}(E)[l]`$. Choose a rational line bundle $`B_a`$ of degree $`l`$, put $`C_a=B_a^{\otimes2}`$, $`L_a=B_a^{\otimes3}`$, and embed by $`L_a`$. For the trivial class take $`X_0=E`$, $`B_0=\mathcal O(lO)`$. Existence and choice of bases integral outside the bad primes are as in §1 of the dual series note. Use powers of the same good model bundle in these choices.

Take
```math
X=e^t,\quad e_p=\left\lfloor t/\log p\right\rfloor,\quad
         M=\prod_{\substack{p\le X\\p\nmid N_E}}p^{e_p},
                 \qquad\log M\sim X .
```
For a primitive integer vector $`y`$ in the $`m`$ point coordinates of a component, impose
```math
[y\bmod p^{e_p}]\in X_a(\mathbb Z/p^{e_p})
                       \qquad (p\mid M).                         \tag{1}
```
Here and below the curve is taken in its specified embedding. An accepted vector is called external if $`[y]\notin X_a(\mathbb Q)`$. For $`w=w(t)\to\infty`$, $`w=o(t)`$, look at the external vectors of Euclidean length at most
```math
\sqrt M\,e^w.                       \tag{2}
```
For every sufficiently large $`t`$, each such vector lies on a unique secant line of the curve, in the trivial component, with two distinct rational endpoints. Let $`S_l(t,w)`$ count the distinct lines so obtained. Then
```math
\boxed{\displaystyle
            S_l(t,w)\sim\frac{d^2}{2R_E}\,
                \frac{\pi^r}{r!}
                    \left(\frac{4w}{\sqrt{m(m-4)}}\right)^r.}     \tag{3}
```
These assertions use no elliptic RH or leading coefficient hypothesis. All implicit constants may depend on the fixed curves, bundles and bases. The use of prime powers in (1) controls common divisors of the coordinates of a secant. The distinction between counting lines and counting vectors is essential.

## 2. Recovering a degree-two divisor

Suppress $`a`$. View $`y`$ as a functional on $`H^0(L)`$, and consider the matrix
```math
A_y(b,c)=y(bc),\qquad b\in H^0(B),\quad c\in H^0(C).
```
Multiplication of sections is surjective. Indeed choose a base point free pencil in $`H^0(B)`$ over an algebraic closure and use $`H^1(C\otimes B^{-1})=0`$ in the pencil sequence. This reasoning works on every good fiber too. Thus $`A_y\ne0`$ for nonzero $`y`$.

Here is the low-rank fact needed. If $`A_y`$ has rank $`j=1`$ or $`2`$ over a field, let $`W`$ be the left kernel, of dimension $`l-j\ge2`$. Let $`D`$ be its fixed divisor, possibly empty. Its degree is at most $`j`$ by Riemann–Roch, since $`B(-D)`$ admits at least two independent sections. After removing $`D`$, the space is base point free, and over an algebraic closure one can take two sections without a common zero. Multiplying these by $`H^0(C)`$ fills $`H^0(L(-D))`$, since
$`H^1(C\otimes B^{-1}(D))=0`$. The functional annihilates this space, so it factors through the restriction to $`D`$. The matrix rank is then at most $`\deg D`$. Thus $`\deg D=j`$, $`W=H^0(B(-D))`$, and the point lies in the span of $`D`$. This construction descends over the ground field in characteristic zero. In particular rank one means a point on the curve. For rank two the degree-two divisor is unique, since a containing span forces its vanishing space into $`W`$, with equality by dimensions, and the residual linear system is base point free. We include doubled points in this argument.

At a good prime satisfying (1), $`A_y`$ is a rank-one outer product modulo $`p^{e_p}`$, with a unit entry in some position. After invertible operations over $`\mathbb Z_p`$ it has only one row or column possibly nonzero modulo this power. Its two-by-two minors are thus divisible by $`p^{e_p}`$, and its three-by-three minors by $`p^{2e_p}`$. The entries have bounded denominators supported on a fixed set of bad primes. All three-by-three minors vanish for (2), since $`M^{3/2}e^{3w}=o(M^2)`$. An external vector therefore has rank two. The Plücker coordinates of the row and column spaces can be read from nonzero rows or columns of the second compound matrix. After clearing fixed denominators and dividing by $`M`$, they have size $`O(e^{2w})`$. The height of $`W`$ in its Plücker embedding is at most $`2w+O(1)`$, using the equality of the heights of a subspace and its coordinate annihilator.

The associated degree-two divisor has logarithmic height $`O(w+1)`$ in a fixed ample height on $`\operatorname{Sym}^2 X_a`$. To justify the height comparison, the map from that symmetric square to the Grassmannian sending $`D`$ to $`H^0(B(-D))`$ is a morphism by constant rank, and is injective on geometric points by the base point free property. It is finite onto its image by properness and quasi-finiteness. Thus the Plücker pullback is ample. The finite map $`X_a^2\to\operatorname{Sym}^2 X_a`$ also pulls back an ample bundle to an ample bundle. In particular each endpoint has projective logarithmic height $`O(w+1)`$, even over a quadratic field.

## 3. Excluding quadratic points and tangents

Reduce the closure of $`D`$ at a good prime of $`M`$. It is finite flat of length two, by properness and flat closure on a smooth curve. The integral kernel of $`A_y`$ is the saturated lattice of sections vanishing on the closure of $`D`$, since the two agree generically and vanishing is saturated by flatness. It reduces to all of $`H^0(B(-D_p))`$ by base change, using $`\deg B(-D_p)=l-2\ge2`$. Since $`y`$ reduces to an evaluation at a rational point $`P_p`$, all these sections vanish at $`P_p`$. Hence $`P_p`$ lies in the support of $`D_p`$.

Suppose the two geometric endpoints are distinct. Choose a fixed rational coordinate chart for both, and a coordinate separating them, from finitely many choices. For example use a coordinate nonzero at both conjugates and a differing coordinate ratio in the nonsplit case. The two values in the nonsplit case are roots of a quadratic polynomial over $`\mathbb Q`$ with integral primitive coefficients of size $`\exp(O(w+1))`$, by the height bound. For all primes outside an integer of size $`\exp(O(w+1))`$, including the fixed bad primes among the exclusions, the endpoints reduce in that chart and their two coordinate values stay distinct. Indeed one may clear the denominators of **all** the coordinate ratios by the product of the leading coefficients of their primitive minimal polynomials and exclude the nonzero discriminant of the separating polynomial. Add 2 to the excluded prime list.

A nonsquare discriminant gives a nonprincipal primitive quadratic character. By the Chinese remainder theorem choose a positive integer coprime to all exclusions, with character $`-1`$, of size at most the product of the exclusions times the conductor, hence $`\exp(O(w+1))<e^t`$ for large $`t`$. Some prime factor has character $`-1`$. At that good prime the two reductions are conjugate and distinct, contradicting the rational support point just proved. Thus $`D`$ is split.

If $`D=2P`$, $`P`$ is rational. For every good prime in $`M`$, $`y`$ reduces projectively to $`P`$. The wedge of $`y`$ with primitive coordinates of $`P`$ is divisible by $`\prod_{p\mid M}p`$, whose logarithm is $`(1+o(1))\log M`$. Its norm is $`O(\sqrt M\exp(O(w+1)))`$. It must vanish. This contradicts externality. The remaining possibility consists of distinct rational points $`P,Q`$, so the torsor is trivial.

## 4. The minimum on a rational secant

For any two distinct rational points $`P,Q\in E(\mathbb Q)`$, let $`u,v`$ be primitive integer vectors representing them. Put
```math
U=\|u\|,\qquad V=\|v\|,\qquad
        g=\gcd_{i<j}(u_i v_j-u_j v_i)>0,\qquad
        \sin\theta=\frac{\|u\wedge v\|}{UV}.
```
Use the positive gcd and write $`g=g_{\rm good}g_{\rm bad}`$ by prime support according to the reduction of $`E`$. Denote by $`\lambda(P,Q)`$ the shortest length of a primitive external vector on their line passing (1), with value infinity if there is none. Define
```math
q(P,Q)=\tfrac m2\big(H(P)+H(Q)\big)-H(P-Q).
```
For pairs of heights $`H(P)+H(Q)=O(w)`$ we have, uniformly as $`t\to\infty`$,
```math
\boxed{\quad
 q(P,Q)-O(1)\ \le\ 2\log\lambda(P,Q)-\log M\
   \le q(P,Q)+2\log g_{\rm bad}
                     +2\log(1/\sin\theta)+O(1).                 \tag{4}
       \quad}
```
The lower bound does not require a height restriction.

### A divisibility and a height identity

For $`y=A u+D v`$ with rational $`A,D`$ and integer coordinates, $`gA,gD`$ are integers by taking wedges. Suppose $`y`$ passes (1). For each good $`p\mid M`$, put $`s=v_p(g)`$. This is exactly the largest depth of coincidence of the two projective points modulo powers of $`p`$. The same coincidence depth holds for their projective coordinates in the $`B`$ and $`C`$ embeddings because all three are closed immersions on the good model. The two-by-two minors of $`A_y`$ are $`AD`$ times products of the corresponding two-by-two coordinate wedges in the two smaller embeddings, up to local units from the choice of representatives. Indeed $`A_u,A_v`$ are outer products of the evaluation vectors in those embeddings, with unit scalars over $`\mathbb Z_p`$. Each of the two families of wedges has minimum valuation $`s`$, attained independently. Hence $`v_p(AD)+2s\ge e_p`$, and
```math
M\mid (gA)(gD).
```
As both coefficients are nonzero for an external vector, orthogonal projection perpendicular to each endpoint gives
```math
\|y\|^2\ge |AD|\,UV\sin^2\theta
                      \ge M\,UV\sin^2\theta/g^2.                  \tag{5}
```

For the height conversion, the coordinate wedges on $`E\times E`$ after removing the diagonal as fixed divisor have no common zero. Off the diagonal this follows from injectivity, and on it from the immersion property. Thus the primitive wedge height is the height of
$`\operatorname{pr}_1^*L\otimes\operatorname{pr}_2^*L(-\Delta)`$ up to a bounded error. The diagonal is the pullback of $`O`$ by subtraction. By functoriality and the bounded height comparison for $`O`$,
```math
\log(UV\sin\theta/g)
                =\log U+\log V-\tfrac12 H(P-Q)+O(1).
```
In particular
```math
2\log(g/\sin\theta)=H(P-Q)+O(1),\qquad
       \log U+\log V=\tfrac m2(H(P)+H(Q))+O(1).                  \tag{6}
```
Equations (5)–(6) prove the lower bound. Since $`m>4`$, the form $`q`$ is positive definite on the two free point coordinates. Thus every pair counted in (2) has $`H(P)+H(Q)=O(w)`$.

### Constructing a short vector

For this last height range, $`2\log g=O(w+1)=o(t)`$. At every good prime dividing $`g`$ the power $`p^{e_p}`$ has $`e_p>2v_p(g)`$ for large $`t`$, since $`(2v_p(g)+1)\log p\le3\log g`$. All such primes divide $`M`$. Therefore
```math
K=M/g_{\rm good}^2
```
is integral with exactly the same prime support as $`M`$. We can factor $`K=A D`$ with positive coprime integers $`A,D`$ such that $`AU/(DV)`$ stays between fixed positive constants. Here the whole adjusted power of each prime is used on just one side.

For a proof of the balancing, reserve $`\lceil t^2\rceil`$ disjoint pairs of primes, one member in $`[X/4,X/3]`$, the other in $`[2X/3,X]`$, possible by the prime number theorem. They have exponent one and none divides $`g`$. Allocate the smaller member of each pair to $`A`$ initially and the larger to $`D`$. Switching each pair increases $`\log A`$ by a number in $`[\log2,\log4]`$. The target is $`(\log K+\log(V/U))/2`$. The reserved total has size $`O(t^3)=o(\log K)`$ in logarithms, and $`\log(V/U)=O(w+1)`$. Fill the remaining unreserved prime powers into $`A`$ in order until the next would overshoot, leaving a gap at most $`t`$. Give the unused powers to $`D`$. Switch the reserved pairs up to a bounded error, since the total possible increase exceeds $`t`$ and each step is bounded.

Take $`y=A u+D v`$. For any $`p\mid M`$, exactly one coefficient is a unit and the other is divisible by $`p^{e_p-2s}`$ with $`s=v_p(g)`$. Thus $`y`$ is primitive at $`p`$. If $`s=0`$, (1) is immediate. For $`s>0`$, normalize $`u,v`$ in a common affine chart with unit denominator. Their affine coordinates $`x,x'`$ agree modulo $`p^s`$, and $`y`$ in the same chart has coordinates $`x+\gamma(x'-x)`$ after possibly reversing the endpoints, with $`v_p(\gamma)\ge e_p-2s`$. For any integral polynomial equation $`f`$ of the embedded curve, the value
```math
f(x+\gamma(x'-x))-(1-\gamma)f(x)-\gamma f(x')
```
lies in $`\gamma(\gamma-1)p^{2s}\mathbb Z_p`$, by expanding in powers of $`x'-x`$. Hence (1) holds on the whole prime power. Divide out any remaining content at primes away from $`M`$. The resulting vector is external because both coefficients are nonzero and the embedded line meets the curve only at the two endpoints, by independence of every length-three subscheme. Its squared length is at most $`O(KUV)`$ by the balancing. Apply (6) to obtain the upper bound in (4).

## 5. Counting the lines

Let $`P,Q`$ range over pairs with $`H(P)+H(Q)\le Cw`$ for any fixed $`C`$, excluding $`P=Q`$. For every fixed $`\epsilon>0`$,
```math
\#\{(P,Q):\log g_{\rm bad}
                 +\log(1/\sin\theta)>\epsilon w\}=o(w^r).         \tag{7}
```
Here is a direct argument avoiding any effective approximation theorem. A large term at any of the finitely many involved places forces $`P-Q`$ into an arbitrarily small neighborhood of $`O`$ in $`E(\mathbb Q_v)`$. At infinity this follows by compactness and injectivity of the embedding. At bad primes it follows in exactly the same way from the small projective distance of two primitive vectors with wedges divisible by a high power of $`p`$. No smooth reduction at the bad prime is used here.

Choose a point $`P_0\in E(\mathbb Q)`$ of infinite order. Its first $`J`$ multiples remain distinct in every $`E(\mathbb Q_v)`$. For each of these places choose a neighborhood $`U_v`$ of the identity so small that the translates by those $`J`$ points are disjoint. The set of pairs with $`P-Q\in U_v`$ in the height range then has $`J`$ disjoint translates under $`P\mapsto P+jP_0`$ in the enlarged range $`H(P)+H(Q)\le (C+1)w`$, for sufficiently large $`w`$ depending on $`J`$. The enlarged range has $`O_{C,E}(w^r)`$ pairs by lattice counting. Let $`J`$ tend to infinity after $`w`$. This proves (7).

Consequently the ordered pairs giving a secant satisfying (2) are bounded above by all pairs with $`q(P,Q)\le2w+O(1)`$, and below by those with $`q(P,Q)\le (2-\epsilon)w`$ apart from $`o(w^r)`$ pairs. This uses (4) and (7) with a suitably smaller $`\epsilon`$ in (7). The diagonal contains $`O(w^{r/2})`$ pairs, negligible by positive rank. In an orthonormal basis of the free height space the two-by-two matrix of $`q`$ in each direction is
```math
\begin{pmatrix}(m-2)/2&1\\1&(m-2)/2\end{pmatrix},
                 \qquad \det=m(m-4)/4 .
```
The two-copy free point lattice has covolume $`R_E`$ and the torsion multiplicity is $`d^2`$. Ordinary ellipsoid counting in dimension $`2r`$ gives (3) after sending $`\epsilon`$ to zero and dividing by two for the two orders. The secant is unique, so this last division has no hidden multiplicity.

## 6. The same congruences in the large ball

For this fixed modulus write $`\mathcal N_t(Y)`$ for the number of primitive vectors up to sign and length $`Y`$ satisfying (1) over all the components. Holding $`t`$ fixed, elementary residue counting gives
```math
\lim_{Y\to\infty}\frac{2\zeta(m)}{v_m Y^m}\mathcal N_t(Y)
      = |\mathrm{Ш}(E)[l]|
         \prod_{p\mid M}
          \frac{\varphi(p^{e_p})p^{e_p-1}n_p}
               {p^{me_p}(1-p^{-m})},                            \tag{8}
```
with $`v_m`$ the Euclidean unit ball volume and $`\varphi`$ Euler's totient. In fact each good point lifts in $`p^{e_p-1}`$ ways and each projective lift has $`\varphi(p^{e_p})`$ primitive representatives. The density at primes away from $`M`$ comes from ordinary primitive vector counting. The product in (8) can equivalently be multiplied by
```math
b_0\prod_{p\mid M}
                  \frac{p^{me_p}(1-p^{-m})}
                       {p\,\varphi(p^{e_p}) p^{e_p-1}},
\quad b_0=\Omega_E\prod_{p\mid N_E}c_p(1-a_p/p)
```
to obtain $`U_l(t)=|\mathrm{Ш}(E)[l]| b_0\prod_{p\mid M}n_p/p`$.
The same normalized expression is obtained with relative error $`o(1)`$ by taking $`Y=M^2`$ in (8). In the count for any allowed primitive residue vector modulo $`M`$, Möbius inversion away from $`M`$ and the cube bound in §2 of [`dual-series.md`](dual-series.md) cost $`O_m((Y/M)^{m-1}+Y)`$ against a main term $`\gg_m (Y/M)^m`$.

There is also a rank-free way to use (3). For $`\alpha=1/3,2/3`$, at each $`t`$ keep only the lines detected up to $`\sqrt M\exp(t^{3/4})`$, taking the shortest accepted external vector length $`\lambda`$ on each line. Define
```math
W_\alpha(t)=2\sum_{\rm lines}
         \exp\left(-\frac{2\pi(2\log\lambda-\log M)}
                          {\sqrt{m(m-4)}\,e^\gamma t^\alpha}\right),
              \qquad
     W(t)=\frac{W_{2/3}(t)^2}{W_{1/3}(t)} .
```
Then
```math
W_\alpha(t)\sim
                   \frac{d^2(e^\gamma t^\alpha)^r}{R_E},\qquad
                W(t)\sim\frac{d^2(e^\gamma t)^r}{R_E}.           \tag{9}
```
For the proof use (3) at $`w=x t^\alpha/2`$ for each fixed $`x>0`$ and integrate the cumulative count against the exponential density. The count up to $`2\log\lambda-\log M\le u`$ within the imposed cutoff is $`O_E((1+\max(u,0))^r)`$ by the lower bound in (4). Negative arguments are bounded below and account for at most $`O_E(1)`$ lines. This supplies domination and the gamma integral cancels $`r!`$. Both the imposed cutoff and the two exponents are independent of rank.

Under the analytic smoothed prime-product and rank inputs used in [`dual-series.md`](dual-series.md), for a smooth probability density $`\phi`$ supported in $`(1,2)`$,
```math
\lim_{T\to\infty}\int_1^2\phi(v)
               \log\left(\frac{U_l(Tv)}{\sqrt2\,W(Tv)}\right)dv
        =\log\!\left(
           \frac{|\mathrm{Ш}(E)[l]|\,\Omega_E R_E\prod_{p\mid N_E} c_p}
                       {d^2 C_E}\right).                         \tag{10}
```
Thus two counts in the same congruences suffice. One uses a large ball, and the other uses the **first external vectors**, recorded once per line. In particular (9) uses no separate sum over the rational point lattice. Its proof does use the classification by pairs of rational points.

With finite Sha the target is that (10) tends to zero along factorial $`l`$. The volume law in (8) applies well above the modulus and provides no estimate near its square root. Conversely the secant classification uses divisibility of minors at that smaller radius. It cannot be extrapolated to the radius in (8) by the same argument.
