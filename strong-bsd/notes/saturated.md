# Two radii for the gcd of a fixed system of quadrics

> [Review of the constants](constants-audit.md). The normalized count need not be monotone in the radius. The short-radius estimate remains conditional.

Research note. The small-radius estimate below counts **individual primitive vectors up to sign**. Both estimates impose the same exact integer equality, including at primes of bad reduction. The comparison in §6 remains open.

## 1. The integer problem

Fix an elliptic curve $`E/\mathbb Q`$ of positive algebraic rank $`r`$, rational torsion order $`d`$, regulator $`R_E`$ in the canonical logarithmic $`x`$-height $`H=2\widehat h`$, and minimal differential $`\omega`$. Write $`\Omega_E=\int_{E(\mathbb R)}|\omega|`$, $`c_p=[E(\mathbb Q_p):E_0(\mathbb Q_p)]`$, and $`n_p`$ for the number of smooth points of the minimal Weierstrass special fiber over $`\mathbb F_p`$. Thus $`n_p=p+1-a_p`$ at good primes and $`p-a_p`$ at bad primes.

Fix $`k\ge1`$. Take one genus-one curve $`X_a`$ representing each class $`a\in\mathrm{Ш}(E)[k]`$, and write $`h_k`$ for their number. This is finite by descent. Choose a rational line bundle $`B'_a`$ of degree $`k`$. Indeed $`\operatorname{Pic}^k(X_a)`$ has trivial torsor class, and the obstruction to a rational Picard point being a line bundle vanishes locally by the local points, hence globally by Brauer reciprocity. Choose $`B'_0=\mathcal O(kO)`$. Fix $`l\ge4`$ divisible by $`k`$ with $`l/k`$ a multiple of every $`c_p`$, and put
```math
B=(B'_a)^{\otimes l/k},\quad C=B^{\otimes2},
              \quad L=B^{\otimes3},\quad m=3l.
```
The notation for the three bundles suppresses the component. Use the integral bases of §2. For $`y\in H^0(L)^*`$ put
```math
A_y(b,c)=y(bc),\qquad b\in H^0(B),\quad c\in H^0(C).
```
For integral $`y`$ let $`\mathcal Q_a(y)`$ be the nonnegative gcd of all two-by-two minors of this $`l`$-by-$`2l`$ matrix, zero when all vanish.

With $`t\to\infty`$, use
```math
X=e^t,\qquad e_p=\lfloor t/\log p\rfloor,\qquad
      M=\operatorname{lcm}(1,\ldots,\lfloor X\rfloor)
           =\prod_{p\le X}p^{e_p},\qquad J=\pi(X).
```
Thus $`\log M\sim X`$. Count by the rule
```math
N_t(Y)=\#\{(a,\{\pm y\}):\,y\in\mathbb Z^m\ \text{primitive},
                    \quad 0<\|y\|\le Y,\quad \mathcal Q_a(y)=M\}.
```
The norm is Euclidean. Put $`v_m=\pi^{m/2}/\Gamma(1+m/2)`$. For $`w\to\infty,\ w=o(t)`$, the two estimates are
```math
\boxed{\displaystyle
   N_t(\sqrt M e^w)\sim
       \frac{8w\,2^J}{(r+1)\sqrt{2\pi Xt}}\,
       \frac{d^2}{2R_E}\frac{\pi^r}{r!}
                     \left(\frac{4w}{\sqrt{m(m-4)}}\right)^r .}     \tag{1}
```
```math
\boxed{\displaystyle
   N_t(M^3)\sim\frac{v_m}{2}M^{3m-(m-2)}h_k
        \prod_{p\le X}(1-p^{-1})(1-p^{-(m-2)})c_p\,\frac{n_p}{p}.} \tag{2}
```
The factors $`c_p n_p/p`$ are inside the product. All constants here may depend on the fixed data, including $`k,l`$. Neither estimate invokes the analytic rank or leading coefficient.

## 2. Integral models and the rank-one test

At each prime choose a local point and identify $`X_a`$ with $`E`$ over $`\mathbb Q_p`$. Use the whole minimal integral Weierstrass cubic $`\mathcal W/\mathbb Z_p`$, including its singularities. In the identification, write $`B'_a`$ as the class of $`(k-1)O+[T']`$. Then $`B`$ has class $`(l-1)O+[T]`$, where $`T=[l/k]T'`$ lies in $`E_0(\mathbb Q_p)`$. The two sections $`O,T`$ pass through the smooth locus, so the indicated divisor is Cartier and gives an extension of $`B`$. Extend $`C,L`$ by the same powers. Use compatible isomorphisms on the generic fiber.

These choices can agree with fixed spreads outside finitely many primes. Indeed the torsor and bundle spread out smoothly and properly there, an integral section exists by properness and local solubility, and translation identifies the smooth torsor with the good model. Two extensions of an isomorphic generic bundle differ by a vertical divisor, a multiple of the whole fiber, so one may choose the generic isomorphism to match the lattices. For each space of sections intersect the local lattices inside the rational space. This gives a free integral lattice with the prescribed completions. Choose bases of these lattices and the dual basis for $`y`$. In particular multiplication is integral.

Here are details of the projective test even at the bad primes. Each geometric fiber of the cubic is integral Gorenstein of arithmetic genus one with trivial dualizing sheaf. Every line bundle of degree at least three embeds it. Indeed the obstruction to separating a length-two subscheme $`Z`$ is dual to the space of maps from the degree-positive torsion-free rank-one sheaf $`B\mathcal I_Z`$ to the structure sheaf. A nonzero such map would be injective with finite cokernel, impossible by degrees. The same reasoning handles base points and the powers of $`B`$.

On a geometric fiber, take a general hyperplane divisor of $`B`$ consisting of $`l`$ distinct smooth points. In trivializations there the restriction of $`H^0(B)`$ is a hyperplane in the space of $`l`$ values with every coefficient of its equation nonzero, since restriction to any $`l-1`$ points is surjective by degree one and duality. Products of two vectors in this hyperplane span all $`l`$ coordinates. For each index take vectors supported on two different pairs intersecting just at that index, with nonzero entries there. The kernel of restriction of $`H^0(C)`$ is the product of the cutting section and $`H^0(B)`$. Thus $`\operatorname{Sym}^2 H^0(B)\to H^0(C)`$ is onto. Multiplication in degrees $`j\ge3`$ follows by taking a base point free pencil and using $`H^1(B^{j-2})=0`$. The ideal sheaf of the $`B`$-embedding is 3-regular, by surjectivity in degree two and $`H^1(B)=0`$, with higher vanishings automatic. Consequently the cubic relations cut out the embedded curve as a scheme.

Positive powers have section spaces commuting with base change by the same vanishing. The relative morphisms are closed immersions by the fiber criterion for relative very ampleness, and multiplication is surjective over $`\mathbb Z_p`$ by Nakayama. Kernels of the multiplication maps commute with base change. Thus the cubic relations over $`\mathbb Z_p`$ generate the ideal sheaf after twisting by three, by the fiber statement and Nakayama applied to the cokernel of evaluation.

For a vector primitive at $`p`$, and every $`e\ge1`$, we obtain
```math
p^e\mid\mathcal Q_a(y)
        \quad\Longleftrightarrow\quad
      [y]\in\mathcal W(\mathbb Z/p^e)\quad\text{in the }L\text{-embedding}.  \tag{3}
```
Indeed pull the second argument of $`A_y`$ back along multiplication of two sections of $`B`$. The resulting symmetric trilinear form is primitive and its first flattening has vanishing two-by-two minors modulo $`p^e`$ exactly when $`A_y`$ does. Over this local ring a unit entry lets us write the flattened array as $`u_i D_{jh}`$, with some $`u_s=1`$. Symmetry then gives $`D_{jh}=u_j D_{sh}=u_j u_h D_{ss}`$, with $`D_{ss}`$ a unit by primitivity. The pure tensor annihilates the entire kernel of cubic multiplication exactly when the projective point $`[u]`$ satisfies the cubic relations. Its image is $`[y]`$ by surjectivity. Conversely an evaluation makes the matrix an outer product. This argument uses trilinear forms directly and works also in characteristics two and three.

## 3. Exact parametrization near the square root

In the range of (1), all the three-by-three minors are divisible by $`M^2`$. Indeed over $`\mathbb Z_p`$, pivoting at a unit entry leaves the complementary block divisible by $`p^{e_p}`$. The minors have size $`O(M^{3/2} e^{3w})=o(M^2)`$, so vanish. The gcd equality forces rank exactly two.

The argument of §§2–3 of [`secants.md`](secants.md) now applies with the **full** $`M`$. To spell out the dependence on the primes, the kernel of $`A_y`$ gives a unique length-two divisor with span containing $`[y]`$, by removing its fixed divisor and applying the pencil sequence. Since the second minors divided by $`M`$ have size $`O(e^{2w})`$, the Plücker height is at most $`2w+O(1)`$. The endpoint heights are $`O(w+1)`$ by finiteness of the kernel morphism. At each good prime up to $`X`$, (3) forces rational support in the reduction of the divisor by base change for its vanishing space. Two nonsplit conjugates would give an inert good prime outside all coordinate exceptions of size $`\exp(O(w+1))<X`$, by the quadratic-character construction in that note. For a double point the wedge of $`y`$ and its primitive endpoint would be divisible by the product of the good primes up to $`X`$, of logarithm $`\sim X`$, whereas its length is $`O(\sqrt M e^{O(w+1)})`$. Vanishing of that wedge contradicts rank two. Thus only the trivial torsor occurs, with distinct rational endpoints. These deductions are uniform also for $`0\le w\le t^{3/4}`$.

For each unordered pair of distinct rational points $`P,Q`$ fix an order and primitive representatives $`u,v`$ once. Put
```math
U=\|u\|,\quad V=\|v\|,\quad g=\gcd(u\wedge v)>0,\quad
      \cos\theta=\langle u,v\rangle/(UV),\quad 0<\theta<\pi .
```
For $`y=\alpha u+\beta v`$ integral, with $`\alpha,\beta\in\mathbb Q^\times`$, we have the exact identity
```math
\mathcal Q_0(y)=|\alpha\beta|g^2.       \tag{4}
```
At each prime, the two integral sections of the proper Weierstrass model corresponding to $`P,Q`$ agree modulo $`p^s`$ precisely when their primitive coordinates agree projectively to that precision, in **each** of $`B,C,L`$. This follows from the closed immersions of §2, even when they meet at a singular point. Thus the minimum valuation of a coordinate wedge equals $`v_p(g)`$ in all three embeddings. The matrices $`A_u,A_v`$ are products of primitive column and row vectors of evaluations in $`B,C`$, up to units, by taking generators of the corresponding line bundle fibers. The second compound of their linear combination is $`\alpha\beta`$ times the outer product of the two wedges up to a unit. Taking the minimum valuation proves (4) at every prime.

The height identities from §4 of the secants note give
```math
2\log(g/\sin\theta)=H(P-Q)+O(1),\qquad
 \log U+\log V=\tfrac m2(H(P)+H(Q))+O(1).
```
Indeed removing the diagonal from the coordinate wedges gives a base point free system on $`E^2`$, and the diagonal is the pullback of $`O`$ under subtraction. All pairs under consideration have $`H(P)+H(Q)=O(1+w)`$, so $`\log g=O(1+w)=o(t)`$. Every prime of $`g`$ has $`(2v_p(g)+1)\log p\le3\log g<t`$. Hence $`K=M/g^2`$ is integral with the same prime support as $`M`$.

By (4), $`|\alpha\beta|=K`$. If either coefficient had a negative valuation, the other would have exactly the same valuation by integrality of $`y`$ and primitivity of $`u,v`$. That contradicts integrality of their product. The coefficients are coprime because $`y`$ is primitive. Conversely, for every ordered allocation $`AD=K`$ with $`A,D>0`$ coprime integers, both vectors
```math
A u\pm D v                         \tag{5}
```
are primitive. At every prime of $`M`$ exactly one coefficient is a unit, and at other primes the endpoint reductions are independent. Equation (4) gives gcd exactly $`M`$. There are two distinct classes up to overall sign per allocation, and the uniqueness of the secant prevents duplicates between pairs. This parametrization applies to all pairs of the stated height size, subject to checking the length of (5).

## 4. Summing over vectors

Set
```math
q=\tfrac m2(H(P)+H(Q))-H(P-Q),\qquad \Delta=\log(AU/(DV)).
```
The exact norm formula and useful bounds are
```math
\frac{\|y\|^2}{M}=\frac{UV}{g^2}\big(2\cosh\Delta\pm 2\cos\theta\big),
 \qquad
 q+|\Delta|-O(1)\le\log\frac{\|y\|^2}{M}
             \le q+|\Delta|+2\log\csc\theta+O(1).                \tag{6}
```
The lower bound follows by projecting perpendicular to each endpoint and taking the greater bound. For $`q\le 2w+O(1)`$ only $`o(w^r)`$ pairs have $`2\log\csc\theta>\epsilon w`$, for every fixed $`\epsilon>0`$. Indeed $`q`$ is positive definite on the free coordinates, and the disjoint translates argument at the real place in §5 of the secants note applies. The unordered distinct pairs up to this quadratic bound have count
```math
S(w)=\#\{q\le 2w\}\sim
     \frac{d^2}{2R_E}\frac{\pi^r}{r!}
                 \left(\frac{4w}{\sqrt{m(m-4)}}\right)^r ,
```
by the determinant $`m(m-4)/4`$ in each of the $`r`$ directions. In particular $`\sum(2w-q)_+=2\int_0^w S(u)\,du\sim 2w S(w)/(r+1)`$.

For $`\Delta`$ in an interval $`I\subset[-Cw,Cw]`$, [`allocations.md`](allocations.md), (2), gives the count of ordered allocations
```math
\frac{2^J}{\sqrt{2\pi Xt}}\big(|I|+o(w)\big)
```
uniformly in these pairs and intervals. Here the shift $`\log(U/V)=O(1+w)`$ and the adjusted prime powers of $`K`$ satisfy its hypotheses. The same estimate gives an upper bound $`O(2^J(1+|I|)/\sqrt{Xt})`$ for bounded or growing intervals. By (6) the upper interval has radius $`2w-q+O(1)`$, taken empty for negative radius, and the lower interval for all but $`o(w^r)`$ pairs has radius $`2w-q-\epsilon w-O(1)`$. Both signs are included in the lower count. The exceptional pairs contribute $`o(2^J w^{r+1}/\sqrt{Xt})`$ to the upper estimate. Sending $`\epsilon`$ to zero gives
```math
N_t(\sqrt M e^w)\sim
          \frac{4\cdot 2^J}{\sqrt{2\pi Xt}}\sum(2w-q)_+ ,
```
which is (1).

## 5. The volume estimate, even below the modulus

In fact (2) extends to $`M^{1-\delta}\le Y\le M^3`$, with $`M^{3m}`$ replaced by $`Y^m`$, for every fixed
```math
0<\delta<\frac{l-3}{m(l-1)-2l}.
                                                                  \tag{7}
```
We give details, since the exact gcd involves primes much larger than $`X`$.

### Local calculation

By (3) the density among all integral vectors of being primitive at $`p`$ with valuation of the gcd at least $`e\ge1`$ is
```math
(1-p^{-1})\,p^{-(m-2)e}\,
            \frac{\#\mathcal W(\mathbb Z/p^e)}{p^e}.              \tag{8}
```
There are $`\varphi(p^e)`$ representatives of each projective point. At good primes the last quotient is $`n_p/p`$ by smooth lifting. At each fixed bad prime, for sufficiently large $`e`$, it equals
```math
\int_{E(\mathbb Q_p)}|\omega|_p
                           =c_p\,n_p/p .                          \tag{9}
```

To see eventual equality, partition primitive projective representatives of the plane cubic by their first unit coordinate, scaling that coordinate to one. Each affine domain is compact open in $`\mathbb Z_p^2`$. For its equation $`F=0`$, its contribution to the quotient in (8) is $`p^e`$ times the Haar area of $`F\in p^e\mathbb Z_p`$, with $`\mathbb Z_p`$ of measure one. At every actual zero at least one partial derivative is nonzero over $`\mathbb Q_p`$. The inverse function theorem gives charts with one free coordinate $`z`$ and the other coordinate $`F`$, with area factor the reciprocal absolute value of the corresponding partial derivative, locally constant. One can take a finite disjoint such subdivision near the zeros by compact openness, further subdividing the images into products of balls. On the compact remainder the valuation of $`F`$ is bounded. Each box meeting $`F=0`$ contributes exactly the integral of the absolute value of the residue differential $`dz/F_{\rm other}`$ there once $`e`$ is large. By the homogeneous cubic change of affine chart this is the same differential up to sign on each chart, namely the minimal differential $`dx/(2y+a_1x+a_3)`$ on the usual affine chart. This retains the Jacobian factor even near a singular reduction. Finally the smooth residue disks in $`E_0(\mathbb Q_p)`$ have measure $`1/p`$ each by the minimal differential in a smooth parameter. Translation gives (9).

Thus for all large $`t`$ the base conditions (primitive at $`p\mid M`$ with valuation at least $`e_p`$) have density
```math
\rho=M^{-(m-2)}\prod_{p\le X}(1-p^{-1})c_p n_p/p
                           =M^{-(m-2)+o(1)}
```
by the Hasse bounds. At each $`p\mid M`$ increasing $`e_p`$ by one costs exactly the relative factor $`p^{-(m-2)}`$.

### A uniform Fourier bound

Take a fixed nonnegative smooth function $`f`$ of compact support on $`\mathbb R^m`$ and count with weight $`f(y/Y)`$, for now without dividing by two. For CRT conditions $`\mathcal R\bmod q`$, the zero frequency in Poisson summation is
```math
Y^m\left(\int f\right)\#\mathcal R/q^m .
```
The following choices give total nonzero-frequency error
```math
O_f(q\, M^{o(1)}).                     \tag{10}
```
Use the base conditions modulo $`M`$, optionally increasing the exponent by one at a fixed finite set of primes or at a single arbitrary prime of $`M`$, taking $`q`$ the resulting modulus. Alternatively take $`q=Mp`$ for one prime $`p>X`$, $`p\le M^{O(1)}`$, and at $`p`$ require all second minors to vanish modulo $`p`$, allowing the zero vector.

For the proof take a frequency $`h\in\mathbb Z^m\setminus\{0\}`$. At a good prime with exponent one and $`h\not\equiv0`$, the complete exponential sum on primitive vectors on the cone is $`p`$ times the number of curve points in the hyperplane of $`h`$, minus $`n_p`$. The hyperplane cuts degree $`m`$, hence this is $`O_m(p)`$. Including zero changes it by one. For $`h\equiv0`$ the bound is $`O_m(p^2)`$. The CRT unit twists do not affect these bounds. The product of all prime powers in $`M`$ with exponent at least two is $`\exp(O(\sqrt X\,t))=M^{o(1)}`$. All fixed primes and one extra raised prime of $`M`$ also cost only $`M^{o(1)}`$, even with a trivial bound. Since $`O_m(1)^{\pi(X)}=M^{o(1)}`$, the total transform is at most
```math
q M^{o(1)}\gcd(q,h_1,\ldots,h_m).
```
For $`B>m`$, the sum of this gcd times $`(1+Y\|h\|/q)^{-B}`$ over nonzero $`h`$ is
```math
\ll_B \sum_{d\mid q}d\,(q/(dY))^m
                \ll_m (q/Y)^m ,
```
by summing over nonzero vectors in $`d\mathbb Z^m`$. Multiplication by $`(Y/q)^m`$ in Poisson proves (10). One may also impose an arbitrary condition at a single prime $`X<p\le2X`$ at a cost of $`M^{o(1)}`$ in (10), by the trivial bound there.

### Removing every excess factor

For a fixed cutoff $`Z`$, impose exact valuation at all $`p\le Z`$ by finite inclusion-exclusion. The resulting main term is $`Y^m\rho\int f`$ times $`\prod_{p\le Z}(1-p^{-(m-2)})`$. By (8)–(10) the union of excess valuations at $`Z<p\le X`$ costs at most
```math
O_f\left(Y^m\rho\sum_{p>Z}p^{-(m-2)}+M^{1+o(1)}\right).
```
Here and below (7) ensures $`Y^m\rho\ge M^{2-m\delta+o(1)}`$ with $`2-m\delta>1`$.

There is a fixed nonzero $`l`$-by-$`l`$ minor polynomial $`F_0(y)`$ on each component. Over an algebraic closure take $`l`$ distinct points imposing independent conditions on $`B`$, by successively avoiding the common zeros of the remaining sections. They also impose independent conditions on $`C`$ by degree. A sum of nonzero evaluations at these points in $`L`$ gives rank $`l`$. The set $`F_0(y)=0`$ contributes $`o_f(Y^m\rho)`$. Impose just $`F_0(y)=0\bmod p_0`$ for a prime $`X<p_0\le2X`$. Its density is $`O_l(1/p_0)`$ for large $`X`$ by the polynomial zero bound, and (10) with an arbitrary extra local condition applies.

On the remaining vectors, if $`p>X`$ divides the gcd then
```math
(Mp)^{l-1}\mid F_0(y),\qquad
             p\le P_* = C_f\,Y^{l/(l-1)}/M .                    \tag{11}
```
At primes of $`M`$ this follows by pivoting at a unit. At the extra prime it follows from rank at most one modulo $`p`$, even at the zero vector. The bound follows from the degree and the support of $`f`$. This is the reason to use the higher minors as well as the defining quadrics. By (10) and the $`O_m(p^2)`$ residue bound, summing the extra-prime tests up to (11) costs at most
```math
O_f\left(Y^m\rho\sum_{p>X}p^{2-m}
                         + M^{1+o(1)}P_*^2\right)=o_f(Y^m\rho).
```
Indeed the ratio of the last error to $`Y^m\rho`$ is bounded by
$`M^{m-3+o(1)}Y^{2l/(l-1)-m}`$, which tends to zero by (7). This excludes nonprimitive vectors away from $`M`$ too.

Send $`Z\to\infty`$, use the convergence of the product, and squeeze the ball by fixed smooth minorants and majorants with integrals approaching $`v_m`$. Summing over the $`h_k`$ components and dividing by two proves (2) and its stated extension. In particular for this problem equidistribution starts at least a fixed power below the modulus. The proof still leaves a large range above the square root.

## 6. The missing comparison

Here is one precise formulation using just the counts, normalizing constants and the period. For $`x\ge0`$, set
```math
D_t(x)=\frac{\sqrt{2\pi Xt}}{4\cdot 2^J}\,
                         N_t(\sqrt M e^{x/2}).
```
For $`\alpha=1/3,2/3`$, write
```math
\lambda_\alpha=\frac{2\pi}{\sqrt{m(m-4)}e^\gamma t^\alpha},
  \qquad W_\alpha(t)=2\lambda_\alpha^2
        \int_0^{t^{3/4}} e^{-\lambda_\alpha x}D_t(x)\,dx,\qquad
  W(t)=W_{2/3}(t)^2/W_{1/3}(t)
```
with $`\gamma`$ Euler's constant. By (1), whenever $`x\to\infty`$, $`x=o(t)`$,
```math
D_t(x)\sim \frac{d^2}{2R_E}\frac{\pi^r}{(r+1)!}
                \left(\frac{2}{\sqrt{m(m-4)}}\right)^r x^{r+1}.
```
On the integration range (6), lattice counting and the uniform upper bound of §4 give $`D_t(x)\ll(1+x)^{r+1}`$, including bounded $`x`$. One can also bound the bounded range by monotonicity using any sufficiently large fixed $`x`$ and the allocation bound. Changing variable to $`\lambda_\alpha x`$, dominated convergence gives
```math
W_\alpha(t)\sim d^2(e^\gamma t^\alpha)^r/R_E,
             \qquad W(t)\sim d^2(e^\gamma t)^r/R_E.              \tag{12}
```
Fix $`Y`$ as a function of $`t`$ anywhere in §5's range and set
```math
U_k(t)=\frac{2\Omega_E M^{m-2} N_t(Y)}{v_m Y^m}
                \prod_{p\le X}\frac1{(1-p^{-1})(1-p^{-(m-2)})}
       \sim h_k\Omega_E\prod_{p\le X}\frac{c_p n_p}{p}.            \tag{13}
```
Assume the smoothed prime-product input proved conditionally in §2 of [`twists.md`](twists.md) and analytic rank equality. With $`C_E=L^{(r)}(E,1)/r!`$ and a smooth probability density $`\phi`$ compactly supported in $`(1,2)`$, (12)–(13) yield
```math
\boxed{\displaystyle
    \lim_{T\to\infty}\int_1^2\phi(v)
      \log\frac{U_k(Tv)}{\sqrt2\,W(Tv)}\,dv
       =\log\frac{h_k\Omega_E R_E\prod_p c_p}{d^2 C_E}.}           \tag{14}
```
Indeed $`n_p/p=L_p(E,1)^{-1}`$ at every prime. The extra factor $`\sqrt2`$ comes from prime squares when switching the analytic cutoff from prime powers to primes.

With finite Sha, strong BSD is precisely that the left side of (14) tends to zero as $`k`$ runs through factorials, in this order of limits. Neither the choice of the two radii nor the weights in (12) use the rank. The two counts are of the same vectors with the same gcd constraint. The estimates prove no equality between their normalized limits. In particular even an extension of the volume estimate to a shorter range would need a separate argument relating its constant to the small-radius constant.

## 7. Finite checks and the stronger volume estimate

I compiled [`saturated-check.cc`](../checks/saturated-check.cc) with C++20 and assertions enabled. For the cubic $`y^2=x^3-25x`$ and pole orders through 4, 8 and 12, I tested 12 rational endpoints and all 66 pairs. Of these 21 pairs coincide projectively at 2 and 36 at 5. All 5,332 gcd tests passed, including 5,134 signed allocations from (5) for the least common multiples through 18 and 128. The latter modulus uses sampled allocations. The code independently lifts the primitive vectors satisfying the matrix test through $`2^4`$ and $`3^2`$ and compares the counts with the plane cubic. The observed plane counts are

| Prime | Counts at successive exponents starting at 1 |
|---|---|
| 2 | 3, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192 |
| 3 | 4, 12, 36, 108, 324, 972 |
| 5 | 6, 50, 250, 2500, 12500, 62500 |
| 7 | 8, 56, 392, 2744, 19208 |

In particular counting just smooth special-fiber lifts would miss the additional mass at 2 and 5. These checks do not test (14). A separate proof in [`reduced-bases.md`](reduced-bases.md) extends the volume estimate to $`Y\ge M^{1-1/m}\exp(\kappa J)`$ up to $`M^3`$, for fixed $`\kappa>(\log m)/m`$.
