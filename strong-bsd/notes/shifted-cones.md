# Cancellation for the finite projective tests

Supplement to [`saturated.md`](saturated.md). Use its curves, bases, notation and local calculation. The additional point-counting input here is the Lang–Weil theorem for geometrically irreducible varieties over finite fields, with constants bounded in terms of the ambient dimension and degrees. We verify the required geometric irreducibility below.

## 1. One test at both radii

Let $`N_t^{\rm fin}(Y)`$ count pairs $`(a,\{\pm y\})`$ as in that note, with $`0<\|y\|\le Y`$, imposing only
```math
y\not\equiv0\bmod p,\qquad v_p(\mathcal Q_a(y))=e_p
                           \quad(p\le X).
```
There is no condition at the other primes. For $`Y=\sqrt M e^w`$, $`w=o(t)`$, these tests imply the full gcd and primitivity conditions for large $`t`$. Indeed $`0<\mathcal Q_a(y)/M\ll e^{2w}=o(X)`$, and this integer has no prime divisor $`\le X`$. Primitivity outside $`M`$ follows since all the minors are quadratic. Thus the small-radius estimate (1) of [`saturated.md`](saturated.md) applies unchanged when $`w\to\infty`$.

Define the constants
```math
\alpha=\frac1{10m(m+1)},\qquad k_0=m+1,\qquad
         \xi=\frac{\alpha}{2^{k_0+1}},\qquad
         \delta=\frac{\xi}{2m}.
```
Then uniformly for $`Y\ge M^{1-1/m-\delta}`$,
```math
\boxed{\displaystyle
   N_t^{\rm fin}(Y)\sim\frac{v_m}{2}Y^m M^{-(m-2)}h_k
       \prod_{p\le X}(1-p^{-1})(1-p^{-(m-2)})c_p\,\frac{n_p}{p}.}     \tag{1}
```
This goes a fixed power below the scale $`M^{1-1/m}`$ associated with the determinant of a single projective lattice. The conclusion at this radius is for the finite test. For the full gcd condition the argument in [`reduced-bases.md`](reduced-bases.md) has a larger lower bound on $`Y`$.

## 2. A complete correlation over a prime field

At a sufficiently large good prime $`p`$, write $`V=\mathbb F_p^m`$ for the space of sections, in the chosen coordinates dual to point coordinates. For a curve in the collection put
```math
r_p(h)=\#\{P\in X_a(\mathbb F_p):h(P)=0\},\qquad
  \psi_p(h)=
    \begin{cases}
       r_p(h)-n_p/p,&h\ne0,\\
       0,&h=0 .
    \end{cases}
```
Then $`|\psi_p|\le m`$. For every fixed $`b\ge1`$ and all distinct $`v_1,\ldots,v_b\in V`$ we have
```math
\left|p^{-m}\sum_{h\in V}
                    \prod_{i=1}^b\psi_p(h+v_i)\right|
                        \ll_{m,b}p^{-1/2}.                        \tag{2}
```
All bounds may also depend on the fixed collection of models. We give the geometry in detail since the number of shifts will be large but fixed.

Work over $`\overline{\mathbb F}_p`$ temporarily, with $`p>m`$. Let $`\Delta\subset V`$ be the closed cone of sections having a multiple zero, including the zero section. It is the image of the incidence of sections vanishing to order at least two at a variable point. This is a vector bundle of rank $`m-2`$ over the curve, by Riemann–Roch. Its projection is proper and has finite fibers away from zero, so $`\Delta`$ is an irreducible hypersurface, taken with the reduced structure. A general member has just one double zero and otherwise simple zeros. Indeed sections with a triple zero or with at least two distinct double zeros form families of dimension at most $`m-2`$, by imposing three or four independent conditions and then varying the points. All these dimension counts hold because $`m>4`$.

At such a general section $`h`$, with double zero $`P`$, the tangent space of $`\Delta`$ consists of the sections vanishing at $`P`$. To see this, in a local parameter $`z`$ the equation of the universal zero has a nonzero quadratic coefficient at $`P`$. The equation for its first derivative solves uniquely for the critical point near $`P`$ in the completed local ring. Substitution in the equation for the zero gives a local discriminant equation with linear term evaluation at $`P`$. Equivalently, formal Weierstrass preparation gives a unit times a monic quadratic with discriminant vanishing to first order, since $`2`$ is invertible and the constant coefficient varies to first order. The other zeros are simple and lift separately. This also shows that inertia at the generic point of $`\Delta`$ acts on the $`m`$ zeros by one transposition. The quadratic has simple ramification there, and the other sheets are unramified.

No nonzero translate preserves $`\Delta`$. Otherwise at a general $`h`$ and $`h+v`$ on it the two tangent spaces agree. Their evaluation points coincide because the complete system embeds the curve. Hence $`v(P)=0`$ for a dense set of $`P`$, forcing $`v=0`$. Here the double zero of the general section ranges densely by the incidence description.

Over the complement of $`\Delta`$, the cover choosing one zero of a section is finite étale of degree $`m`$. The cover choosing an ordered pair of distinct zeros is geometrically irreducible. Before restricting to the complement, the incidence over ordered distinct points is a vector bundle of rank $`m-2`$ by independent evaluation. The restriction is a nonempty open subset of that irreducible total space. Thus the geometric monodromy is doubly transitive. Since it contains a transposition, it contains all transpositions and equals $`S_m`$.

Now remove all $`b`$ translated discriminants $`\Delta-v_i`$ from $`V`$, obtaining $`U`$. The geometric Galois group of the compositum of the $`b`$ splitting fields over the function field of $`V`$ projects onto $`S_m`$ in each coordinate. At the generic point of $`\Delta-v_i`$ the other covers are étale because these hypersurfaces are distinct. Inertia therefore gives a transposition in the $`i`$-th factor alone. Here one can lift inertia from a Galois subextension by passing to the strictly henselian discrete valuation ring at this prime. Conjugating gives every transposition in that one factor. Varying $`i`$ proves that the group is the full product $`S_m^b`$.

For every subset $`I\subseteq\{1,\ldots,b\}`$ the simultaneous incidence over $`U`$ choosing one zero of $`h+v_i`$ for each $`i\in I`$ is therefore geometrically irreducible of dimension $`m`$. Indeed the generic action on the choices is transitive and the cover is finite étale over a smooth irreducible base. The empty subset gives $`U`$. These varieties have bounded complexity independently of the shifts and prime. The models and evaluation equations are fixed up to reduction and translation, and the excluded discriminants have bounded degree by the order-two incidence and projection. Equivalently one can spread the discriminant incidence out from the fixed characteristic-zero model, using its proper projection, after omitting finitely many primes.

Lang–Weil now gives
```math
\sum_{h\in U(\mathbb F_p)}
                     \prod_{i\in I}r_p(h+v_i)=p^m+O_{m,b}(p^{m-1/2}).
```
Expanding the centered product on $`U`$ leaves main term $`p^m(1-n_p/p)^b=O_{m,b}(p^{m-1/2})`$. The excluded set has $`O_{m,b}(p^{m-1})`$ points and the truncated functions are bounded everywhere. This proves (2).

## 3. Differencing across factors of the modulus

We use $`M^{o(1)}`$ for positive bounds whose logarithm is $`o(\log M)`$. Fixed constants raised to the power $`\pi(X)`$ are of this size. Suppose a squarefree integer $`N'`$, supported on primes $`\sqrt X<p\le X`$, satisfies
```math
M^{1-\alpha-o(1)}\le N'\le M^{1+o(1)} .
```
Let $`R=M^{o(1)}`$ be a positive integer prime to $`N'`$, let $`D`$ be $`R`$-periodic on $`\mathbb Z^m`$ and bounded by $`M^{o(1)}`$, and let $`W`$ be a fixed Schwartz function on $`\mathbb R^m`$. For every $`Z\ge M^{1/m-2\alpha}`$ we claim
```math
\left|Z^{-m}\sum_{h\in\mathbb Z^m} W(h/Z)D(h)
                           \prod_{p\mid N'}\psi_p(h)\right|
                      \le M^{-\xi+o(1)}.                           \tag{3}
```
The bound is uniform for $`W`$ in a bounded family in Schwartz space.

Choose a factor $`q_*\mid N'`$ of size $`M^{\alpha+o(1)}`$ by multiplying primes until first passing $`M^\alpha`$. Each prime is at most $`X=M^{o(1)}`$. Split the remaining primes into $`k_0`$ disjoint groups of products at most $`M^{1/(m+1)+o(1)}`$, for example by always multiplying a smallest current product. Include the factor $`R`$ in the first group. Write $`q_i`$ for the resulting products and $`F_i`$ for the products of the corresponding functions, with $`D`$ included in $`F_1`$. Let $`F_*=\prod_{p\mid q_*}\psi_p`$. The functions have their indicated periods and are bounded by $`M^{o(1)}`$.

Put $`A=\lfloor M^{3\alpha}\rfloor`$ and $`e=(1,0,\ldots,0)`$. At step $`i`$ shift the summation variable by $`u q_i e`$ and average over integers $`1\le u\le A`$. The factor of period $`q_i`$ is unchanged, and
```math
A q_i/Z\le M^{-5\alpha+o(1)}
```
by the definition of $`\alpha`$. Apply Cauchy–Schwarz to remove this factor. More explicitly, for a sum $`Z^{-m}\sum_h W_1(h/Z)F(h)G(h)`$ with $`F`$ of period $`q_i`$ and norm $`\le M^{o(1)}`$, its squared absolute value is bounded by $`M^{o(1)}`$ times
```math
\mathbb E_{u,v}
     \left|Z^{-m}\sum_h W_{u,v}(h/Z)
                G(h+u q_i e)\overline{G(h+v q_i e)}\right| .
```
Indeed use the positive weight $`W_0(x)=(1+\|x\|^2)^{-m-1}`$ on the first factor in Cauchy–Schwarz, so that $`Z^{-m}\sum_h W_0(h/Z)=O_m(1)`$. The new weight is
```math
W_{u,v}(x)=
        W_1(x+u q_i e/Z)\overline{W_1(x+v q_i e/Z)}/W_0(x).
```
These weights stay in a bounded Schwartz family through the fixed number of steps. A product of translates of a periodic factor keeps its period, so the same argument continues with the next group.

After $`k_0`$ steps, by Jensen's inequality at each preceding average, the $`2^{k_0}`$-th power of the left side of (3) is bounded by $`M^{o(1)}`$ times the average absolute value of a normalized weighted sum with periodic factor
```math
G_*(h)=\prod_{\epsilon\in\{0,1\}^{k_0}}
                   F_*\left(h+e\sum_{i=1}^{k_0}q_i u_{i,\epsilon_i}\right),
```
where all $`2k_0`$ variables $`u_{i,0},u_{i,1}`$ are independently uniform in $`\{1,\ldots,A\}`$. The residual functions are real. By Poisson summation in each residue class modulo $`q_*`$, for any such final weight $`W_2`$ the normalized sum equals
```math
\left(\int W_2\right)\mathbb E_{h\bmod q_*}G_*(h)
                            + O_B(M^{o(1)}(q_*/Z)^B)
```
for every fixed $`B>m`$. This error is negligible since $`q_*/Z\le M^{3\alpha-1/m+o(1)}`$.

The absolute value of the complete mean depends only on the shifts modulo $`q_*`$. Each shift variable modulo $`q_*`$ has mass at most $`2/q_*`$ per residue since $`A\ge q_*`$. Thus the average of this nonnegative quantity is at most $`2^{2k_0}`$ times the average for uniform variables modulo $`q_*`$. The latter average factors over the primes of $`q_*`$ by the Chinese remainder theorem. At each such prime $`p`$, a coincidence of two of the $`2^{k_0}`$ shifts imposes a nonzero linear equation on the variables since every $`q_i`$ is a unit. Its total probability over all pairs is $`O_m(1/p)`$. On coincidences use the trivial constant bound, and otherwise use (2). The result is
```math
\prod_{p\mid q_*} O_m(p^{-1/2})
                       \le M^{-\alpha/2+o(1)} .
```
Taking the $`2^{k_0}`$-th root proves (3).

## 4. The nonzero frequencies

Use a fixed smooth nonnegative compactly supported weight $`f(y/Y)`$. First impose primitivity and valuation at least $`e_p`$ for all $`p\le X`$. Allow also an increase by one at a fixed finite set of primes or at one arbitrary prime of $`M`$. Write $`q`$ for the resulting modulus and $`\mathcal R`$ for its allowed residues. Then $`q=M^{1+o(1)}`$. Uniformly for
```math
Y\le M^{1-1/m+\alpha}
```
we prove that the nonzero frequencies in the weighted count contribute $`O_f(M^{1-\xi+o(1)})`$.

Write $`q=RN`$ with $`N`$ the product of primes $`p>\sqrt X`$ occurring to exponent one, so $`R=M^{o(1)}`$ and $`(N,R)=1`$. Put $`H=q/Y`$. By Poisson the nonzero term is
```math
q H^{-m}\sum_{0\ne h\in\mathbb Z^m}
                        \widehat f(h/H)\,D_R(h)\prod_{p\mid N}\Psi_p(h),
```
where $`D_R`$ is the complete sum at $`R`$ divided by $`R`$, with the appropriate CRT twist. It is periodic and bounded by $`M^{o(1)}`$. For $`p\mid N`$, the complete sum divided by $`p`$ on the nonzero cone is
$`\Psi_p(h)=r_p(h)-n_p/p`$, now **including** $`h=0\bmod p`$, by summing the nonzero scalars of each projective point. Unit twists preserve these functions.

Split by $`d=\gcd(N,h_1,\ldots,h_m)`$ and write $`h=d z`$. At $`p\mid d`$ the factors are constants of product $`O(d M^{o(1)})`$. For $`p\mid N/d`$, the truncation $`\psi_p(z)`$ implements exactly the requirement that at least one coordinate of $`z`$ be nonzero modulo $`p`$. For $`d>M^\alpha`$ use absolute values and
$`\sum_{z\ne0}|\widehat f(z/(H/d))|\ll_f(H/d)^m`$, which holds also for $`H/d<1`$. This part contributes at most
```math
q M^{o(1)}\sum_{d>M^\alpha}d^{1-m}
                        \ll M^{1-(m-2)\alpha+o(1)} .
```
When $`d\le M^\alpha`$, the integer $`N'=N/d`$ satisfies §3 and is greater than one, so $`z=0`$ contributes zero and may be included. We have $`Z=H/d\ge M^{1/m-2\alpha}`$ since $`q\ge M`$. Apply (3) with $`D(z)=D_R(dz)`$ and $`W=\widehat f`$. The resulting bound is
```math
q M^{-\xi+o(1)}\sum_{d\mid N} d^{1-m}
                        \ll M^{1-\xi+o(1)},
```
as claimed.

## 5. Exact valuations

The base density from the local calculation is
```math
\rho=M^{-(m-2)}\prod_{p\le X}(1-p^{-1})c_p n_p/p
                     = M^{-(m-2)+o(1)}.
```
The zero frequency is $`Y^m\rho\int f`$, multiplied by $`p^{-(m-2)}`$ at each prime where we raised the required valuation. For $`Y\ge M^{1-1/m-\delta}`$ one has $`Y^m\rho\ge M^{1-\xi/2+o(1)}`$, larger by a fixed power than the error in §4. For $`Y>M^{1-1/m+\alpha}`$ the absolute-value error $`O_f(M^{1+o(1)})`$ of §5 of [`saturated.md`](saturated.md) suffices instead.

Impose exact valuation at a fixed set $`p\le Z_0`$ by inclusion-exclusion. Bound all excess valuations at $`Z_0<p\le X`$ by the sum of their individual counts. There are $`M^{o(1)}`$ such primes, so the combined error still saves a fixed power, while the sum of the extra main terms is $`\ll_f Y^m\rho\sum_{p>Z_0}p^{-(m-2)}`$. Sending $`Z_0`$ to infinity proves the weighted formula with the convergent product of the exact-valuation factors. Its truncation at $`X`$ gives the same asymptotic. Approximate the ball above and below by smooth weights, sum over the fixed components and divide by two for sign to obtain (1).

The power saving uses cancellation between different projective lattices. The proof does not reach the volume threshold $`M^{1-2/m}`$ or compare the normalized constants at the two radii.
