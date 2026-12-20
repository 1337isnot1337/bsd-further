# Ideal zeta functions averaged over sections of a genus-one curve

> [Review of the constants](constants-audit.md). The normalized count need not be monotone in the radius. The short-radius estimate remains conditional.

Calculation. There are two different orders of operation here. We can take a residue in the discriminant variable and then continue the result in the ideal variable. Alternatively we can first set the ideal variable to zero on each order, leaving only completely split divisors. The two leading singularities are computed below. I have no proof identifying their normalized constants.

## 1. A local identity in all degrees

Let $`C/\mathbb Z_p`$ be a good genus-one curve with elliptic generic fiber after choosing an origin. Let $`B`$ have degree $`m\ge2`$, and suppose $`p\nmid m`$. Take a Haar random primitive section of $`B`$, or equivalently a random point in the complete integral projective linear system. Its divisor gives a finite flat algebra $`A/\mathbb Z_p`$ of rank $`m`$, generically étale with probability one. Put
```math
Z_A(z)=\sum_{I\subset A,\ [A:I]<\infty}z^{\log_p[A:I]},
   \qquad Z_p(x)=\frac{1-a_p x+px^2}{(1-x)(1-px)}.
```
Ideals include the unit ideal. With $`n_p=p+1-a_p`$ and $`b_m=n_p(p^m-1)/(p-1)`$, the exact coefficientwise mean is
```math
\boxed{\displaystyle
       \mathbb E Z_A(z)=\frac1{b_m}[x^m]\prod_{i\ge0} Z_p(x z^i).}       \tag{1}
```
This is also an analytic identity for $`|z|<1`$. It does not depend on the degree-$`m`$ class of $`B`$.

### The local deformation at one point

At a closed point of residue degree $`f`$, let $`R`$ be the unramified DVR with residue field of size $`q=p^f`$. The completed surface ring is $`U=R[[T]]`$. A random lift of a multiplicity $`d`$ at that point, before imposing the linear equivalence condition, is given by
```math
g=T^d+c_{d-1}T^{d-1}+\cdots+c_0,\qquad c_i\in pR
```
with independent normalized Haar coefficients. Indeed these are the coordinates on the formal residue neighborhood in the relative symmetric power, by the monic equation for a flat divisor on a formal disk. One may also work modulo $`p^a`$ for every $`a`$, lifting the basis $`1,T,\ldots,T^{d-1}`$ and taking the relation for $`T^d`$. The closed point over $`\mathbb F_p`$ uses the conjugate disks over the unramified extension, with one freely chosen lift on a fixed disk determining the rest.

An ideal $`I`$ of colength $`k`$ over $`R`$ in $`U`$ has special-fiber ideal $`(T^e)`$, where $`e=\dim_{\mathbb F_q}U/(p,I)`$. Iterate $`I\mapsto I'=(I:p)`$ to get a nonincreasing sequence $`e\ge e'\ge\cdots`$ of sum $`k`$, stopping at the unit ideal. Conversely for fixed $`I'`$, any $`e\ge e'`$ with $`e\ge1`$ gives exactly $`q^{e'}`$ choices of $`I`$. Take $`g_0\in I'`$ lifting $`T^e`$ and put $`I=(g_0)+p I'`$. Colon by $`p`$ gives $`I'`$, since multiplication by $`T^e`$ is injective in $`\mathbb F_q[[T]]`$. Every lift with the prescribed colon has this form, and two choices agree as ideals precisely if they agree modulo $`pI'`$. Their difference classes are
```math
(I'\cap pU)/pI'\simeq (I':p)/I',
```
of dimension $`e'`$ by kernel-cokernel equality for multiplication by $`p`$ on $`U/I'`$. Thus the number with a fixed sequence is $`q^{k-e}`$.

For $`e>d`$, $`g`$ cannot be in $`I`$. Otherwise $`1,\ldots,T^{d-1}`$ span $`U/I`$ over $`R`$ by Nakayama, so the random part is uniform in $`p(U/I)`$, of cardinality $`q^{k-e}`$. Since $`T^d`$ also lands there, the probability is $`q^{-(k-e)}`$. This cancels the preceding count, leaving one term per partition with largest part at most $`d`$. The resulting mean of the local ideal series is exactly
```math
\prod_{j=1}^d(1-z^{fj})^{-1}.        \tag{2}
```

### The Abel sum and its finite-field fibers

Condition first on a special divisor $`D_0`$ in the given linear system. Without the Abel sum constraint its lifts are uniform independent deformations at the closed points. The ideal series is invariant under translation by the kernel of reduction of the elliptic curve. Such translation changes the Abel sum by multiplication by $`m`$ on this kernel, an automorphism since $`p\nmid m`$. Consequently at each finite level the statistic has the same mean in each lift of the Abel sum. The relative Abel fiber is the linear system, with uniform measure there. Each coefficient of the ideal series only sees a finite level, since every ideal of index $`p^j`$ contains $`p^j A`$. This proves (2) can be multiplied over closed points for the conditional mean in the chosen linear system.

For the remaining average twist by a character $`\chi`$ of $`E(\mathbb F_p)`$ evaluated on the Abel sum relative to the origin. The generating function of the means for effective divisors of all degrees, with weight $`x^{\deg D_0}`$, is
```math
\prod_{i\ge0}\sum_{D_0\ge0}
                     \chi(\operatorname{sum}D_0)(xz^i)^{\deg D_0}.
```
Indeed the Euler factors give (2), by expanding $`\prod_{i\ge0}(1-a z^{fi})^{-1}`$ in powers of $`a`$, or by partitions. For nontrivial $`\chi`$ each inner series is 1. In degree $`j\ge1`$ every Abel fiber contains exactly $`(p^j-1)/(p-1)`$ rational divisors. For trivial $`\chi`$ the inner series is $`Z_p(x z^i)`$. Orthogonality and division by the number of sections up to scalar prove (1).

## 2. The local factors near zero

Write $`z=p^{-s}`$ and
```math
F_{m,p}(z)=\prod_{j=1}^m(1-z^j)\,\mathbb E Z_A(z),
 \quad S_m(z)=\sum_{i=1}^{m-1}z^i,\quad
 T_m(z)=\frac{(1-z^m)(1-z^{m-1})}{1-z^2}.
```
These are polynomials. For $`F`$, expand (1) by the positive degrees at the occupied indices $`0\le i_1<\cdots<i_d`$. For each composition of $`m`$, summing the gaps gives geometric denominators with exponents equal to the distinct nonzero suffix sums, all in $`1,\ldots,m`$. At $`z=1`$ only the all-ones composition survives. Consequently
```math
F_{m,p}(1)=\frac{n_p^m}{b_m}
                =\frac{1-p^{-1}}{1-p^{-m}}\left(\frac{n_p}{p}\right)^{m-1}.
                                                                    \tag{3}
```
Define integers $`e_j`$ by
```math
P_m(z)=\sum_{j\ge1}e_j z^j
             =S_m(z)+T_m(z)-1-S_m(z^2).
```
Then $`\sum e_j=-1`$, and uniformly on $`|z|\le1`$ we have
```math
F_{m,p}(z)=
    \prod_{i=1}^{m-1}(1-a_p z^i/p+z^{2i}/p)
                 \prod_{j\ge1}(1-z^j/p)^{-e_j}
                  +O_m(p^{-3/2}).                                \tag{4}
```
For example in degrees two and three the exact polynomials are
```math
F_{2,p}=1-\frac{a_p z}{p+1},\quad
 F_{3,p}=1+\frac{p-(p+1)a_p}{p^2+p+1}(z+z^2)
                    +\frac{a_p^2-p}{p^2+p+1}z^3 .
```
Here $`P_2=-z^2`$ and $`P_3=z-z^3-z^4`$.

To check the expansion put $`x=u/p`$ in (1). At $`v=u z^i`$,
```math
Z_p(v/p)=(1-v)^{-1}
              \left(1+\frac{1-a_p}p v+\frac1p v^2+O_m(p^{-3/2})\right)
```
coefficientwise through degree $`m`$, by Hasse. The product of the unperturbed factors has coefficient of $`u^j`$ equal to $`1/\prod_{h=1}^j(1-z^h)`$. Upon extracting degree $`m`$ and clearing these denominators the linear perturbation gives $`(1-a_p)(1+S_m)/p`$, the single quadratic gives $`T_m/p`$, and the double linear gives
```math
\frac{a_p^2}{p^2}\frac{zT_m}{1-z}
       =\frac{a_p^2}{p^2}\sum_{0\le i<j<m}z^{i+j}
```
up to $`O_m(p^{-3/2})`$. Errors remain uniform after clearing denominators by the finite composition expansion. Divide by the value at $`z=0`$, namely $`b_m/p^m=1+(2-a_p)/p+O_m(p^{-3/2})`$. This removes the pairs with $`i=0`$ in the double linear term by the cross term in division. The result is (4).

## 3. The mean over global divisors

Take $`E/\mathbb Q`$ of conductor $`N`$, a degree $`m\ge2`$, and one locally soluble genus-one curve $`X_a`$ with rational line bundle $`B_a`$ of degree $`m`$ for each $`a\in\mathrm{Ш}(E)[m]`$, choosing $`B_0=\mathcal O(mO)`$. Let $`S`$ contain the bad primes and primes dividing $`m`$. Use all reduced divisors $`D\in|B_a|(\mathbb Q)`$ split over $`\mathbb R`$ and $`\mathbb Q_p`$ for $`p\in S`$. Form their order $`\mathcal O_D`$ by taking the schematic closure on the smooth model outside $`S`$ and the maximal split order at $`S`$. Use
```math
H(D)=\sqrt{|\operatorname{disc}\mathcal O_D|},\qquad
  Z_D(s)=\zeta_{\mathcal O_D}(s)/\zeta(s).
```
These are the discriminants away from $`S`$ in [`divisor-count.md`](divisor-count.md). Define
```math
A_a(s)=\lim_{\mathcal U\uparrow}\lim_{B\to\infty}
             \frac1B\sum_{D:\,H(D)\le B,\ D\in\mathcal U} Z_D(s).
                                                                    \tag{5}
```
Use the compact boundary-zero restrictions $`\mathcal U`$ at $`S,\infty`$ and exhaustion in that note. This definition starts with $`\Re s>m`$. Each order is additively a rank-$`m`$ lattice, and its ideals of a given index are a subset of the sublattices of that index. Thus $`\prod_{j=0}^{m-1}\zeta(\Re s-j)`$ supplies a uniform absolutely summable majorant for the ideal series. At a fixed index the ideal count only uses the algebra modulo the index. Ordinary primitive residue counting as in the divisor count gives the independent uniform projective distributions at any fixed finite list of places outside $`S`$. More explicitly the projective linear system modulo each required prime power is uniform by CRT in the lattice count with primitivity imposed by Möbius inversion. Flat closure is evaluation of the primitive section, so the finite congruences on coefficients give the required finite algebra. Dominated convergence proves
```math
A_a(s)= k_{m,S}V_S^{m-1}
      \prod_{p\in S}(1-p^{-s})^{1-m}
        \prod_{p\notin S}\left(F_{m,p}(p^{-s})
                               \prod_{j=2}^m(1-p^{-js})^{-1}\right),
                                                                    \tag{6}
```
where
```math
k_{m,S}=\frac{\prod_{p\in S}(1-p^{-1})/(1-p^{-m})}
                 {m\,\zeta(m)(m!)^{1+|S|}},
  \quad V_S=b\prod_{p\in S}L_p(E,1)^{-1},\quad b=\Omega_E\prod_p c_p.
```
This is independent of $`a`$.

Write $`r=\operatorname{ord}_{s=1}L(E,s)`$, $`C_E=L^{(r)}(E,1)/r!`$ and $`J_m=\prod_{j\ge1} j^{-e_j}`$. Then the continuation of (6) satisfies
```math
\boxed{\displaystyle
       \lim_{s\to0}s^{r(m-1)-1} A_a(s)
       =\frac{(-1/2)^{m-1}J_m}{m\,m!\,((m-1)!)^r}
                           \left(\frac b{C_E}\right)^{m-1}.}        \tag{7}
```
In fact extract from the product over $`p\notin S`$ the corresponding partial Euler products for
```math
\prod_{j=2}^m\zeta(js)
        \prod_{i=1}^{m-1}L(E,1+is)^{-1}
        \prod_{j\ge1}\zeta(1+js)^{e_j},
```
where $`i,j`$ are integer indices. By (4) the remaining factors are $`1+O_m(p^{-3/2})`$ for $`\Re s\ge0`$. The product extends to a strip $`\Re s>-\eta_m`$, since the polynomial degrees are bounded in terms of $`m`$ and we may shrink $`\eta_m>0`$ to retain an $`O_m(p^{-5/4})`$ error after clearing denominators. The inverse factors used here have no zeros of their denominators in a sufficiently small strip by Hasse. By (3) the remaining factor at zero is $`(1-p^{-m})^{-1}`$ for each $`p\notin S`$. At $`p\in S`$ restoring the omitted Euler factors together with the split-order factor in (6) gives at zero
```math
m!\, L_p(E,1)^{m-1}/(1-p^{-1}),
```
using $`\prod_{j=2}^m(1-p^{-js})/(1-p^{-s})^{m-1}\to m!`$. All finite corrections cancel against $`k_{m,S}V_S^{m-1}`$ and the residual product. Finally $`\zeta(0)=-1/2`$ and $`\prod\zeta(1+js)^{e_j}\sim s J_m`$. This proves (7) without elliptic RH or the rank equality.

## 4. Setting the ideal variable to zero first

Use the same $`\mathcal O_D`$ as in §3. A calculation of its order zeta is in [`order-ideals.md`](order-ideals.md). At each prime outside $`S`$, the order is cut out by a relative effective Cartier divisor in a smooth relative curve. At the other primes it is maximal split. The split value and vanishing there apply, giving
```math
Z_D(0)=(-1/2)^{m-1} H(D)\,
             \mathbf1_{\{D\ \text{completely split over }\mathbb Q\}}.  \tag{8}
```
In particular (8) concerns the ideal series, not the zeta function of the normalization alone. Each nonrational field factor is totally real of degree at least two, hence contributes a zero in the numerator at zero. In the split case the normalized local correction at a prime is the index of the order in $`\mathbb Z_p^m`$.

For $`u>0`$ use all reduced $`D`$ satisfying the split conditions at $`S,\infty`$, without compact cutoffs, and put
```math
B_a(u)=\sum_D H(D)^{-1-u} Z_D(0).
```
Now $`r`$ denotes the algebraic rank, assumed positive. Write $`d=|E(\mathbb Q)_{\rm tors}|`$, $`R_E`$ for the regulator in the canonical logarithmic $`x`$-height $`h=2\widehat h`$. Then $`B_a=0`$ for $`a\ne0`$ and
```math
\boxed{\displaystyle
 \lim_{u\downarrow0}u^{r(m-1)/2}B_0(u)
       =\frac{(-1/2)^{m-1}}{m!\,m^{r/2}}
          \left[\left(\frac{2\pi}{m}\right)^{r/2}
                             \frac d{\sqrt{R_E}}\right]^{m-1}.}    \tag{9}
```

Here is a proof allowing arbitrarily close real and exceptional-place points. A split divisor on $`X_a`$ forces $`a=0`$. On $`E`$ the split reduced divisors in $`|mO|`$ are the unordered sets of distinct points $`P_1,\ldots,P_m`$ with sum $`O`$. At any good prime outside $`S`$, the index in the split algebra is the product of the pairwise intersection orders, in the sense that its valuation is the sum of the pairwise intersection lengths. This follows by adjoining one section at a time and using the intersection exact sequence of [`divisor-incidence.md`](divisor-incidence.md), §2. Restricting a product of local equations to the new section adds the valuations. Translation on the smooth good model identifies each length for $`P_i,P_j`$ with the intersection length of $`P_i-P_j`$ with the identity.

For $`P\ne O`$ the sum of these identity lengths times $`\log p`$, outside $`S`$, is $`\tfrac12 h(P)+o(h(P))`$ as $`h(P)\to\infty`$. To see this, use the minimal Weierstrass coordinate $`x`$. At good primes the length is $`\tfrac12\max(0,-v_p(x(P)))`$, with zero contribution at $`x(P)=0`$. The usual absolute logarithmic height of $`x(P)`$ is $`h(P)+O(1)`$. At each of the finitely many missing places the proximity to $`O`$ contributes $`o(h(P))`$. We recall the division argument. For fixed $`n`$ write $`P=[n]Q+T`$ with $`T`$ among finitely many representatives modulo $`nE(\mathbb Q)`$. Close to $`O`$ at a fixed place, $`Q`$ is close to one of finitely many algebraic preimages $`Q_*`$ of $`O`$ under this map. Compactness gives the assertion about neighborhoods, and the map is étale in characteristic zero. Negative log distance of $`P`$ to $`O`$ is bounded above by negative log chordal distance of $`x(Q)`$ to $`x(Q_*)`$ plus $`O_{v,n}(1)`$, since the $`x`$-map is locally Lipschitz into the projective line. Roth's theorem at the given place, with its nonarchimedean version for the finite places, bounds this by $`3h(Q)+O_{v,n}(1)`$. Equal $`x`$-coordinates can affect only finitely many points for fixed $`n`$. Finally $`h(Q)=h(P)/n^2+O_n(\sqrt{h(P)}+1)`$. Letting $`n`$ increase proves the assertion. This is an ineffective estimate.

It follows uniformly as $`\sum h(P_i)\to\infty`$ that
```math
\log H(D)=\tfrac12\sum_{i<j}h(P_i-P_j)+o\left(\sum_i h(P_i)\right)
        =\tfrac m2\sum_i h(P_i)+o\left(\sum_i h(P_i)\right).
```
In the last equality the sum of the points is zero. Set $`P_m=-\sum_{i<m}P_i`$. In each free height direction the form $`\sum_i h(P_i)`$ has matrix $`I+\mathbf1\mathbf1^{\mathsf t}`$ of size $`m-1`$, determinant $`m`$. Each diagonal $`P_i=P_j`$ has lower rank and is negligible by positivity of $`r`$. The Gaussian sum on the remaining lattice has covolume factor $`R_E^{-(m-1)/2}`$, torsion multiplicity $`d^{m-1}`$, and ordering factor $`1/m!`$. Squeezing by the quadratic form with relative errors tending to zero gives convergence for $`u>0`$ and (9).

## 5. The comparison problem

Assume rank equality with $`r>0`$. The following quantities are positive or zero. For each component define
```math
\begin{split}
  a_m(a)&=\left(\frac{m\,m!\,((m-1)!)^r}
                    {(-1/2)^{m-1}J_m}\,
                 \lim_{s\to0}s^{r(m-1)-1} A_a(s)\right)^{1/(m-1)},\\
  b_m(a)&=\left(\frac{m!\,m^{r/2}}{(-1/2)^{m-1}}\,
            \lim_{u\downarrow0}u^{r(m-1)/2}B_a(u)\right)^{1/(m-1)}
                               \left(\frac m{2\pi}\right)^{r/2}.
 \end{split}
```
Here the component-dependent $`b_m(a)`$ has no relation to the finite-field count in (1). By (7) and (9),
```math
\sum_a a_m(a)=|\mathrm{Ш}(E)[m]|\, b/C_E,\qquad
          \sum_a b_m(a)^2=d^2/R_E.                                \tag{10}
```
Under finiteness of Sha, strong BSD asserts that the two sides so obtained coincide for all sufficiently divisible $`m`$. The first expression is constant per component. The second is supported at the identity. In degree two the first mean uses $`P_2=-z^2`$ and $`J_2=2`$, so the two actual limits on the trivial component are $`-b/(4 C_E)`$ and $`-(\pi/2)^{r/2}d/(4\sqrt{R_E})`$.

Both paths concern the same order zeta kernel $`H(D)^{-w}Z_D(s)`$. On each compact domain the mean in (5) is the real residue at $`w=1`$ for $`\Re s>m`$, by partial summation. Its continuation in $`s`$ gives (7) after exhaustion. In (9) one first evaluates the individual kernels at $`s=0`$, then sums at $`w=1+u`$ and lets $`u\downarrow0`$. Even the powers governing the singularities are different. A formal interchange of limits does not prove (10) has equal entries. Neither (1) nor the functional equation for one order provides the required comparison.
