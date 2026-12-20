# Three twists and a nontrivial two-primary group in rank two

Consider
```math
E:\quad y^2+y=x^3-x^2+220x+380,\qquad
 P=(0,19),\quad Q=(1,24),\qquad N=767228811.
```
We compare twists by $`43\cdot59,\ 43\cdot83,\ 59\cdot83`$. The localization maps at the three primes sum to zero on every two-Selmer class. This follows from a principal ideal relation given by three small integers in a cubic field. Consequently the three twisted pairings add up to the original pairing on a common kernel.

**Result of the calculation.** The arithmetic and analytic ranks are two. The proposed arithmetic calculation gives $`\mathrm{Ш}(E)[2^\infty]\simeq(\mathbb Z/2)^2`$. Independently, the signed interval calculation gives
```math
\left|\frac{L''(E,1)}{2\Omega_E\operatorname{Reg}_E}-4\right|
                 <10^{-90}.
```
The exact leading term and the odd part of Sha remain undetermined. In particular this is not a proof of strong BSD for this curve.

There are two routes to the arithmetic conclusion.

* Sections 1–2 and 4–5 use the rank-zero hypotheses of [`shifted-moments.md`](shifted-moments.md) §2, including the valuation at two, and the common Cassels–Tate comparison. This route uses three central values.
* The separate [`triangle-descent.md`](triangle-descent.md) and [`triangle-pairing.md`](triangle-pairing.md) use cubic field relations and an additive reduction calculation. This route uses classical descent and Cassels–Tate theory directly. It needs no rank-zero leading term input.

The leading coefficient enclosure in §§3–7 uses the analytic calculation on the original curve and the point basis from either route. All arguments are working proofs subject to review.

## 1. Three localizations

The minimal discriminant is $`-N=-3\cdot255742937`$ with both prime factors of exponent one. Thus $`N`$ is the conductor, both bad fibers have type $`I_1`$, and the Tamagawa product is one. The cubic
```math
f(T)=T^3-2T^2+880T+3042
```
has roots twice the $`x`$-coordinates of the nonzero geometric two-torsion points. It is Eisenstein at two and has discriminant $`-4N`$, so the mod-two image is $`S_3`$. With $`f(\theta)=0`$, $`K=\mathbb Q(\theta)`$ has ring of integers $`\mathbb Z[\theta]`$. The odd discriminant valuations exclude odd index, and the Eisenstein uniformizer gives the local integral basis at two.

Use the usual identification of $`H^1(\mathbb Q,E[2])`$ with the kernel of the norm on $`K^\times/K^{\times2}`$. This follows from the split norm sequence on the three copies of $`\mu_2`$ indexed by the roots, identifying its kernel with $`E[2]`$ via Weil pairing. The class of a rational point of abscissa $`x`$ is $`x-\theta/2`$. Its norm is $`(y+1/2)^2`$.

Each class of $`V=\operatorname{Sel}_2(E)`$ has even valuation at every finite prime of $`K`$. At odd primes the Kummer conditions are unramified, including the two multiplicative places of component order one. Restriction to the root stabilizer and evaluation at that root therefore give unramified quadratic characters. At two the unique prime has residue degree one, so the assertion follows from the square norm. The class is positive at the unique real place by the same norm condition.

At $`q=43,59,83`$, the cubic has exactly one root $`t_q`$ modulo $`q`$. Thus $`H_q=E(\mathbb F_q)`$ has $`\dim H_q/2H_q=1`$. Write $`\ell_q`$ for the bit of localization to this quotient. In the cubic description it is the quadratic bit at the degree-one prime $`\mathfrak q=(q,\theta-t_q)`$, since the unramified classes in the two field factors have equal norm bits. The values on the points are obtained by taking quadratic residues of $`-t_q/2`$ and $`1-t_q/2`$.

| $`q`$ | $`t_q`$ | $`\ell_q(P)`$ | $`\ell_q(Q)`$ |
|---:|---:|---:|---:|
| 43 | 10 | 0 | 1 |
| 59 | 44 | 1 | 1 |
| 83 | 6 | 1 | 0 |

The following relation on the **entire** Selmer space is essential:
```math
\ell_{43}+\ell_{59}+\ell_{83}=0.                  \tag{1}
```
To prove it take
```math
g=29061+18316\theta+48\theta^2\equiv1\pmod{4\mathcal O_K}.
```
Multiplication by $`g`$ on the power basis has matrix
```math
\begin{pmatrix}
  29061&-146016&-56009304\\
  18316&-13179&-16348576\\
  48&18412&23645
 \end{pmatrix}.
```
Its determinant is $`-43\cdot59\cdot83\cdot218001^2`$, and its two-rowed minors have greatest common divisor one. Hence $`\mathcal O_K/(g)`$ is cyclic as an additive group. For each rational prime dividing the norm, there can therefore be only one prime ideal in $`(g)`$ above it, of residue degree one. Indeed the quotient modulo that rational prime has dimension one. It follows that the odd valuations of $`g`$ occur exactly at the three indicated degree-one primes.

For a representative $`\alpha`$ of a class in $`V`$ use Hilbert reciprocity on $`(\alpha,g)`$ over $`K`$. Real places make no contribution by positivity of $`\alpha`$. At two, $`g\equiv1\bmod4`$ makes the quadratic extension split or unramified, as is seen from $`X^2-X+(1-g)/4`$, which has unit discriminant. The valuation of $`\alpha`$ is even there. At other finite places the two valuations are even except at the three displayed primes. The Hilbert bits there are exactly the $`\ell_q`$, since $`\alpha`$ has even valuation. This proves (1) without a class group computation.

## 2. A pairing identity and the rank test

Write $`m=\dim V`$. For any two primes of the three, localization of $`P,Q`$ is onto the two old local lines, so the full localization of $`V`$ is onto. In particular the points are independent modulo two, and independent over $`\mathbb Z`$ since $`E(\mathbb Q)[2]=0`$. Equation (1) shows that all three pairwise kernels are the same space
```math
K_0=\bigcap_q \ker\ell_q,\qquad \dim K_0=m-2 .
```
The point classes span a complementary plane. Each product $`D`$ of two primes is one modulo eight. Thus the admissibility and transversality argument of [`shifted-moments.md`](shifted-moments.md) §2 gives $`\operatorname{Sel}_2(E^{(D)})=K_0`$, simultaneously in the same global cohomology space. All three have Tamagawa product four. They have no rational torsion. Odd torsion of prime order would contradict inertia at one of the two ramified good primes different from that order, acting by minus one, and the two-torsion is unchanged.

Let $`B_D`$ denote the Cassels–Tate form of the twist pulled back to $`K_0`$. Write $`B_1`$ for the original form restricted to this space. On $`K_0`$ the differences $`B_D-B_1`$ are linear in the twist character, by [`quadratic-denominators.md`](quadratic-denominators.md) §2. Since the three products multiply to a square,
```math
B_1=B_{2537}+B_{3569}+B_{4897}.                 \tag{2}
```
This identity needs the common kernel. The three ranks of localization on the two given points alone would not suffice.

Put $`z_D=\sqrt D\,L(E^{(D)},1)/\Omega_E`$. The following criterion suffices:
```math
v_2(z_{2537})=4,\qquad
           v_2(z_{3569})>4,\qquad z_{4897}=0.                     \tag{3}
```
For the first twist the rank-zero inputs imply $`\#\mathrm{Ш}(E^{(2537)})[2^\infty]=4`$. The perfect alternating pairing makes this group a plane killed by two. Thus $`\dim K_0=2`$, $`m=4`$, and $`B_{2537}`$ is the unique nonzero alternating form on that plane. By (5) of the quadratic quotient calculation the two other forms are singular, hence zero. Equation (2) makes $`B_1`$ nonsingular on $`K_0`$.

The original form on $`V`$ kills the two independent point classes. Its radical is exactly their span. In particular the rank is two and the map $`K_0\to\mathrm{Ш}(E)[2]`$ is an isomorphism. A class of order four would have a nonzero double in the radical of the restricted pairing on $`\mathrm{Ш}(E)[2]`$. This proves, subject to (3),
```math
\operatorname{rank}E(\mathbb Q)=2,\qquad
                \mathrm{Ш}(E)[2^\infty]\simeq(\mathbb Z/2)^2.           \tag{4}
```

The last equality in (3) follows already from the point
```math
(X,Y)=(114723,91550253),\qquad
          Y^2=4X^3-4DX^2+880D^2X+1521D^3,\quad D=4897.
```
This is a model of the twist by $`D`$, obtained from the original equation by completing the square and scaling. The point is nonzero and torsion is trivial. The analytic rank-zero implication therefore excludes a nonzero central value.

## 3. Saturation and heights

Use the height $`H(A)=\lim_{j\to\infty}4^{-j}h_x(2^j A)`$ with $`h_x`$ the logarithmic projective height of the $`x`$-coordinate. The duplication polynomials in affine coordinates are
```math
F=x^4-440x^2-3042x+49921,\qquad
        G=4x^3-4x^2+880x+1521.
```
Their homogeneous values at a primitive rational point have no common finite factor. At good primes this follows from the duplication morphism, including reduction at two where the two polynomials have no common projective zero. At a multiplicative prime the only possible common zero is the singular abscissa. A rational section of the minimal model cannot meet the node of an $`I_1`$ fiber, since the total space is regular there and the uniformizer belongs to the square of its maximal ideal.

For real $`x`$ on the curve,
```math
\tfrac1{25}\le
        \delta(x)=\frac{\max(|F(x)|,|G(x)|)}{\max(1,|x|)^4}
             \le 54000 .
```
Indeed $`x>-2`$, and $`F`$ gives the lower bound up to $`x=1`$. On $`[1,2]`$ use the term $`880x`$ of $`G`$, on $`[2,50]`$ use $`G/x^4\ge 2/x`$, and beyond 50 use $`F/x^4\ge1-440/50^2-3042/50^3`$. The upper bound follows by summing the absolute coefficients. Consequently $`H\ge h_x-(\log25)/3`$. The error in the first 156 terms of the usual height telescoping sum is at most $`4^{-156}\log(54000)/3<2^{-309}`$.

The interval calculation uses $`x(P)=0,\ x(Q)=1,\ x(P+Q)=25`$. If $`a=H(P)`$, $`b=H(Q)`$ and $`u=(H(P+Q)-a-b)/2`$, it gives
```math
a>2,\qquad b>2,\qquad (a+b+2|u|)/4<2 .
```
Rounding the two real coordinates in the point plane gives a representative of height less than two in every coset of the point lattice in its saturation. This includes possible torsion. Such an affine point has $`x=k/h^2`$ in lowest terms with $`\max(|k|,h^2)<e^2\,25^{1/3}<24`$. Checking the square condition gives only $`k=0,1`$ at $`h=1`$, representing $`\pm P,\pm Q`$, each of height above two. Thus the two points generate the saturation, rational torsion is trivial, and under (4) the displayed points are a full basis.

## 4. The normalized central values are integers

At $`2,5,7`$ the traces are $`-2,1,0`$. For each possible rational prime isogeny degree
```math
2,3,5,7,11,13,17,19,37,43,67,163
```
in Mazur's theorem at least one of these three good primes, different from that degree, gives an irreducible Frobenius polynomial modulo it. Thus there is no rational isogeny of prime degree. In particular the curve is optimal in its rational isogeny class, and the semistable Manin constant theorem supplies an integral modular parametrization with differential multiplier one up to sign.

The difference of the cusps at zero and infinity maps into rational torsion by Manin–Drinfeld, so its image on this curve is zero. Thus $`L(E,1)=F(0)`$ is a real period. The real locus has one component since the discriminant is negative. The period bound and the central test of §5 give $`|L(E,1)|<\Omega_E`$, so $`L(E,1)=0`$. This also follows from the analytic rank-zero implication and the two independent points. For $`(a,D)=1`$ the cusp $`a/D`$ is equivalent to zero, so the primitive $`F(a/D)`$ of [`shifted-moments.md`](shifted-moments.md) §1 is a period. Consequently $`2S(a/D)`$ is integral. Pairing $`a`$ with $`-a`$ in the quadratic character sum gives
```math
z_D=\sum_{a\bmod D}\chi_D(a)S(a/D)\in\mathbb Z.
```
The rounding below therefore uses no assumption on the odd part of Sha of any twist.

## 5. Enclosing the sums

Let $`\alpha=2\pi/\sqrt N`$. We have $`c_6=-391832`$, so the two bad-prime traces, determined by the split criterion, are $`-1,1`$. Hence the functional sign is positive. Each of the three auxiliary primes has $`({-N}/q)=-1`$, so the products $`D`$ have $`\chi_D(-N)=1`$ and the same sign. By splitting the Mellin integral at its central point,
```math
z_D=\frac{2\sqrt D}{\Omega_E}
                 \sum_{n\ge1}\frac{a_n\chi_D(n)}{n}e^{-\alpha n/D}.  \tag{5}
```
The $`a_n`$ are those of $`E`$, including its bad primes.

For the full period write $`\rho`$ for the unique real root of $`x^3-x^2+220x+1521/4`$, $`s=(3\rho^2-2\rho+220)^{1/2}`$. Completing the square gives the real integral from $`\rho`$ to infinity of the reciprocal square root of that cubic. Substitute $`x=\rho+s v^2`$, then $`v=\tan t`$. The quartic under the square root becomes $`1+((3\rho-1)/s)v^2+v^4`$, giving the AGM formula
```math
\Omega_E=\frac{\pi}{\sqrt{s}\ \operatorname{AGM}
          (1,\tfrac12\sqrt{2+(3\rho-1)/s})}.
```
The Arb enclosure lies strictly between $`0.998969365459`$ and $`0.998969365460`$.

For a direct check of central vanishing use (5) at $`D=1`$, without the normalization by the period. The program sums $`2a_n e^{-\alpha n}/n`$ through $`225000`$, with $`\alpha\cdot225000>45`$ and $`e^{-\alpha}<0.9999`$. The bound $`|a_n|\le2n`$ makes the tail at most $`40000e^{-45}<2^{-40}`$. The resulting enclosure has absolute value below $`1/1000`$.

Set $`L=300000000`$, $`W=2^{62}`$, $`C=2^{40}`$, $`t=\alpha/D`$, and $`h=\lfloor W e^{-t}\rfloor`$. The calculation uses
```math
w_0=W,\qquad w_n=\lfloor w_{n-1}h/W\rfloor,\qquad
       b_n=\operatorname{trunc}(C a_n/n),
       \qquad S_D=\sum_{n=1}^L w_n b_n\chi_D(n)
```
with truncation toward zero. The two integers $`h`$ are certified by adjacent cubic and quartic Taylor polynomials and rational bounds for $`\pi,\sqrt N`$. We have
```math
0\le e^{-nt}-w_n/W\le 2/(W-h-1)
```
by summing the two errors of size at most $`1/W`$ through a geometric recursion. By Hasse and the Hecke recurrence, $`|a_n|\le d(n)\sqrt n`$ with $`d`$ the divisor function. Summing over pairs of divisors gives $`\sum_{n\le L}d(n)/\sqrt n\le2\sqrt L(1+\log L)`$. Thus the absolute error of $`S_D/(WC)`$ in the truncated inner sum is at most
```math
\frac L C+\frac{4\sqrt L(1+\log L)}{W-h-1}.
```
These bounds also give $`|S_D|<2^{123}`$ for any partial sum. For the tail, use $`\sum_{n\le x}d(n)\le x(1+\log x)`$, replace $`n^{-1/2}`$ by $`L^{-1/2}`$, and integrate against $`te^{-tx}`$. The inequality $`\log x\le\log L+(x-L)/L`$ gives the additional error
```math
\frac{e^{-tL}}{\sqrt L}
        \left((L+1/t)(1+\log L)+1/t+2/(Lt^2)\right).               \tag{6}
```
The rational calculations use $`1+\log L<21`$ and bound $`e^{-tL}`$ by the reciprocal of a positive Taylor sum. Combining the two errors and restoring the factor $`2\sqrt D/\Omega_E`$ gives error less than $`0.029`$ for 2537 and $`0.28`$ for 3569, apart from the indicated period enclosure.

## 6. The leading coefficient at the original curve

The central vanishing of §4 and the positive functional sign give a zero of order at least two. For $`x>0`$ put
```math
H(x)=\int_1^\infty e^{-xv}\log v\,\frac{dv}{v}.
```
Taking the quadratic coefficient of the completed functional equation and using the lower-order vanishing gives
```math
C_E=\frac{L''(E,1)}2
                         =2\sum_{n\ge1}\frac{a_n}{n}H(\alpha n).    \tag{7}
```
For example, expand the two halves in $`s`$ at $`1+s`$, with integrands proportional to $`v^s+v^{-s}`$. The quadratic coefficient of that factor is $`(\log v)^2`$. Integration by parts gives (7). The cutoff $`L_0=1060000`$ satisfies $`238<\alpha L_0<250`$. Using $`H(x)\le e^{-x}/x`$ and $`|a_n|\le2n`$ bounds the tail by $`4e^{-\alpha L_0}/(\alpha L_0(1-e^{-\alpha}))<2^{-330}`$.

To evaluate the kernel on a block $`n_0\le n\le n_0+\lfloor n_0/16\rfloor`$, start at $`x=\alpha n_0`$ and use
```math
\begin{aligned}
 H(x)&=\tfrac12\big((\gamma+\log x)^2+\zeta(2)\big)
                   +\sum_{j\ge1}\frac{(-x)^j}{j!\,j^2},\\
 xH'(x)&=\gamma+\log x+\sum_{j\ge1}\frac{(-x)^j}{j!\,j}.
 \end{aligned}
```
These follow by expanding the lower incomplete gamma integral or differentiating the expansion in [`descent-radii.md`](descent-radii.md) §4. After 1200 terms the absolute tail in each is less than $`2^{-800}`$, using $`j!\ge(j/e)^j`$ and a ratio below $`1/4`$ thereafter.

Write $`u=(n-n_0)/n_0`$. For $`h(u)=H(x(1+u))`$ and $`g=(1+u)h'`$, one has $`(1+u)g'=e^{-x(1+u)}`$. These two identities give the coefficient recurrences in the program. On $`|u|=1/2`$ we have $`|h|\le2/x<10000`$ from the integral, since $`\alpha>1/5000`$. Keeping degrees 0 through 127 therefore has error at most $`10000\cdot8^{-128}/(1-1/8)<2^{-369}`$ on the block. This saves evaluating the long series separately at each integer.

## 7. Reproducing the intervals

The generator [`triangle-traces.py`](../checks/triangle-traces.py) computed the traces at the 16,252,325 primes through $`300000000`$ by PARI. The calculation in [`triangle-check.cc`](../checks/triangle-check.cc) checks the initial point counts, all Hasse bounds and the two bad-prime traces. For a composite $`n=pm`$ with a known prime divisor $`p`$ it uses
```math
a_n=a_pa_m-1_{p\mid m,\ p\nmid N}\,p a_{m/p}.
```
For the two central sums, the integer data before division by $`WC`$ were as follows.

| $`D`$ | $`h`$ | $`S_D`$ | Outer interval for $`z_D`$ |
| --- | ---: | ---: | --- |
| 2537 | 4611685606086253556 | 804528587594073546410071786328 | $`(15.972,16.028)`$ |
| 3569 | 4611685725317421144 | 2713241391283351684628004579648 | $`(63.726,64.274)`$ |

The rational calculation in [`triangle-arithmetic.py`](../checks/triangle-arithmetic.py) checks the two intervals by (6), including all truncation and weight errors above. By integrality the values are exactly 16 and 64, respectively. Together with the point at $`D=4897`$ this establishes (3). It also gives, under the rank-zero inputs,
```math
\mathrm{Ш}(E^{(2537)})[2^\infty]\simeq(\mathbb Z/2)^2,\qquad
  \mathrm{Ш}(E^{(3569)})[2^\infty]\simeq(\mathbb Z/4)^2.
```
Indeed the orders are four and sixteen after removal of the Tamagawa products. The two-Selmer dimension on both is two, and the finite groups have a perfect alternating pairing.

For the original curve the interval outputs start with
```math
\begin{aligned}
 \Omega_E&=0.99896936545907363682\ldots,\\
 \operatorname{Reg}_E&=6.68355449785663303947\ldots,\\
 C_E&=26.70666478293991295501\ldots .
 \end{aligned}
```
In particular $`C_E>0`$, proving exact analytic rank two. The comparisons use the full balls, giving both
```math
|C_E/(\Omega_E\operatorname{Reg}_E)-4|<10^{-90},
 \qquad
      |4\Omega_E\operatorname{Reg}_E/C_E-1|<10^{-90}.
```
Here the Tamagawa product and torsion order of $`E`$ are one. The comparison value four was obtained from the arithmetic calculation, and the real interval comes from the separate series in (7).
