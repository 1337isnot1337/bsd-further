# A larger range for the volume asymptotic

Supplement to [`saturated.md`](saturated.md). Use its notation, integral models, rank-one test (3) and local calculation (8)–(9). In particular $`J=\pi(X)`$, $`\log M\sim X`$, $`m=3l\ge12`$, and the primitivity and gcd conditions apply at every prime.

## 1. Statement

For any fixed $`\kappa>(\log m)/m`$, uniformly in
```math
M^{1-1/m}\exp(\kappa J)\le Y\le M^3 ,
```
we have
```math
\boxed{\displaystyle
   N_t(Y)\sim\frac{v_m}{2}Y^m M^{-(m-2)}h_k
       \prod_{p\le X}(1-p^{-1})(1-p^{-(m-2)})c_p\,\frac{n_p}{p}.}    \tag{1}
```
This includes $`Y=M^{1-1/m+\epsilon}`$ for every fixed $`0<\epsilon<1`$. The exponent $`1-1/m`$ is where the volume of a ball has the same order as the determinant of a single lattice of projective congruences. The argument needs more volume than that. It gives no asymptotic near $`Y=\sqrt M e^w`$ in the first estimate of the cited note.

Work on one fixed component at a time, counting both signs. At $`p\le X`$ the base condition requires primitivity and divisibility of every second minor by $`p^{e_p}`$. Its product density is
```math
\rho=M^{-(m-2)}\prod_{p\le X}(1-p^{-1})c_p n_p/p
                =M^{-(m-2)}\exp(o(J)).
```
Here and below the estimates with $`o(J)`$ use $`J\sim X/\log X`$, the Hasse bounds, and the fact that the product of the prime powers in $`M`$ with exponent at least two has logarithm $`O(\sqrt X\log X)=o(J)`$. In particular
```math
Y^m\rho\ge M\exp((m\kappa+o(1))J).
```
Fix a small $`\beta>0`$ with $`\log m+m\beta<m\kappa`$, and put
```math
L=\lfloor e^{\beta J}\rfloor,\qquad P=L^{1/2}.
```
All $`p\le X`$ are below $`P`$ for large $`t`$.

## 2. Conditions through $`P`$

Use a fixed smooth nonnegative compactly supported weight $`f(y/Y)`$. We record the dependence on $`J`$ in the Poisson bound of §5 of [`saturated.md`](saturated.md). In addition to the base conditions allow one of the following changes.

* Raise the required valuation by one at a fixed finite set of primes, or at a single arbitrary prime of $`M`$.
* At one prime $`X<p\le P`$, impose vanishing of all second minors modulo $`p`$, allowing zero.

Let $`q`$ be the resulting modulus. The total error from nonzero frequencies is
```math
O_f(q\exp((\log m+o(1))J)).                \tag{2}
```
Indeed for each good prime of exponent one and frequency $`h\not\equiv0\bmod p`$, the complete sum is $`p r_p(h)-n_p`$, with one added if zero is allowed. Here $`r_p(h)`$ is the number of curve points in the hyperplane of $`h`$, at most $`m`$. Thus the absolute value is at most $`mp`$ for all large $`p`$, using $`n_p=p+O(\sqrt p)`$. At $`h\equiv0\bmod p`$ the bound $`mp^2`$ suffices. At the exceptional prime powers use trivial bounds, at cost $`\exp(o(J))`$ even for one raised prime $`\le X`$. The product is bounded by
```math
q\exp((\log m+o(1))J)\gcd(q,h_1,\ldots,h_m).
```
For $`B>m`$, summing this gcd against $`(1+Y\|h\|/q)^{-B}`$ over nonzero $`h`$ costs
$`\ll_B\sum_{d\mid q}d(q/(dY))^m\ll_B(q/Y)^m`$.
This follows by summing over nonzero multiples of $`d`$, also when $`q/(dY)<1`$. The prefactor $`(Y/q)^m`$ in Poisson summation gives (2).

For fixed $`Z`$, impose exact valuation at $`p\le Z`$ by finite inclusion-exclusion. The zero frequency gives $`Y^m\rho\int f`$ times $`\prod_{p\le Z}(1-p^{-(m-2)})`$. The union of all excess factors $`Z<p\le P`$ costs at most
```math
O_f\left(Y^m\rho\sum_{p>Z}p^{2-m}
           +M P^2\exp((\log m+o(1))J)\right).
```
Indeed increasing the valuation at $`p\le X`$ costs exactly the relative factor $`p^{-(m-2)}`$, and at $`p>X`$ the cone contains $`O_m(p^2)`$ residues. The sum of the moduli in (2) is $`O_Z(MP^2)`$. The error here is $`o_f(Y^m\rho)`$ apart from the displayed prime tail.

## 3. Projective lattices and exceptional tuples

Let $`\tau`$ range over tuples of projective curve points modulo the powers $`p^{e_p}`$ of $`M`$. Write $`u_\tau`$ for a primitive representative modulo $`M`$, with the coordinates generating the unit ideal, and define
```math
\begin{split}
   \Lambda_\tau&=\{y\in\mathbb Z^m:y\bmod M\in(\mathbb Z/M)u_\tau\},\\
   H_\tau&=\{h\in\mathbb Z^m:h\cdot u_\tau=0\bmod M\}.
 \end{split}
```
Then $`\det\Lambda_\tau=M^{m-1}`$ and its Euclidean dual is $`M^{-1}H_\tau`$. We may drop the requirement on the scalar to be a unit in upper bounds. By the local count,
```math
\#\{\tau\}=M\prod_{p\le X}c_p n_p/p=M\exp(o(J)).
```
For $`h\ne0`$, at each good prime of exponent one the hyperplane test gives at most $`m`$ choices unless $`p\mid h`$ coordinatewise, when at most $`mp`$ suffice. The prime powers of exponent at least two and fixed bad primes again cost $`\exp(o(J))`$. Hence for any $`D>0`$,
```math
\begin{split}
      \sum_\tau\#\{h\in H_\tau:0<\|h\|\le D\}
      &\le \exp((\log m+o(1))J)
             \sum_{0<\|h\|\le D}\gcd(M,h_1,\ldots,h_m)\\
      &\ll_m \exp((\log m+o(1))J)D^m .                          \tag{3}
 \end{split}
```
The last inequality follows by summing over divisors as in §2.

Call $`\tau`$ exceptional when $`H_\tau`$ contains a nonzero vector of length at most $`C M L/Y`$, with $`C`$ a sufficiently large fixed constant. By (3) their number is
```math
\ll M\exp((\log m+m\beta-m\kappa+o(1))J).
```
The total number of vectors in the support of $`f(y/Y)`$ from all exceptional lattices is $`o_f(Y^m\rho)`$. Indeed a Gaussian majorant and lattice Poisson summation give the bound
```math
\ll_f \frac{Y^m}{M^{m-1}}
    \left(\#\{\text{exceptional }\tau\}
       +\sum_\tau\sum_{0\ne h\in H_\tau}
                      e^{-\pi (Y\|h\|/M)^2}\right).
```
The last double sum is $`\ll_m\exp((\log m+o(1))J)(M/Y)^m`$ by integrating (3). Both terms in parentheses are exponentially small in $`J`$ relative to $`M`$.

## 4. Short bases for every remaining tuple

Put $`R=Y/L`$. Each remaining dual lattice has minimum $`>C/R`$. We give the short-basis argument to specify the required uniformity. Every ball of radius $`R`$ meets $`\Lambda_\tau`$. Indeed sum a nonnegative smooth bump of positive integral supported inside the unit ball, scaled to radius $`R`$ and translated to any center. By Poisson the absolute error relative to the zero frequency is bounded by a constant times
```math
\sum_{0\ne h\in\Lambda_\tau^*}(1+R\|h\|)^{-B}
```
for fixed $`B>m`$. By packing disjoint balls of radius $`C/(2R)`$, the number of dual vectors of length at most $`2^{i+1}C/R`$ is $`O_m(2^{im})`$ for $`i\ge0`$. The sum is $`O_{m,B}(C^{-B})`$, smaller than needed for positivity once $`C`$ is large enough.

Taking centers $`3\sqrt m R\,e_i`$ on the coordinate axes gives $`m`$ independent lattice vectors $`v_i`$ of length $`O_m(R)`$, by the operator norm bound on the displacement matrix. They yield a full lattice basis of the same order of length. In the flag $`V_i=\operatorname{span}_{\mathbb R}(v_1,\ldots,v_i)`$, choose the $`i`$-th basis vector to lift a generator of
$`(\Lambda_\tau\cap V_i)/(\Lambda_\tau\cap V_{i-1})`$, which is free of rank one by saturation. Its orthogonal projection perpendicular to $`V_{i-1}`$ has length at most $`\|v_i\|`$. Subtract integer combinations of the earlier $`v_j`$ to put its other projection in their fundamental parallelepiped. This proves the bound and gives a basis by induction.

Write its matrix as $`D_\tau`$. The determinant has absolute value $`M^{m-1}`$. Partition $`\mathbb Z^m`$ in the new coordinates $`z`$, where $`y=D_\tau z`$, into translates of $`[0,L)^m\cap\mathbb Z^m`$ by $`L\mathbb Z^m`$. Retain those cubes meeting the support. Their real images under $`D_\tau`$ have disjoint interiors, volume $`M^{m-1}L^m`$ each, and diameter $`O_m(RL)=O_m(Y)`$. Thus
```math
\#\{\text{retained cubes}\}L^m
                          \ll_f Y^m/M^{m-1}.                    \tag{4}
```
All coordinates and translations here have size bounded by a fixed power of $`M`$, by the basis bound, Cramer's rule and $`Y\le M^3`$.

## 5. A uniform sieve inside a cube

Choose two fixed integral quadratic combinations $`F,G`$ of the second minors coprime over $`\mathbb Q`$. Such a pair exists because the common affine zero set is the cone over the curve by the rank-one argument in characteristic zero, of codimension $`m-2>1`$. Start with a nonzero minor and avoid the finitely many proper linear subspaces of combinations divisible by any one of its irreducible factors.

For every retained cube the number of $`z`$ where a prime $`p>P`$ divides both $`F(D_\tau z)`$ and $`G(D_\tau z)`$ is
```math
\ll_f (1+\log M/\log P)L^m/P .            \tag{5}
```
To prove this take $`v`$ among $`e_i,e_i+e_j`$ with $`F(D_\tau v)\ne0`$, possible by polarization. Translate by the cube origin and use a bounded unimodular change of coordinates with last column $`v`$. The transformed domain fits in a box of side $`O_m(L)`$. Denote the new polynomials by $`F_1,G_1`$ and the coordinates by $`z',u`$, with $`u`$ last. The coefficient of $`u^2`$ in $`F_1`$ is the nonzero integer $`b=F(D_\tau v)`$. All coefficients are bounded by a fixed power of $`M`$.

There are $`O_f(\log M/\log P)`$ primes $`p>P`$ dividing $`b`$. At each such prime $`F_1`$ remains a nonzero polynomial modulo $`p`$, since $`p>X`$, $`D_\tau`$ is invertible there, and the fixed content of $`F`$ has no prime factor that large. The polynomial zero bound gives $`O_m(L^m/p+L^{m-1})`$ solutions in the box. For $`p\le L`$ count using full residue boxes, and for $`p>L`$ partition the box into boundedly many boxes on which each coordinate has distinct residues.

For the other primes the resultant in $`u`$ of $`F_1,G_1`$ is a nonzero polynomial in $`z'`$ by coprimality, of bounded degree and coefficients of size $`M^{O_f(1)}`$. This includes the case where $`G_1`$ has degree zero in $`u`$. The exceptional $`z'`$ where the resultant vanishes over the integers cost $`O_m(L^{m-1})`$ points including the last coordinate. At any other $`z'`$, only $`O_f(\log M/\log P)`$ primes $`p>P`$ can divide the resultant value. Each common root modulo $`p`$ requires this divisibility, and $`F_1`$ gives at most two possible residues of $`u`$ because $`p\nmid b`$. This costs $`O_m(L/p+1)`$ values of $`u`$ per prime and proves (5).

By (4)–(5) and the tuple count, summing over all remaining tuples costs
```math
\ll_f M\exp(o(J))\,\frac{Y^m}{M^{m-1}}\,
                 \frac{1+\log M/\log P}{P}=o_f(Y^m\rho).
```
Here $`P=\exp((\beta/2+o(1))J)`$ and $`\log M/\log P=O(\log X)`$. This discards all extra prime factors $`p>P`$, including nonprimitive vectors there. Any nonprimitive vector away from $`M`$ has all the quadratic minors divisible by that prime.

Together with §2 and the exceptional estimate this gives the desired weighted asymptotic by sending $`Z`$ to infinity. The tail $`\sum_{p>Z}p^{2-m}`$ tends to zero, and the product through $`Z`$ and that through $`X`$ both tend to the same positive limit. Approximate the ball above and below by such smooth weights, then sum over the fixed components and divide by two for sign. This proves (1).
