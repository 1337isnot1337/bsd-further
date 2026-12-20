# The multiplier m at the square-root scale

> These proposed estimates use the analytic inputs of [the sign calculation](selmer-sign-trace.md). They concern the range of a limiting procedure, not an evaluation of the leading coefficient by the order of the Tate–Shafarevich group.

Derivation. I use the notation and hypotheses of [`selmer-sign-trace.md`](selmer-sign-trace.md) and state additional analytic inputs below. The limit here uses the actual Kummer condition $`\kappa_n(P)=[m]\kappa_n(Q)`$. The result would rule out extending (9) of that note unchanged to all fixed ratios $`T/n^2`$, even without modifying its multiplier. It does not prove strong BSD.

## 1. The proposed limit

Write $`\Lambda`$ for the free height lattice, of covolume $`\sqrt R`$, and $`\Lambda^*`$ for its Euclidean dual with integral pairings. Take $`w`$ as in §1 of the sign note and use
$`W(x)=w(\|x\|^2)`$ on $`\mathbb R^{2r}`$. The Fourier transform has kernel $`e^{-2\pi i x\cdot y}`$. Denote its radial value at radius $`t`$ by $`\widehat W(t)`$. Keep the model mass $`M`$ and coefficients $`a(m)`$ of §§2–3 of that note, **distinct from the elliptic coefficients** denoted below by $`a_m(E)`$.

For $`n\to\infty,\ T=\lambda n^2`$, uniformly on compact subintervals of $`0<\lambda<\infty`$, I obtain
```math
\frac{h_n}{T^r}\mathcal I_{T,n}
 =\frac{\Omega^\sigma M d^2}{\Omega^+\pi^r P_E R}
    \mathcal H(\lambda)+O_\epsilon(n^{-1/4+\epsilon}),              \tag{1}
```
where
```math
\mathcal H(\lambda)=\sum_{m\ge1}a(m)
       \sum_{u\in\Lambda^*,\ u\ne0}
           \widehat W\left(\sqrt{\lambda(1+m^2)}\,\|u\|\right).
                                                                    \tag{2}
```
In particular $`\mathcal H`$ is not identically zero. Only ordinary integer slopes remain in the limit. For finite Sha and any fixed $`\lambda`$ with nonzero profile, the magnitude of the original sum grows like $`T^r`$. The constant in (9) of the sign note disappears under this rescaling.

The proof has two parts. The estimate on the progression series in §2 is the only new analytic ingredient needed in §3. Sections 4–7 give my proposed proof of that estimate, with inputs made explicit so that it can be checked separately.

## 2. Progression estimate used here

For $`1\le j\le n`$ write
```math
F_{j,n}(z)=\sum_{m\equiv j\bmod n} a(m)m^{-z}
```
by continuation from absolute convergence. Use representative $`n`$ for zero. Uniformly for
$`n^{-3}\le\Re z,\ |z|\le n^{-1}`$ the estimate is
```math
F_{j,n}(z)=a(j)j^{-z}+O_\epsilon(n^{-1/4+\epsilon}).                \tag{3}
```
The constants are allowed to depend on $`E,H`$. The lower bound on the real part keeps logarithms in the proof small. It can be replaced by any fixed inverse power, adjusting the constants. This is an absolute error even for large $`j`$. We need absolute control only on the few residues selected by a short pair of dual vectors.

## 3. Consequences for the Kummer sum

Put $`v=1+it,\ z=v/T`$, and $`\widetilde w(v)=\int_{\mathbb R}w(y)e^{vy}\,dy`$. The replacement of $`A_m`$ by $`M a(m)`$ in (6) of the sign note still has exponentially small total error here. As in its §4, Poisson summation followed by division by $`T^r/h_n`$ gives the following integral, up to this error:
```math
\frac{Z_T M d^2}{P_E R}
 \int_{(1)}\frac{\widetilde w(v)}{v^r}
   \sum_{u,b\in\Lambda^*} e^{-\pi^2\lambda(\|u\|^2+\|b\|^2)/v}
   \sum_{\substack{1\le j\le n\\ju+b\in n\Lambda^*}}
       F_{j,n}(v/T)\,\frac{dv}{2\pi i}.                           \tag{4}
```
Indeed the dual of the free pair lattice has vectors $`(u/n,b/n)`$ with exactly the displayed condition. The torsion multiplicity is independent of $`j`$, including zero. The pair $`(0,0)`$ costs $`O(T^{-r})`$ by summing over $`j`$ first and using the zero of $`F`$ at zero.

For clarity choose a sufficiently small fixed $`\eta>0`$ and restrict to $`|v|\le n^\eta`$, $`\|u\|,\|b\|\le n^{2\eta}`$. The discarded part is smaller than any power of $`n^{-1}`$ by (10) of the sign note, rapid decay, and the Gaussian bound using $`\Re(1/v)=|v|^{-2}`$. The absolute Gaussian sum over the two lattices is $`O_E((1+|v|)^{2r})`$. A nonzero pair with a solution now has $`u\ne0`$, and there are at most $`O_E(1+\|u\|)`$ choices of $`j`$ by using one nonzero integral coordinate of $`u`$. Inserting (3) costs $`O_\epsilon(n^{-1/4+\epsilon})`$ in the integral because the extra linear weight in the Gaussian sum costs only one more power of $`1+|v|`$.

For $`j\le\sqrt n`$ the congruence implies $`ju+b=0`$ by the minimum length in $`n\Lambda^*`$. For $`j>\sqrt n`$ the local coefficients give $`|a(j)|\ll_\epsilon j^{-1/2+\epsilon}`$, so these terms cost $`O_\epsilon(n^{-1/4+\epsilon})`$ as well. Replacing $`j^{-v/T}`$ by 1 on the remaining terms costs $`O_E(T^{-1}\log n)`$ after integration. One may extend the integer slopes and vectors to the full range by the same rapid tails, since $`b=-ju`$. Replacing $`Z_T`$ by $`\Omega^\sigma/\Omega^+`$ is justified by (3) of the sign note. Finally Fourier transformation of the ordinary Gaussian gives
```math
\widehat W(t)=\pi^r\int_{(1)}\widetilde w(v)v^{-r}
                      e^{-\pi^2 t^2/v}\frac{dv}{2\pi i}.
```
This proves (1).

To see nonvanishing take the Mellin transform of (2) in $`\lambda`$ for real $`s>r/2`$. Absolute convergence gives
```math
\left(\int_0^\infty \widehat W(\sqrt x)x^{s-1}\,dx\right)
 \left(\sum_{u\ne0}\|u\|^{-2s}\right)
 \left(\sum_{m\ge1}a(m)(1+m^2)^{-s}\right).                       \tag{5}
```
The middle factor is positive. The last is asymptotic to $`2^{-s}`$ as $`s\to+\infty`$. The first is holomorphic on $`\Re s>0`$ and cannot vanish on an interval by Mellin uniqueness and $`W(0)=1`$. Thus (2) is nonzero on some open interval. This argument does not locate that interval or assert nonvanishing for every test at every ratio.

## 4. A progression estimate for the elliptic series

Here use a modulus $`q`$ with no coprimality condition on $`q,N`$. Write $`L_\chi(z)`$ for the Dirichlet series with coefficients $`a_m(E)\chi(m)/m`$ at argument $`z`$, including the actual zeros of the character on nonunits. For $`|z|\le 1/q,\ \Re z\ge0`$ and $`1\le b\le q,\ (b,q)=1`$, the needed bounds are
```math
\begin{split}
 \mathbb E_{\chi\bmod q}\bar\chi(b)L_\chi(z)
      &=a_b(E)b^{-1-z}+O_\epsilon(q^{-1/4+\epsilon}),\\
 \mathbb E_{\chi\bmod q}|L_\chi(z)|^2&\ll_E \log^2(2q).              \tag{6}
 \end{split}
```
Expectations are uniform over **all** characters. Bounded $`q`$ can be handled by changing constants. We use modularity, the divisor bound for normalized eigenvalues and the Weil bound for ordinary Kloosterman sums.

Let $`f`$ be the weight-two newform. Write $`L(a/d,s)`$ for the additive twist by $`e(am/d)`$, with $`e(x)=e^{2\pi i x}`$. For a reduced fraction $`a/d`$, take
$`\gamma=\left(\begin{smallmatrix}a&*\\ d&c\end{smallmatrix}\right)\in{\rm SL}_2(\mathbb Z)`$. The cusp form $`f|_2\gamma`$ depends only on the bottom row modulo $`N`$, and is periodic with period $`N`$. Write its expansion as $`\sum_{\nu\ge1}b_{d,c}(\nu)e(\nu z'/N)`$. There are finitely many such forms, and
$`\sum_{\nu\le U}|b_{d,c}(\nu)|^2\ll_E U^2`$ by Parseval at height $`1/U`$ and the uniform bound on height times the absolute value of the form. The transformation formula is
```math
f(a/d+iy)=-(dy)^{-2}(f|_2\gamma)(-c/d+i/(d^2 y)).
```
In particular $`|L(a/d,1+z)|\ll_E\log(2q)`$ for $`d\mid q`$. Integrate on $`y\ge1/d`$ using the bound by $`O(1/y)`$ up to 1 and exponential decay above. On $`y<1/d`$ use the transformation and the same bounds at the other cusp. Powers contributed by $`z`$ are bounded after integration since $`|z|\le1/q`$. Additive Parseval on the full residue group bounds the sum of squares of all progression values by $`O_E(\log^2(2q))`$. Restriction to units and multiplicative Parseval prove the second line of (6).

For the first line smooth the additive series at $`s=1+z`$ by the Mellin kernel $`e^{w^2}Y^w/w`$ with $`Y=q^{3/2}`$, initially on $`\Re w=1`$. Shift to $`\Re w=-2`$, picking up the additive value. The direct sum has weight $`V(m/Y)`$, where $`V(x)`$ is the inverse Mellin transform of $`e^{w^2}/w`$ on the positive line. It is rapidly decreasing at infinity and $`1+O_A(x^A)`$ at zero for any $`A>0`$. Taking the additive average over numerators modulo $`q`$ with phase $`e(-ab/q)`$ selects $`m\equiv b\bmod q`$. The first term gives the stated main term with negligible error. The rest cost $`O_\epsilon(q^\epsilon\sqrt Y/q)`$ by the divisor bound.

At reduced denominator $`d\mid q`$, the transformation above gives for argument $`s'`$
```math
L(a/d,s')= - d^{2-2s'}(2\pi)^{2s'-2}
 \frac{\Gamma(2-s')}{\Gamma(s')} N^{2-s'}
 \sum_{\nu\ge1} b_{d,c}(\nu)e(-\nu c/(Nd))\,\nu^{s'-2}
```
on the dual absolute line. The identity follows by splitting the Mellin integral and changing variables at the cusp. The additive twists are entire and the Gaussian permits the shifts, also directly by the split Mellin integral.

For each $`\nu`$, sum the phases
$`e(-ab/d-\nu c/(Nd))`$ with the cusp coefficient over reduced numerators $`a\bmod d`$. Lift $`c=\bar a\bmod d`$ to all units modulo $`Nd`$, averaging over the equally many lifts per unit. This leaves the transformed term unchanged, by translation of the cusp expansion for $`c\mapsto c+d`$. Split by $`c\bmod N`$ using additive orthogonality. The resulting Kloosterman sums modulo $`Nd`$ have inverse coefficient $`-Nb`$ and linear coefficient $`-\nu+hd`$. Since $`(b,d)=1`$, their gcd factor is at most $`N`$. The total is $`O_{\epsilon,E}(d^{1/2+\epsilon}\max_c|b_{d,c}(\nu)|)`$.

In the shifted integral take $`s'=1+z+w`$. After removing $`b_{d,c}(\nu)`$ and the phase, the weight is
```math
\ll_{E,A,\epsilon} q^\epsilon\nu^{-1}
                  (1+\nu Y/d^2)^{-A}.
```
Indeed the variable power is $`(\nu Y/d^2)^w`$ up to fixed constants, and one can move to any negative real part, using $`-\epsilon`$ for small arguments. The gamma numerator has no pole in this shift and the Gaussian absorbs vertical growth. Using the cusp second moment on dyadic intervals, the sum over $`\nu`$ including the maximum of the coefficients costs $`O_\epsilon(q^\epsilon d/\sqrt Y)`$, including when $`d^2<Y`$. After division by $`q`$ and summation over $`d\mid q`$ the dual cost is $`O_\epsilon(q^{1/2+\epsilon}/\sqrt Y)`$. Together the two costs prove (6). This proof keeps the primes of the conductor in the progression.

## 5. Shortening the correction in character mean square

Use $`g=(j,n),\ q=n/g,\ b=j/g`$, so in (3) the variable is $`m=gk`$ with $`k\equiv b\bmod q`$. Let $`P_p(x)=\sum_i a(p^i)x^i`$ be the model local polynomial (1 at primes of $`H`$), and $`E_p(x)`$ the inverse elliptic factor at $`1+z`$ with $`x=p^{-z}`$. At good primes this is $`1-a_p(E)x/p+x^2/p`$. Define the multiplicative product with possibly nonunit constant coefficient
```math
B_{g,\chi}(z)=\prod_p
 \left[E_p(x)\sum_{i\ge0}a(p^{i+v_p(g)})x^i\right]_{x=\chi(p)p^{-z}}
           =\sum_d b_g(d)\chi(d)d^{-z}.                             \tag{7}
```
That is, $`b_g(d)`$ is the product of the indicated coefficients, using constant coefficients also at $`p\mid g,\ p\nmid d`$. No division by $`a(g)`$ is used. If a local polynomial vanishes identically, the whole series vanishes. Then
```math
F_{j,n}(z)=g^{-z}\mathbb E_\chi\bar\chi(b)L_\chi(z)B_{g,\chi}(z)
```
by continuation. The correction product converges absolutely for $`\Re z>0`$.

Here is the only additional lower-bound input needed below. For a Dirichlet character $`\xi\bmod q`$, use unitary normalization and assume
```math
\left|L^{Hq}({\rm Sym}^2 f\otimes\xi,1+2z)^{-1}\right|
       \ll_\epsilon n^\epsilon
 \qquad(q\mid n,\ \Re z>0,\ |z|\le1/n).                            \tag{8}
```
Only $`\xi=\chi^2`$ occurs. Section 7 discusses justification of this input. We first prove under (8) that in the range of (3), for a finite truncation set $`\mathcal D`$ containing every integer up to $`q`$ in the support,
```math
\left\|B_{g,\chi}(z)-\sum_{d\in\mathcal D}b_g(d)\chi(d)d^{-z}\right\|_{2,\chi}
       \ll_\epsilon n^\epsilon g^{-1/2}q^{-1/4}.                    \tag{9}
```

At $`p\nmid Hg`$ the four nonconstant coefficients in (7) are respectively
$`O(p^{-3/2}),O(p^{-1}),O(p^{-3/2}),O(p^{-3})`$. The coefficient at degree two is
```math
-\frac{a_p(E)^2/p-1}{p}+O(p^{-2}).
```
At any $`p\mid g`$ the coefficient of degree $`i`$ is $`O(p^{-(v_p(g)+i)/2})`$, with zero understood outside the finite support. Constants per exceptional prime cost $`O_\epsilon(n^\epsilon)`$ in products, by the divisor bound. Keep all factors at $`p\mid Hg`$ and $`p\le q`$. The retained product has coefficient absolute sum $`O_\epsilon(g^{-1/2}n^\epsilon)`$, since $`\prod_{p\le q}(1+C/p)`$ costs a power of $`\log(2q)`$. Keep also a fixed initial set of primes if needed for taking the logarithm below.

The remaining product is $`\exp Z_\chi`$. The local expansion gives
```math
Z_\chi=-\sum_{\substack{p>q\\p\ {\rm not\ retained}}}
       (a_p(E)^2/p-1)\chi(p)^2 p^{-1-2z}+O_E(q^{-1/2}).
```
The exponential has modulus $`O_\epsilon(n^\epsilon)`$ by (8), since the log of the inverse symmetric-square product has this same first term and absolutely summable higher powers. Removing the retained local factors of that inverse product costs $`O_\epsilon(n^\epsilon)`$. This step makes no lower-bound assumption on the finitely many polynomials in (7).

For $`s=\Re z\ge n^{-3}`$, each unit class modulo $`q`$ has
```math
\sum_{\substack{p>q\\p\equiv a\bmod q}}p^{-1-2s}
                        \ll_\epsilon n^\epsilon/q .
```
Use the elementary count up to $`q^2`$, then Brun–Titchmarsh on dyadic intervals above $`q^2`$. The resulting harmonic sum in the dyadic index costs $`O(\log(2+1/s))`$. At $`q=1`$ the same bound follows from the prime harmonic estimate. Each square class of units has at most $`O_\epsilon(q^\epsilon)`$ square roots by CRT. Character orthogonality applied to the prime sum now gives $`\|Z_\chi\|_2\ll_\epsilon n^\epsilon q^{-1/2}`$. Use
$`|e^Z-1|\le |Z|\max(1,|e^Z|)`$ to discard the omitted primes in (9). A nonconstant term from any of them has index greater than $`q`$.

It remains to truncate a part of the retained product. At ordinary retained primes assign degree one to $`h`$, degrees two and four to $`k^2`$, and degree three to $`l^3`$. At primes of $`Hg`$ and the fixed initial set assign all degrees to $`h`$. This gives each retained index a unique description $`d=hk^2 l^3`$, with separate prime supports. Let $`\mathcal D`$ consist of the retained indices with $`k\le\sqrt q`$. **Keep the whole cube part** for the progression argument in §6. The coefficients have majorant
```math
|b_g(hk^2l^3)|\le U(h)\frac{V(k)}{k}\frac{V(l)}{l^{3/2}},\qquad
 \sum_h U(h)h^{1/4}\ll_\epsilon g^{-1/2} n^\epsilon,
```
where $`V(k)=C_0^{\omega(k)}\mathbf1_{k\ {\rm supported\ on\ primes}\ \le q}`$ for a sufficiently large constant $`C_0\ge1`$. The bound on $`U`$ uses $`O(p^{-5/4})`$ after weighting at ordinary degree one and $`O(p^{-v_p(g)/2})`$ for the whole weighted factor at primes dividing $`g`$. Also $`\sum_k V(k)/k\ll_\epsilon n^\epsilon`$.

Use counting measure on the residue group of units, so the $`\ell^2`$ norm of a coefficient vector grouped by residue is the probability $`L^2`$ norm of its character sum. Absolute majorization and convolution with the $`h,l`$ sums cost $`O_\epsilon(g^{-1/2}n^\epsilon)`$ in this norm. For the $`k`$ sum group by $`k^2\bmod q`$. Each $`k>\sqrt q`$ supported on primes up to $`q`$ has a divisor $`k_1`$ in $`(\sqrt q,q^{3/2}]`$, by multiplying its prime factors one at a time. Use $`V(k)\le V(k_1)V(k/k_1)`$. Convolution with the unrestricted second factor costs $`O_\epsilon(n^\epsilon)`$ by its absolute sum. On a dyadic block $`k_1\asymp K`$ in the stated range the remaining mass per residue is
```math
\ll_\epsilon n^\epsilon(1/K+1/q)
```
by the square-root count and divisor bound, and its total mass is $`O_\epsilon(n^\epsilon)`$. The $`\ell^2`$ norm is therefore $`O_\epsilon(n^\epsilon q^{-1/4})`$ after summing the blocks and allowing smaller initial exponents. Nonunits are omitted throughout. This proves (9).

## 6. The first representative and the cube part

By Cauchy–Schwarz with (6) and (9), replace the correction by its truncation in the expression for $`F_{j,n}`$. Insert the first line of (6) at residue $`b/d\bmod q`$ for each unit $`d`$ retained. The total of the errors so far is
```math
O_\epsilon(n^\epsilon g^{-1/2}q^{-1/4})=O_\epsilon(n^{-1/4+\epsilon})
```
by the coefficient absolute sum. Write $`t\in[1,q]`$ for the least positive representative of $`b/d`$. Terms with $`dt=b`$ sum to exactly $`a(j)j^{-z}`$ by the coefficient identity (7), since all divisors of $`b`$ in the support are retained. The issue is to bound the terms with $`dt>b`$.

The case $`q=1`$ follows from the absolute sum after truncation, so take $`q>1`$. Terms with $`t>\sqrt q`$ cost the allowed error by $`|a_t(E)|/t\ll_\epsilon t^{-1/2+\epsilon}`$. Otherwise, fix $`h,l`$ and group $`k,t`$ by $`s=k^2t\le q^{3/2}`$. Apart from $`U(h)V(l)/l^{3/2}`$, the absolute weight of each $`s`$ is $`O_\epsilon(n^\epsilon/\sqrt s)`$ including multiplicities. In the unit class $`s\equiv b/(hl^3)\bmod q`$, the part $`s>q`$ thus costs $`O_\epsilon(n^\epsilon q^{-1/4})`$ before restoring the $`h,l`$ weights, which are summable with the required bound.

For $`s\le q`$ there is only one possible $`s`$ per $`l`$ at fixed $`h`$. The condition $`dt>b`$ implies $`l^3s>q/h`$. For each fixed unit $`h`$ we claim
```math
\sum_{\substack{l\ge1,\ 1\le s\le q\\hl^3s\equiv b\bmod q\\l^3s>q/h}}
           \frac{V(l)}{l^{3/2}\sqrt s}
             \ll_\epsilon n^\epsilon (q/h)^{-1/4}.                 \tag{11}
```
For $`h\ge q`$ or for $`l>q`$ use the absolute sum and uniqueness of $`s`$. Otherwise put $`Y=q/h>1`$. Each $`l\le Y^{1/4}`$ costs $`O_\epsilon(n^\epsilon Y^{-1/2})`$ by the lower bound on $`l^3s`$. For $`Y^{1/4}<l\le q`$, use dyadic blocks $`l\asymp L,\ s\asymp S`$. They contain $`O_\epsilon(n^\epsilon\min(L,S))`$ pairs, by uniqueness in one direction and the $`O_\epsilon(q^\epsilon)`$ bound for unit cube roots in the other. This last bound follows by the unit group structure at prime powers and CRT, including the primes 2 and 3. Each block costs
$`O_\epsilon(n^\epsilon\min(L,S)/(L^{3/2}S^{1/2}))\ll_\epsilon n^\epsilon/L`$.
Summing proves (11). Now use the $`h^{1/4}`$ moment of $`U`$, proving (3) under (8).

## 7. A route to the inverse bound (8)

I state the analytic inputs here to separate them from the argument. For non-CM curves use the holomorphy and polynomial conductor bounds near 1 of the Dirichlet twists of the unitary symmetric square and fourth power. For CM curves use the corresponding bounds for Hecke characters over the fixed imaginary quadratic field with the nonzero infinity types occurring below, and Siegel's lower bound at one for real primitive Dirichlet characters. Use also the ordinary Dirichlet bounds and the nonvanishing of the fixed symmetric square at 1. These are analytic inputs to this derivation. I have not verified their sources here. No uniform zero-free region for varying symmetric-square twists is assumed.

More precisely, for the products below away from $`Hq`$, after multiplying each principal Dirichlet factor by $`s-1`$, assume holomorphy and bounds $`O_E((2n)^C)`$ on $`|s-2|\le 3/2`$. It suffices to take these bounds for primitive factors, as removal of $`O(\log(2n))`$ finite places with bounded local parameters costs a polynomial. At 2 every such factor is bounded above and away from zero by absolute convergence. All have no zeros in $`\Re s>1`$.

**Local zero count.** Suppose a product $`P(s)`$ of boundedly many such factors has three principal poles counted with multiplicity, and $`-P'/P\ge0`$ on the real interval $`s>1`$. At $`s_0=1+a/\log(2n)`$, for a sufficiently small absolute $`a>0`$ depending on the polynomial bounds, one has
```math
\sum_\rho \Re\frac{1}{s_0-\rho}\le
                       \frac{3}{s_0-1}+O_E(\log(2n)),             \tag{12}
```
where the zeros are those of the pole-cleared factors in $`|s-2|\le5/4`$, counted with multiplicity. Indeed the local logarithmic derivative of each cleared factor differs from its sum of simple fractions by $`O_E(\log(2n))`$ on $`|s-2|\le 9/8`$. For a justification, Jensen bounds the number of zeros up to radius $`11/8`$ by $`O_E(\log(2n))`$. Use a circle of radius between $`21/16`$ and $`11/8`$ free of zeros on its boundary, and divide out the Blaschke factors for the inside zeros. The logarithm of the remaining zero-free function has real part bounded above by $`O_E(\log(2n))`$ and at the center bounded below by a constant. Borel–Carathéodory and Cauchy's estimate bound its derivative on the smaller disc. The regular pieces of the Blaschke logarithmic derivatives and the zeros outside radius $`5/4`$ contribute $`O_E(\log(2n))`$. Restoring the poles gives (12).

All terms in (12) are nonnegative. Four zeros within distance $`(s_0-1)/20`$ of 1 would contribute at least $`4(1-1/19)/(s_0-1)`$, which is impossible for small enough $`a`$. If each zero of a target factor in this disc forces four such zeros of the product, it follows that the target is zero-free there. To obtain an inverse bound, let $`b_0=(s_0-1)/20`$. Every zero of the target has distance at least $`b_0`$ from 1. Along the path from $`s_0`$ to 1 on the real line and then radially to any point of $`|s-1|\le b_0/2`$,
```math
\left|\frac1{s-\rho}-\frac1{s_0-\rho}\right|
       \ll (s_0-1)|s_0-\rho|^{-2}.
```
Indeed on the real segment use $`\Re\rho\le1`$, and on the radial part the distance to a zero is at least half its distance to 1. By (12) the sum of these differences is $`O_E(\log(2n))`$. At $`s_0`$ the absolute logarithmic derivative of any individual factor is $`O_E(1/(s_0-1))`$ by its bounded Euler parameters and $`-\zeta'/\zeta`$. Integrating along this path therefore changes the log absolute value by $`O_E(1)`$. At $`s_0`$ the Euler product and its inverse are bounded by a power of $`\log(2n)`$. This proves the required inverse bound there and at $`1+2z`$ for large $`n`$. Small $`n`$ in (3) only need a compact subset of $`\Re s>1`$.

**Non-CM case.** In the following formal sums and products use good-prime traces at every prime power, with multiplication representing tensor product. All $`L`$-products omit $`Hq`$. Write $`S={\rm Sym}^2 f,\ U={\rm Sym}^4 f`$. Then $`S^2=1+S+U`$ by multiplying the three unitary eigenvalues in the trace. If $`\xi`$ is nonprincipal, form the product associated to
```math
|1+S+S\xi|^2.
```
Its prime-power log coefficients are nonnegative. Its expansion is
```math
1+2S+2S^2+(S+S^2)(\xi+\bar\xi).
```
There are exactly three principal poles. The factors $`S\xi,S\bar\xi`$ each occur twice, so a zero of one gives four zeros counting conjugates, also when the characters agree. The preceding argument gives (8). For principal $`\xi`$ use the fixed symmetric-square value and local omissions.

**CM case.** Let $`\eta`$ be the quadratic field character and write $`S=\eta+G_1`$, with $`G_j`$ induced from the $`2j`$-th power of the unitary CM character. The identities are $`G_j^2=1+\eta+G_{2j}`$ and $`G_1G_2=G_1+G_3`$. These follow by restriction to the quadratic field and vanishing of the induced traces off its subgroup. Use the product associated to
```math
|1+G_2+G_1\xi|^2 .
```
The two squares and the leading 1 give three principal poles. The cross terms with $`\xi+\bar\xi`$ have coefficient $`2G_1+G_3`$. This proves the inverse bound for $`G_1\xi`$. For the Dirichlet factor of $`\theta=\eta\xi`$ of order greater than two, use $`|1+\theta+\bar\theta|^2=3+2(\theta+\bar\theta)+\theta^2+\bar\theta^2`$. For a nonprincipal real character use Siegel's bound at one on its primitive character. Its derivative at $`1+u`$ for $`\Re u\ge0,\ |u|\le2/n`$ is $`O_E(\log^2(2n))`$ by summing to the conductor then using periodicity and partial summation on the tail. The displacement is thus negligible relative to Siegel's bound. Deleting Euler factors costs $`O_\epsilon(n^\epsilon)`$ in the inverse. A principal factor uses the pole of zeta directly. This gives (8) under the stated inputs, with possible ineffective constants.

## 8. The small-ratio constant is positive

Choose $`w\ge0`$ and write
```math
J_w=\int_{\mathbb R^r}w(\|x\|^2)\,dx,\qquad
 S_r=\sum_{m\ge1}\frac{a(m)}{(1+m^2)^{r/2}}.
```
Then
```math
\lim_{\lambda\downarrow0}\lambda^{r/2}\mathcal H(\lambda)
                    =\sqrt R\,J_w S_r>0.                         \tag{13}
```
This uses only the explicit model coefficients and Fourier analysis. At fixed $`m`$, the rescaled dual sum is a Riemann sum in dimension $`r`$, with the omitted origin contributing zero in the limit. The integral of the restriction of $`\widehat W`$ to that plane is $`J_w`$ by Fourier inversion in those coordinates. For every $`b>0`$, the sum over nonzero $`u`$ of $`|\widehat W(b\|u\|)|`$ is $`O_E(b^{-r})`$ by rapid decay and lattice counting. This gives domination since $`a(m)\ll_\epsilon m^{-1/2+\epsilon}`$.

At each prime off $`H`$, $`p\ge5`$, $`0<c_p^*<(1-1/p)^{-1}`$, and
```math
|a(p)|\le \frac{2p^{3/2}}{p^2-1}<1,\qquad |a(p^2)|<1.
```
Thus $`|a(m)|\le1`$. For $`r\ge2`$, divide by the initial term $`2^{-r/2}`$. The error is at most $`2\sum_{m\ge5}m^{-2}\le1/2`$.

There is also a direct bound in rank one. Absolute convergence gives
```math
F(1)\ge\prod_{p\ge5}\left(1-\frac{5}{2p^{3/2}}-\frac1{p^2}\right).
```
The product up to 120 exceeds $`43/100`$, already on replacing $`\sqrt p`$ by $`\lfloor1000\sqrt p\rfloor/1000`$ in the denominator. For the tail bound the sum of the losses by
```math
\sum_{j\ge20}2\left(\frac{5}{2(6j)^{3/2}}+\frac1{(6j)^2}\right)<0.16
```
by integration from 19, using the two residue classes $`6j+1,6j+5`$. The remaining product exceeds $`0.84`$. Finally
```math
|F(1)-S_1|\le 1-2^{-1/2}+\tfrac12\sum_{m\ge5}m^{-3}
              \le 1-2^{-1/2}+1/64 .
```
This proves (13). In particular every sufficiently small **fixed** positive ratio gives a positive profile, regardless of the sign of individual Fourier terms.

## 9. Uniformity for rank at least two, with no upper cutoff on the level

For $`r\ge2`$ I get the joint limit
```math
\boxed{\displaystyle
 \lim_{\substack{T\to\infty\\ n/\sqrt T\to\infty}}
     \frac{h_n\,\mathcal I_{T,n}}{n^r T^{r/2}}
       =\frac{\Omega^\sigma M d^2}{\Omega^+\pi^r P_E\sqrt R}\,
            J_w S_r .}                                             \tag{14}
```
This is positive under the hypotheses of §8. No divisibility conditions on $`n`$ are needed. The two ranges meet at $`n=T`$. In the first range use the dual lattice to count the contributing residues, and in the second use the point lattice itself. Both calculations require sparsity beyond the estimate for one residue.

**The progression estimate on the lines needed here.** Write $`z=(1+it)/T`$, $`n\ge\sqrt T`$, with $`T`$ sufficiently large. For $`n\le T^{100}`$ and $`|t|\le T^{1/10}`$, (3) holds with the same error. In fact $`|z|\le 2n^{-9/1000}`$, and $`1/T\ge n^{-2}`$. The inverse bound (8) holds on this wider range by exactly the same argument using the logarithmic disc and, in the real Dirichlet case, Siegel's bound with a sufficiently small exponent. Section 4 only requires $`|z|`$ bounded with $`\Re z\ge0`$ small and $`q^{\Re z}`$ bounded, all of which hold here. The remaining estimates use only the real part. For the complementary $`t`$ range use (10) of the sign note to get polynomial bounds in $`T,1+|t|`$.

For $`n>T^{100}`$ one can use instead, on the whole line,
```math
F_{j,n}(z)=a(j)j^{-z}+O_E(n^{-1/8}(1+|t|)^B).                     \tag{15}
```
Here are the changes to the proof. The first line of (6) holds with an additional factor polynomial in $`1+|t|`$. Indeed, the gamma ratio on the dual lines has polynomial growth, the direct factor $`m^{-\Re z}`$ only helps, and in the dual weight the new factor $`(\nu/d^2)^{\Re z}`$ is at most one up to $`\nu=d^2`$, with the remaining growth absorbed by the rapid weight above that point. In moving the dual contour close to zero use a fixed negative real part $`-\epsilon`$ with $`1/T<\epsilon/2`$. These estimates give the same bound with arbitrarily small fixed power loss for all sufficiently large $`T`$.

For the second line of (6) rotate the positive $`y`$-ray in the additive Mellin integral by
```math
\theta={\rm sign}(t)\left(\frac\pi2-\frac1{2+|t|/T}\right).
```
The cusp transformation controls the arc at zero, and exponential decay the arc at infinity, for each fixed angle. The factor $`e^{-\theta t/T}`$ offsets the inverse gamma exponential. On radii $`\rho`$ between $`(\cos\theta)/d^2`$ and $`1/\cos\theta`$, bound the absolute cusp form by $`O_E(1/(\rho\cos\theta))`$. On the larger radii use exponential decay in $`\rho\cos\theta`$, and on the smaller ones use the transform with exponential decay in $`(\cos\theta)/(d^2\rho)`$ and prefactor $`(d\rho)^{-2}`$. Because $`\Re z\ge0`$, the resulting bound is $`O_E((1+|t|)^B\log(2q))`$, with no factor $`q^{\Re z}`$ needed. Apply Parseval as before.

In §5 dispense with (8) by using the absolute product bound
```math
|\exp Z_\chi|\ll_E\zeta(1+2/T)^3\ll T^3 .
```
This follows from the three unitary parameters of the symmetric square, or the bound 3 for the prime coefficient of its logarithm. The extra loss in the discarded prime tail of (9) is at most $`n^{3/100}`$. Even after this loss the error $`O_\epsilon(n^\epsilon g^{-1/2}q^{-1/4})`$ saves more than $`n^{-1/8}`$, proving (15) after allowing the polynomial vertical factor.

**Counting small pairs.** In fixed lattice coordinates, for $`1\le B_0\le C\sqrt n`$ consider the nonzero pairs of vectors $`u,b\in\mathbb Z^r`$ with coordinates bounded by $`B_0`$, counted with each $`j\bmod n`$ such that $`ju+b\equiv0\bmod n`$. Their number is
```math
O_{C,r,\epsilon}(B_0^r n^\epsilon),\qquad r\ge2. \tag{16}
```
For each residue $`j`$ let $`\ell_j`$ denote the first minimum in the sup norm of the two-dimensional lattice $`jx+y\equiv0\bmod n`$. For $`1\le L\le C\sqrt n`$ the number of $`j`$ with $`\ell_j\le L`$ is $`O_\epsilon(L^2n^\epsilon)`$. Indeed for $`n>C^2`$ a short nonzero pair has $`x\ne0`$. At most $`(x,n)`$ residues occur per pair, and $`\sum_{1\le x\le L}(x,n)\le L\tau(n)`$. Bounded $`n`$ can be absorbed in the constant. The number of lattice points per coordinate including zero is $`O(1+B_0/\ell_j+B_0^2/n)`$. To see this count parallel lines in the direction of a shortest vector. The spacing is comparable to $`n/\ell_j`$ by primitivity in the lattice, and along each line the spacing is comparable to $`\ell_j`$. Use $`\ell_j\le B_0`$ when a nonzero pair occurs. Raise to the power $`r`$ and sum dyadically over $`\ell_j\le B_0`$. Since $`r\ge2`$ this gives (16), absorbing a logarithm at rank two.

**Dual range $`\sqrt T\le n\le T`$.** Put $`B_0=n/\sqrt T`$, so $`1\le B_0\le\sqrt n`$. In (4) multiplication by $`B_0^{-r}`$ gives the normalization of (14). For $`|t|\le T^\alpha`$ restrict the vectors to norms at most $`B_0 T^{2\alpha}`$. Take $`\alpha>0`$ arbitrarily small depending on $`r`$. The cutoff errors are rapidly decreasing as before, since $`n\le T`$. To use (16) on the enlarged box, the same proof gives a bound
```math
O_{r,\epsilon}(B_0^r n^\epsilon T^{4r\alpha}).
```
For instance tile the enlarged two-dimensional box by $`O(T^{4\alpha})`$ boxes of side $`B_0`$ and count by differences in each. For $`\ell_j\le B_0`$ this works directly. For $`\ell_j>B_0`$ one must also count the new residues. A direct bound is as follows. With $`B'=C_E B_0T^{2\alpha}<n`$, the number for $`\ell_j\le B'`$ is still $`O_\epsilon((B')^2 n^\epsilon)`$ by the gcd proof. The contribution of $`1+B'/\ell_j`$ raised to the $`r`$-th power is $`O_\epsilon((B')^r n^\epsilon)`$. For the other term use all $`n`$ residues, giving $`n((B')^2/n)^r\ll_E B_0^r T^{4r\alpha}`$ since $`B_0\le\sqrt n,\ r\ge2`$.

Now (3) replaces each progression by its first representative, with total normalized error $`O_\epsilon(n^{-1/4+\epsilon}T^{4r\alpha})`$. If $`j\le T^{1/4}`$, then $`\|ju+b\|\ll_E n T^{-1/4+2\alpha}`$ and hence $`ju+b=0`$ exactly. For larger $`j`$ use $`a(j)\ll_\epsilon j^{-1/2+\epsilon}`$ and the enlarged count to get error $`O_\epsilon(T^{-1/8+4r\alpha+\epsilon})`$. Choose $`4r\alpha<1/16`$. Removing $`j^{-z}`$ for small $`j`$ has smaller cost. The extended sum of integer slopes is legitimate uniformly: for each $`m`$, the absolute Gaussian sum over $`u\ne0`$, divided by $`B_0^r`$, is at most $`C_E |v|^r(1+m^2)^{-r/2}`$ by lattice counting, with $`v=1+it`$. Thus the omitted slopes have vanishing total by the summability in §8, and the spatial and vertical tails are negligible. This gives $`B_0^{-r}`$ times the main term of (1) up to $`o(1)`$. When $`B_0\to\infty`$, (13) proves (14) in this range.

**Primal range $`n\ge T`$.** Use (6) of the sign note before the point sum. After multiplying by $`h_n/(n^rT^{r/2})`$ the outside factor in the definition is $`Z_T|\mathcal M[n]|/(\pi^rP_E T^{r/2})`$, so the error stays exponentially small independently of $`n`$. Split off torsion. For each free pair $`x,y\in\Lambda`$ with $`x\equiv j y\bmod n\Lambda`$, the number of admissible torsion pairs is $`d^2/|\mathcal M[n]|`$. For the zero free pair the entire model sum over $`m`$ is $`O_J(T^{-J})`$ by §3 of the sign note with the flat test and $`F(0)=0`$. Outside this pair the support restricts all coordinates to $`C_E\sqrt T`$. There are $`O_\epsilon(T^{r/2}n^\epsilon)`$ triples including $`j`$, by (16).

For each triple put $`u=(\|x\|^2+\|y\|^2)/T\le1`$. The sum over $`m\equiv j\bmod n`$ with weight $`a(m)w((\log m)/T+u)`$ equals
```math
a(j)w((\log j)/T+u)+O_E(n^{-1/8}).
```
For $`n\le T^{100}`$ this follows by inversion with $`e^{-uv}\widetilde w(v)`$, the extension of (3), and the rapid tail against the polynomial bound with $`n\le T^{100}`$. For larger $`n`$ apply (15) on the entire line. The summed normalized error tends to zero.

For $`j\le T^{1/4}`$ the congruence is now $`x=jy`$ exactly. Larger $`j`$ make a negligible contribution. For $`n\le T^{100}`$ use (16) and $`T^{-1/8+\epsilon}`$ as before. If $`n>T^{100}`$, use the same gcd proof for (16) but bound $`\sum_{1\le x\le L}(x,n)\le L^2`$, which alone need not save enough. Instead split the range at $`j=n^{1/4}`$. For $`j>n^{1/4}`$ use (16) and $`n^{-1/8+\epsilon}`$. For the intermediate range the congruence is again exact since $`C_E(n^{1/4}+1)\sqrt T<n`$ for sufficiently large $`T`$, with a fixed coordinate factor understood.

For these integer slopes the remaining expression, extended to all positive $`m`$ by an absolutely negligible tail, is
```math
\frac{Z_T M d^2}{\pi^r P_E}
 \sum_{m\ge1}a(m) T^{-r/2}
 \sum_{y\in\Lambda\setminus\{0\}}
    w\left(\frac{\log m+(1+m^2)\|y\|^2}{T}\right).
```
For every $`m`$ the normalized inner sum is $`O_E((1+m^2)^{-r/2})`$ by lattice counting without the origin. This also justifies the intermediate range and extension above. Its limit is $`J_w/(\sqrt R(1+m^2)^{r/2})`$ by the Riemann sum at fixed $`m`$. Dominated convergence proves (14) also in the primal range.
