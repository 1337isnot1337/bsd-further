# The split directions detected by a product of local eigenfunctions

> [Check of the two measures](split-sign-audit.md). Matching cutoffs does not produce a single continuous test for both constants. Their normalization remains open.

Calculation for [`ideal-reflections.md`](ideal-reflections.md). The same local operators that give the analytic coefficient through their principal eigenvalues recover the free point lattice through their principal eigenfunctions. Here the finite product of the functions is positive and needs **no continuation**. A separate continuation gives a sign in §4.

## 1. A finite product

Use the quartic $`F`$ of the minimal Weierstrass equation and the local operators $`K_{p,s}`$ of the cited note, with the corrected terminal factor $`(1-z^2)/(1-\chi z)`$ in $`H_s`$. Normalize the positive eigenfunctions $`g_{p,s}`$ by projective probability mean one. We always take $`s>0`$ sufficiently small. Write
```math
X_s=\exp(s^{-8}),\qquad
   M_s=\prod_{p\le X_s}\frac{1-p^{-1-s}}{1-p^{s-1}},\qquad
   G_s(v)=M_s^{-1}\prod_{p\le X_s} g_{p,s}([v]).
```
For $`v=(a,b)`$ primitive integral modulo simultaneous sign, put $`h(v)=\log\max(|a|,|b|)`$. Use only $`F(v)\ne0`$. The following bounds are uniform over $`h(v)\le s^{-2}`$:
```math
\boxed{\displaystyle
   G_s(v)=
     \begin{cases}
        1+o(1), &F(v)\text{ a rational square},\\
        O(\exp(-e^{1/s}/2)), &\text{otherwise}.
     \end{cases}}                                                 \tag{1}
```
The use of a long prime range permits an elementary character estimate. In particular no GRH, rank equality or Sha finiteness input is needed for (1). The same proof holds for each of the fixed rational quartics of [`triple-orbit.md`](triple-orbit.md), using its eigenfunctions at any exceptional places. One may clear fixed denominators of $`F`$ by a square when deciding whether $`F(v)`$ is a square.

## 2. Local estimates

Keep $`z=p^{-s}, z'=p^{s-1}, R=z'/z, \beta=(1-z^2)/(1-(z')^2)`$ from the reflections note. At all sufficiently large good primes with $`F(v)`$ a unit, write $`\chi=(F(v)/p)`$. On this residue disk $`W_s`$ is constant with value $`W_\chi=(1+\chi z)/(1+\chi z')`$. The principal eigenfunction is constant there as well. For instance subtract the conditional mean on the disk. The operators $`P_j`$, $`j\ge1`$, on the disk do not see any other disk. Their part in $`D_s`$ has coefficient sum $`\beta R`$, hence operator norm at most $`\beta R`$ there. The zero-mean part of the eigenfunction would have eigenvalue of modulus at most $`W_\chi\beta R`$, much smaller than $`\nu_p(s)\sim1`$. Thus using $`\langle W_s g_{p,s}\rangle=\nu_p(s)`$ gives
```math
g_{p,s}(v)=
                 \frac{(1-\beta R)\nu_p(s)}
                          {\nu_p(s)-\beta R W_\chi}.              \tag{2}
```
Since $`\nu_p(s)=1+O(p^{-1/2})`$, for $`0<s\le\epsilon=1/32`$,
```math
\begin{split}
     g_{p,s}(v)&=1+\chi\beta R(z-z')+O(p^{-3/2+2\epsilon})\\
               &=1+\chi(p^{s-1}-p^{-1-s})+O(p^{-3/2+2\epsilon}).
 \end{split}                                                       \tag{3}
```
Indeed $`W_\chi-1=\chi(z-z')/(1+\chi z')`$, and
$`\beta R z=(1-z^2)z'/(1-(z')^2)`$. The square of $`R`$ is within the error bound. Thus at these primes the logarithm differs from
```math
\log\frac{1-\chi p^{-1-s}}{1-\chi p^{s-1}}
```
by an absolutely summable error uniformly, tending to zero at every fixed prime, uniformly over the unit directions.

For the other directions we need an estimate that is small in $`s`$ even if many primes divide $`F(v)`$. The same proof as (6)–(8) in the reflections note gives
```math
\|g_{p,s}-1\|_\infty
                 \ll\min(1,s\log p)\,p^{-1+4s}.                   \tag{4}
```
In fact the operator norm of $`(D_s-P_0)W_s`$ is bounded by a fixed multiple of $`\beta\sum_{j\ge1}R^j p^{\lfloor j/2\rfloor}\ll\beta p^{-1+4s}`$. The normalized eigenfunction is uniformly bounded and its eigenvalue bounded away from zero. Use (2) of that note and $`\beta\ll\min(1,s\log p)`$. The logarithm obeys the same estimate. At the fixed exceptional primes we just use uniform convergence to one.

Let $`\chi_v`$ be the primitive real Dirichlet character of the squareclass of $`F(v)`$, taking the trivial character for squares. For $`h(v)\le s^{-2}`$, the conductor $`q`$ and the nonzero integral value of $`F`$ have logarithms $`O_F(1+s^{-2})`$. Over primes dividing that value up to $`s^{-4}`$, the sum of (4) and the corresponding bound for the logarithmic quotient with $`\chi_v(p)`$ is $`O(s\log^2(1/s))`$ even by summing over integers. There are $`O_F(1+s^{-2})`$ larger divisors that are prime, each costing $`O(s^{4-16s})`$. Hence uniformly in the height range
```math
\log G_s(v)=
       \sum_{p\le X_s}
         \left(\log\frac{1-\chi_v(p)p^{-1-s}}{1-\chi_v(p)p^{s-1}}
                       -\log\frac{1-p^{-1-s}}{1-p^{s-1}}\right)+o(1).
                                                                    \tag{5}
```
The formula also covers negative values of the quartic, with the primitive character of the imaginary quadratic field.

## 3. An elementary separation estimate

For a nonprincipal real character $`\chi=\chi_v`$ of conductor $`q`$ and $`X\ge3`$, one has
```math
\sum_{p\le X}\frac{\chi(p)}p
                     \le \log\log(3q)+O(1).
```
Indeed $`0<L(1+1/\log X,\chi)\ll\log(3q)`$ by bounding the first $`q`$ terms absolutely and the remaining sum using periodic cancellation. Take the logarithm of the Euler product, discarding higher powers at cost $`O(1)`$. Replacing the first-power weight by the sharp $`1/p`$ up to $`X`$ costs $`O(1)`$ by the Chebyshev bound and partial summation, independently of $`q`$. With $`D_s=\exp(s^{-2})`$ in this paragraph only, Mertens' estimate gives
```math
\begin{split}
     \sum_{D_s<p\le X_s}\frac{1-\chi(p)}p
        &\ge \log\log X_s-\log\log(3q)-2\log\log D_s-O(1)\\
        &\ge 2\log(1/s)-O_F(1).
 \end{split}
```
All terms in the parentheses of (5) are nonpositive. Their negatives are at least $`(1-\chi(p))(p^s-p^{-s})/p`$, by expanding the logarithms in powers, since all $`1-\chi(p)^j\ge0`$. On the indicated prime interval $`p^s>e^{1/s}`$. This proves the nonsquare assertion of (1), while the trivial character in (5) gives the square case.

Consequently, for positive algebraic rank $`r`$, torsion order $`d`$, and regulator $`R_E`$ in the full canonical $`x`$-height, one has
```math
\boxed{\displaystyle
     B(s)=2\sum_{\substack{v\ {\rm primitive}/\pm,\ F(v)\ne0\\ h(v)\le s^{-2}}}
                e^{-\pi s h(v)}G_s(v)
                          \sim\frac{d}{\sqrt{R_E}}\,s^{-r/2}.}      \tag{6}
```
The number of competitors is $`O(\exp(2s^{-2}))`$, so all nonsquares together contribute $`o(1)`$. A split direction gives two rational points with that $`x`$-coordinate. The finitely many branch points, including infinity, have negligible total weight. The naive logarithmic height differs by $`O_E(1)`$ from the canonical $`x`$-height. The stated cutoff discards an exponentially small tail by Gaussian lattice counting. Poisson summation on the free point lattice gives (6). For an everywhere locally soluble but nontrivial torsor given by such a quartic there are no split directions, and the corresponding sum tends to zero.

## 4. A different operation gives a sign

Fix a rational nonbranch direction $`v`$. One can instead prescribe the following meromorphic factor for the two linear character terms of (3):
```math
\mathcal G_s(v)=
      \frac{L(1-s,\chi_v)}{L(1+s,\chi_v)}
       \prod_p\left[g_{p,s}(v)
                  \frac{1-\chi_v(p)p^{s-1}}{1-\chi_v(p)p^{-1-s}}\right].
```
Only the Dirichlet quotient is interpreted by continuation. The product in brackets converges absolutely and tends to 1 by (3) and the finitely many remaining primes. For nonprincipal $`\chi_v`$ the quotient tends to 1 by nonvanishing at one. For the trivial character it is the quotient of the Riemann zeta function on opposite sides of its simple pole. Therefore
```math
\lim_{s\downarrow0}\mathcal G_s(v)
                  =1-2\mathbf1_{\{F(v)\text{ a square}\}} .         \tag{7}
```
This sign is not an ordinary product of positive numbers. Equation (6) uses (1) instead and does not need (7).

## 5. Both products at the same finite cutoff

Suppose the normalized elliptic prime estimate
$`\sum_{p\le x} a_p\log p/\sqrt p\ll_E \sqrt x\log^2(2x)`$ holds, as in the usual explicit-formula consequence of elliptic RH. Assume also analytic rank equality. Define
```math
A(s)=\frac{\nu_\infty(s)}{4\zeta(2)^2}\prod_{p\le X_s}\nu_p(s).
```
Using (9)–(10) in [`ideal-reflections.md`](ideal-reflections.md),
```math
A(s)\sim \frac b{C_E}\,s^{-r}.              \tag{8}
```
For clarity, the prime estimate and partial summation bound the tail of the first-power logarithm of $`L(E,1+s)`$ after $`X_s`$ by $`O_E(X_s^{-s}\operatorname{poly}(s^{-1},\log X_s))`$. Higher powers and the zeta factor have tail $`O_E(X_s^{-2s}/s)`$ by absolute convergence and Hasse. The remaining product is uniformly absolutely convergent at zero. These bounds justify the common finite cutoff even as $`s`$ decreases.

Under finiteness of Sha, the full strong formula now has the equivalent form
```math
\lim_{s\downarrow0}\frac{B(s)^2}{A(s)}
                                      =|\mathrm{Ш}(E)|.                 \tag{9}
```
Only primitive integral directions and the given local eigenfunctions enter $`B`$, with no split test in its definition. Equation (9) needs an independent proof. The estimates here show that the functions select the rational fibers and the eigenvalues encode the analytic coefficient. They do not prove the normalization linking the two.
