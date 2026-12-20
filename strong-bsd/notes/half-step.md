# An exact half-step ratio and its real boundary value

Use the notation and good primes of [`joint-reflections.md`](joint-reflections.md). The local quantities there are the values $`H_p(q)=h(\sqrt p)`$ and $`K_p(\sqrt q)=J(\sqrt{pq})`$ at the split and residue specializations. They have a common scalar normalization. We eliminate it exactly using the series of [`q-hahn.md`](q-hahn.md) and an elementary change of orthogonality measure. The argument for the global limit assumes the rank and elliptic zero assertions of the pinned release.

For $`u>0`$, with meromorphic cancellation understood, the result is
```math
\frac{K(u)}{H(u)}=
 \prod_{j\ge0}
    \frac{\zeta^S((4j+4)u)}{\zeta^S((4j+2)u)}
    \frac{\zeta^S(2+(4j+4)u)}{\zeta^S(2+(4j+2)u)}
    \frac{L^S(E,1+(2j+2)u)}{L^S(E,1+(2j+1)u)}.                   \tag{1}
```
Write $`C^S=C_E\prod_{p\in S} L_p(E,1)^{-1}`$. As $`u\downarrow0`$,
```math
\boxed{\displaystyle
 \frac{K(u)}{H(u)}\tan\!\left(\frac{\pi}{4u}\right)
    \sim \sqrt{\frac{2}{C^S\zeta^S(2)}}\,
          \left(\frac{\pi}{2u}\right)^{r/2}
           \prod_{p\in S}\left(\frac{\pi}{4u\log p}\right)^{1/2}.}   \tag{2}
```
In particular (1) has genuine poles at $`u=1/(4j)`$ for $`j\ge1`$ and zeros at $`u=1/(4j+2)`$ for $`j\ge0`$. The regulator and the order of Sha are absent from the proof.

## 1. Reducing the ratio to one value

Fix $`p\notin S`$, and put $`\eta=1/\sqrt p`$, $`\lambda=\eta^2`$, $`a=a_p/\sqrt p`$, $`P(v)=1-\eta a v+\lambda v^2`$. Let $`0<q<1`$, $`t=\sqrt q`$. Denote the finite product $`\prod_{j=0}^{n-1}(1-bq^j)`$ by $`(b;q)_n`$, with the usual infinite and multiple-argument versions. The explicit solution has
```math
h(x)=\frac{g(x)}{Z\,D(x)},\qquad
 D(x)=(\lambda q x^2,\lambda q^3/x^2;q^2)_\infty,\qquad
 g(x)=\sum_{n\ge0}T_n(\eta x,\eta q/x;q)_n,\quad T_0=1.
```
In particular $`g(1/\eta)=1`$. Evaluate $`J(t/\eta)`$ at its reflected argument $`x=\eta t`$. The factor $`1-\lambda q/x^2`$ cancels the first factor of $`D(1/x)`$, and its product with $`h(x)`$ vanishes. Thus (3) of the joint note gives
```math
\frac{K_p(t)}{H_p(q)}=
    \frac{(q,\lambda^2 q^3;q^2)_\infty}
         {(q^2,\lambda^2 q^4;q^2)_\infty}
         \frac{1-\lambda^2 q}{1-\lambda q}\,g(1/(\eta t)).        \tag{3}
```
The factors $`Z`$ cancel identically. We will show
```math
(1+\lambda q)g(1/(\eta t))=
      \prod_{j\ge0}\frac{P(q^{j+1/2})}{P(q^{j+1})}.               \tag{4}
```

## 2. A polynomial measure calculation

Here is a self-contained proof of the connection formula used in (4). Initially take $`q>0`$ small and real parameters $`A,B,C`$ of absolute value less than $`1/10`$. Define monic polynomials $`r_n^B(y)`$ by $`r_{-1}=0,\ r_0=1`$ and
```math
\begin{split}
 y r_n^B &=r_{n+1}^B+d_n r_n^B+b_n r_{n-1}^B,\\
 d_n&=(A+B+C)q^n+ABC\big(q^{n-1}-(1+q^{-1})q^{2n}\big),\\
 b_n&=(1-q^n)(1-ABq^{n-1})(1-ACq^{n-1})(1-BCq^{n-1}).
 \end{split}
```
Set $`b_0=0`$. Use the probability measure $`I_B`$ given by the first vector of the bounded real symmetric tridiagonal matrix with diagonal $`d_n`$ and off-diagonals $`\sqrt{b_{n+1}}`$, starting at $`n=0`$. Its support lies in $`[-6,6]`$ by the row sums. Applying $`r_n^B`$ to the first vector gives $`\sqrt{b_1\cdots b_n}`$ times vector $`n`$ by induction. Thus the polynomials are orthogonal with squared norms
```math
N_n=(q,AB,AC,BC;q)_n .
```
The support is infinite since all these norms are positive.

Write $`L_v(y)=1-vy+v^2`$. We claim
```math
L_B\,dI_B=(1-AB)(1-BC)\,dI_{qB}.                         \tag{5}
```
For $`B\ne0`$, direct substitution into the recurrence gives
```math
r_n^B(B+B^{-1})=B^{-n}(AB,BC;q)_n,\qquad
   \kappa_n=\frac{(1-ABq^n)(1-BCq^n)}B .
```
Here $`\kappa_n`$ is the ratio of consecutive evaluations from $`n`$ to $`n+1`$. The monic polynomials
```math
\frac{r_{n+1}^B-\kappa_n r_n^B}{y-B-B^{-1}}
```
are orthogonal for $`L_B\,dI_B`$ by cancellation of the denominator against the weight. Their squared norms in that measure are $`B\kappa_n N_n`$, by pairing with their monic leading term. Comparing the subleading coefficients and the norm ratios gives new recurrence coefficients $`d_{n+1}+\kappa_{n+1}-\kappa_n`$ and $`b_n\kappa_n/\kappa_{n-1}`$ for $`n\ge1`$ in the second expression. Substitution replaces $`B`$ by $`qB`$ in the original formulas. The mass is $`B\kappa_0`$, proving (5) by compact moment determinacy. The zero parameter follows directly.

For a further small parameter $`F`$, we obtain
```math
\int r_n^B\,dI_F=F^n(B/F,AC;q)_n.                         \tag{6}
```
Indeed the left side is a polynomial in $`F`$ of degree at most $`n`$. To evaluate the first moment functional on a polynomial of degree $`n`$, expand by the recurrence for $`r_j^F`$ and retain the coefficient of $`r_0^F`$. A level step costs degree one in $`F`$ and a down step degree two, paired with an up step of degree zero. By (5) there are zeros at $`F=q^jB`$ for $`0\le j<n`$, since the density then is a polynomial of degree $`j`$. To find the multiplier evaluate the moment polynomial at $`F=1/A`$ for $`A\ne0`$. Now $`b_1=0`$, so the functional is evaluation at $`d_0=A+A^{-1}`$. By symmetry the value is $`A^{-n}(AB,AC;q)_n`$, proving (6) for nonzero $`B`$ and then by continuity. This calculation uses only the polynomial recursion at the large parameter.

Iterate (5) and let the shifted parameter tend to zero. The measures converge weakly by continuity of moments on the common compact interval. The factor products converge uniformly there. Thus with
```math
W(y)=\prod_{j\ge0}\frac{L_{B q^j}(y)}{L_{F q^j}(y)},\qquad
        c=\frac{(AB,BC;q)_\infty}{(AF,FC;q)_\infty},
```
we have $`W\,dI_B=c\,dI_F`$. By (6) the corresponding orthogonal expansion is
```math
\frac{W(y)}c=\sum_{n\ge0}
                \frac{F^n(B/F,AC;q)_n}{N_n}r_n^B(y).              \tag{7}
```
For the applications below $`q`$ may first be taken so small that $`|F|<1/20`$. On $`|y|\le7`$ the recurrence bounds the polynomials by $`12^n`$, and the products in the coefficients with fixed nonzero $`F,q`$ are bounded with $`N_n`$ bounded away from zero. The series is analytic in the disk and converges uniformly on the support. By orthogonality it equals $`W/c`$ there, since polynomials are dense. The support has a limit point in the disk, so equality holds also on $`[-2,2]`$.

## 3. Exact good-prime factor

Use $`A=-\eta t,\ B=\eta t,\ C=-\eta q,\ F=\eta q`$. Here $`c=1+\lambda q`$ by cancellation. We have
```math
N_n=(q,-\lambda q,\lambda q^{3/2},-\lambda q^{3/2};q)_n,
        \qquad T_n=(\eta q)^n r_n^B(a)/N_n
```
by the explicit recurrence of the series note. The two numerator parameters in (7) are $`1/t,\lambda q^{3/2}`$. Thus its right side is exactly $`g(1/(\eta t))`$, proving (4) first for small positive $`q`$. The normal convergence in the series note and $`|a|<2`$ give analytic continuation in $`t`$ to $`0<|t|<1`$. Consequently (3) becomes
```math
\boxed{\displaystyle
 \frac{K_p(t)}{H_p(q)}
  =\frac{(q,\lambda^2 q;q^2)_\infty}{(q^2,\lambda^2 q^2;q^2)_\infty}
            \prod_{j\ge0}\frac{P(q^{j+1/2})}{P(q^{j+1})}.}         \tag{8}
```
Taking products with $`q=p^{-2u},\,t=p^{-u}`$ proves (1) first for sufficiently large $`\Re u`$, then on $`\Re u>0`$ by the meromorphic continuation already proved in the joint note. The large-index tails are absolutely normally convergent there. In particular
```math
\lim_{u\downarrow0}\frac{\mathcal E_K(u)}{\mathcal E_H(u)}
        =\frac1{\sqrt{\zeta^S(2)}}.                                \tag{9}
```
Indeed the logarithm of the second Pochhammer quotient at $`p`$ is $`-\sum_{k\ge1}\lambda^{2k}q^k/(k(1+q^k))`$, dominated by a summable multiple of $`p^{-2}`$ and tending to $`\tfrac12\log(1-\lambda^2)`$.

## 4. Alternating factors

If $`f(v)`$ is positive for $`v>0`$, $`f(v)\sim c v^d`$ at zero, and $`\log(f(v)/(1-e^{-v})^d)`$ extends smoothly to zero and decays exponentially with its derivative at infinity, then
```math
\prod_{j\ge0}\frac{f((2j+1)h)}{f((2j+2)h)}
             \sim \sqrt{c}\,(2h/\pi)^{d/2}\quad(h\downarrow0).
```
For the smooth logarithm the sum is minus the derivative integrated over alternate intervals. Its limit is half the value at zero by approximation in $`L^1`$. For the removed factor the product is $`(e^{-h};e^{-2h})_\infty/(e^{-2h};e^{-2h})_\infty\sim\sqrt{2h/\pi}`$ by the classical limit of the $`q`$-gamma function at $`1/2`$, equivalently by the eta transformation.

All three global quotients in (1) use **even over odd**, so each requires the reciprocal of the displayed equivalent. For $`L^S(E,1+v)`$, positive for $`v>0`$ by the zero hypothesis and the positive Euler product far to the right, we have $`h=u,d=r,c=C^S`$. Its contribution is $`(C^S)^{-1/2}(\pi/(2u))^{r/2}`$. The zeta factors use $`h=2u`$. Remove the pole of $`\zeta(v)`$ by using the positive function $`f(v)=\zeta(v)(v^2-1)/(v^2+1)`$, with $`f(0)=1/2`$. Its logarithmic derivative is integrable at infinity, which suffices by the same argument in place of exponential decay. The removed factors give exactly
```math
\prod_{j\ge1}
   \frac{((2jh)^2+1)/((2jh)^2-1)}
        {(((2j-1)h)^2+1)/(((2j-1)h)^2-1)}
   =\tanh\!\left(\frac{\pi}{2h}\right)
                       \cot\!\left(\frac{\pi}{2h}\right)
```
by the sine and cosine products. For each omitted prime the extra factor $`1-p^{-v}`$ has $`d=1,c=\log p`$. Combining the reverse products with (9) gives (2).

As a check, adding a single good $`p`$ to $`S`$ multiplies the equivalent in (2) by
```math
\sqrt{\frac{\pi}{4u\log p}}\,
         \big[(1-p^{-2})P(1)\big]^{-1/2}.
```
This is exactly the reciprocal of (8) to leading order, since the logarithm of the last product in (8) tends to $`\tfrac12\log P(1)`$ by the same alternating calculation.

## 5. Arithmetic question

For the trivial pencil let $`\mathcal D(u)=\sum_{D\ {\rm split}} H(D)^{-u}`$ over reduced globally split divisors, using the maximal split choices at $`S`$. By the point lattice estimate of [`ideal-mean.md`](ideal-mean.md),
```math
\mathcal D(u)\sim\frac{d_E}{2\sqrt{R_E}}
                              \left(\frac{\pi}{2u}\right)^{r/2}.
```
Here $`d_E`$ is the rational torsion order. Thus (2) implies
```math
\lim_{u\downarrow0}
       \mathcal D(u)\frac{H(u)}{K(u)}
       \cot\!\left(\frac{\pi}{4u}\right)
       \prod_{p\in S}\left(\frac{\pi}{4u\log p}\right)^{1/2}
        =\frac{d_E}{\sqrt{R_E}}\sqrt{\frac{C^S\zeta^S(2)}8}.       \tag{10}
```
The target would evaluate this limit independently as
```math
\sqrt{\frac{\#\mathrm{Ш}(E)\ b\ \zeta^S(2)\ \prod_{p\in S} L_p(E,1)^{-1}}8},
           \qquad b=\Omega_E\prod_p c_p .
```
The local equations and (10) do not establish this last evaluation. In particular identifying a limit with the square root of a positive real number does not prove any integrality property for its square.
