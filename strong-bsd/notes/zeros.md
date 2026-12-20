# A finite matrix test with a half-dimensional alternative

This conditional reduction concerns the arithmetic leading coefficient alone. All higher Taylor coefficients below are computed from the modular form. The proposed arithmetic coefficient is inserted at just the one missing position. If the insertion is wrong, about half of the eigenvalues of an explicit sequence of real symmetric matrices are negative. If it is correct, all eigenvalues are positive under elliptic RH. Thus any independent argument ruling out the half-dimensional alternative would suffice.

There is no proof here of such an exclusion for the actual Selmer groups. The root and interpolation argument for the alternative uses classical analytic properties of the completion and does not require elliptic RH. The main steps have had an internal check.

## 1. The input and test

Use the October height convention, the full real period and all finite factors, as in [`asymptotic.md`](asymptotic.md). Write $`\alpha=\sqrt{N_E}/(2\pi)`$, $`\Lambda(E,z)=\alpha^z\Gamma(z)L(E,z)`$, and assume the rank formula and finiteness of Sha from the December manuscripts cited there. Put $`r=\operatorname{rank} E(\mathbb Q)`$, $`C=L^{(r)}(E,1)/r!`$. For $`j\ge1`$ take
```math
b_j=\frac{[s^{r+2j}]\Lambda(E,1+s)}{\alpha}.
```
This notation means coefficient extraction, with no extra factorial outside the brackets. These coefficients can be computed without $`C`$. For example the split Mellin integral gives
```math
b_j=\frac{2}{\alpha(r+2j)!}
       \int_0^\infty e^v v^{r+2j}
                  \sum_{k\ge1}a_k(E)e^{-k e^v/\alpha}\,dv.
```
All series and integral tails at fixed $`j`$ can be bounded using $`|a_k|\le2k`$.

For a positive number $`A`$ set
```math
F_A(z)=A+\sum_{j\ge1} b_j z^j,\qquad
      -x\frac{d}{dx}\log F_A(-x)=\sum_{j\ge1}p_j(A)x^j .
```
At matrix size $`m`$ take $`L=m^3`$ and the real symmetric matrix
```math
H_m(A)=\big(p_{2L+i+j}(A)\big)_{0\le i,j<m}.
```
Only finitely many coefficients are needed. Multiply by $`F_A(-x)`$ to get the triangular recurrence
```math
A p_j=(-1)^{j+1}j b_j-\sum_{k=1}^{j-1}(-1)^k b_k p_{j-k}.       \tag{1}
```
Use the arithmetic input
```math
A_m=\frac{\Omega_E R_E\prod_p c_p(E)}{|E(\mathbb Q)_{\rm tors}|^2}
          \frac{|\operatorname{Sel}_{m!}(E)|}
                    {(m!)^r\,|E(\mathbb Q)[m!]|}.                 \tag{2}
```
Let $`A_*`$ denote the BSD prediction. Kummer exactness and finiteness make $`A_m=A_*`$ for all sufficiently large $`m`$, without needing an effective bound on the last exceptional $`m`$.

**Finite precision.** Compute a symmetric rational matrix $`J_m`$ approximating $`H_m(A_m)`$ to entrywise absolute error at most $`2^{-m^5}`$ and add $`2m\,2^{-m^5} I`$ to it, giving $`B_m`$. This is an ordinary finite prescription. It can be impractically expensive. Under the supplied rank theorem the point lattice and the ranks can be found as in the December rank paper, lines 62122–62186. All remaining operations for each $`m`$ use finite descent, heights, periods, local factors, interval approximation and (1). The accuracy here is on the resulting entries. Higher precision may be needed on the inputs. The divisions occur by a positive computable number.

Write $`n_-(B)`$ for the number of strictly negative eigenvalues counted with multiplicity. Under the stated inputs and elliptic RH,
```math
\boxed{\quad
 \begin{array}{ll}
 C=A_*:& B_m>0 \text{ for all sufficiently large } m,\\[2pt]
 C\ne A_*:& n_-(B_m)=m/2+O_{E,A_*}(1).
 \end{array} \quad}                                               \tag{3}
```
In particular $`\liminf n_-(B_m)/m<1/2`$ is sufficient. An independent estimate by any fixed fraction below one half, even along a subsequence, would prove strong BSD.

## 2. Zeros and moments

The functional equation and the exact central order give
```math
F_C(s^2)=\frac{\Lambda(E,1+s)}{\alpha s^r}.
```
The quotient extends evenly across zero. Hence every $`F_A`$ is entire of order at most $`1/2`$. Its nonzero constant excludes a zero at the origin. Factor it as a genus-zero product over its zeros $`\zeta`$. With $`t=-1/\zeta`$ and multiplicities repeated,
```math
\sum |t|<\infty,\qquad
     F_A(-x)=A\prod_t(1-tx),\qquad p_j(A)=\sum_t t^j .           \tag{4}
```
The last equality follows by differentiating inside a disk about zero. For a real polynomial $`P(x)=\sum_{i<m}u_i x^i`$ the matrix form is exactly
```math
u^T H_m(A)u=\sum_t \big(t^L P(t)\big)^2 .       \tag{5}
```
A nonreal pair contributes twice the real part of a square. For $`A=C`$ elliptic RH makes all $`t`$ positive, with infinitely many distinct values, so (5) is positive for every nonzero $`P`$. The prescribed diagonal correction dominates the norm of the rounding error. This proves the first line of (3).

## 3. The roots for any wrong constant

Fix $`A\ne C`$, $`D=C-A`$. Solve
```math
\alpha^s\Gamma(1+s)L(E,1+s)/s^r=D .
```
By evenness and conjugation it suffices to analyze $`s=\sigma+iy`$, $`\sigma,y\ge0`$. In $`0\le\sigma\le1`$ the left side tends uniformly to zero as $`y\to\infty`$, by Stirling and polynomial growth of $`L`$ in fixed vertical strips, or by integration by parts in the completed Mellin integral. There are no roots for $`\sigma\to\infty`$ and bounded $`y`$, again by Stirling. For $`\sigma\ge1`$ take the logarithm $`g(s)`$ of the left side using the Euler product for its $`L`$ factor. In particular
```math
\Re g'(s)=\log(\alpha|s|)+O_E(1),\qquad
       g'(s)=\log(\alpha s)+O_E(|s|^{-1}+2^{-\sigma})
                       \quad(\sigma\to\infty).
```
These follow from the digamma estimate and absolute convergence of the logarithmic derivative, using any fixed line with $`\sigma>1/2`$ as a majorant for the decay. Thus for large $`y`$ there is exactly one $`\sigma(y)\ge1`$ on which $`\Re g=\log|D|`$. Indeed it increases from below that value to infinity as $`\sigma`$ increases. At $`\sigma=c y/\log y`$, Stirling gives
```math
\Re g(\sigma+iy)=(c-\pi/2)y+o(y).
```
It follows that $`\sigma(y)\sim\pi y/(2\log y)`$. Write $`g'=a+ib`$ along this curve. The real and imaginary derivatives there are
```math
\sigma'(y)=b/a\sim\pi/(2\log y),\qquad
 \frac{d}{dy}\Im g(\sigma(y)+iy)=(a^2+b^2)/a\sim\log y .
```
Consequently the successive solutions with argument $`\arg D\bmod 2\pi`$ are simple, with
$`y_j\sim 2\pi j/\log j`$ and $`y_{j+1}-y_j\sim 2\pi/\log j`$. These exhaust all large roots in the quadrant.

Squaring identifies the two opposite $`s`$ roots and leaves one conjugate pair per $`j`$. For the inverse roots of (4), outside a fixed finite list there are therefore exactly the pairs $`t_j,\bar t_j`$, where $`t_j=-1/(\sigma(y_j)+iy_j)^2`$ and
```math
\rho_j=|t_j|\sim (\log j/(2\pi j))^2,\qquad
 \frac{\rho_j-\rho_{j+1}}{\rho_j}\sim\frac2j,\qquad
 \arg t_j\sim\frac{\pi}{\log j}.                                 \tag{6}
```
For the middle asymptotic differentiate $`\log(\sigma(y)^2+y^2)`$, whose derivative is $`(2+o(1))/y`$, and use the spacing just proved. In particular only finitely many inverse roots are real, without any simplicity assumption on that finite set.

## 4. Real interpolation and the inertia

Keep the exceptional list without repetitions, storing a positive integer multiplicity for each node. Choose the start of (6) sufficiently late that all the exceptional moduli exceed every subsequent modulus. Let $`\mathcal T`$ contain the exceptional nodes and the first $`M`$ remaining pairs. Take $`d=|\mathcal T|`$ equal to $`m`$ or $`m-1`$, as required by parity, and first work in the leading $`d`$-by-$`d`$ block with the same exponent $`L=m^3`$.

Use the real interpolation coordinates
```math
y_t=t^L P(t)\quad(t\in\mathcal T).
```
They are arbitrary real coordinates at real nodes and arbitrary conjugate coordinates at conjugate pairs. The inverse exists by interpolation at distinct nonzero nodes. In the norm $`\sum |y_t|^2`$ the part of (5) on this list has all eigenvalues of absolute value at least one. Each distinct conjugate pair contributes one positive and one negative direction, since $`2\Re(y^2)=2(\Re y)^2-2(\Im y)^2`$. The other nodes contribute only positive directions.

We bound all errors in these coordinates. By (6) the minimum separation in the list is $`\gg_{E,A}m^{-3}`$, using radial differences for distinct pairs and the argument for the two points of one pair. The minimum modulus is $`\gg_{E,A}m^{-2}`$, and the largest modulus is bounded. Hence the ordinary Lagrange polynomials $`\ell_t`$ have coefficient norms and suprema on the disk containing the nodes bounded by $`\exp(O_{E,A}(m\log m))`$, by multiplying their linear factors. For every omitted node $`x`$, (6) gives $`|x/t|\le1-c/m`$ for every selected $`t`$, with some $`c>0`$. Therefore
```math
x^L P(x)=\sum_{t\in\mathcal T}y_t (x/t)^L\ell_t(x)
       \ll \|y\|\,|x|\exp(-c' m^2+O_{E,A}(m\log m)).
```
Here we retained one factor $`x/t`$ for summability and absorbed a polynomial in $`m`$ in the last error. By (4) the omitted part of (5) has norm tending to zero. For the numerical errors the inverse transformation has operator norm at most
$`\exp(O_{E,A}(m^3\log m))`$, using $`P=\sum_t t^{-L}y_t\ell_t`$.
Thus after this congruence the full numerical perturbation has norm at most
```math
3m\,2^{-m^5}\exp(O_{E,A}(m^3\log m))=o(1).
```
Neither perturbation changes the inertia for large $`m`$. The block has $`M+O_{E,A}(1)`$ negative directions. If $`d=m-1`$, interlacing adds at most one. This proves the second line of (3).

## 5. An unshifted version

Even the forms with entries $`p_{2+i+j}`$ have a positive proportion of negative directions if $`A\ne C`$. This time an interpolation argument uses some of the available degree for damping. Write the large pairs as in (6), reindexing them from 1 and absorbing any fixed earlier ones into the head. For all large $`M`$ and $`M/4\le j\le M/2`$, the Lagrange polynomials on the head and the first $`M`$ pairs obey
```math
\sup_{|x|\le\rho_{M+1}} |\ell_{t_j}(x)|\le e^{C_1 M}.
```
Indeed for distinct large indices (6) gives
```math
|\rho_j-\rho_k|\gg\max(\rho_j,\rho_k)\frac{|j-k|}{\max(j,k)}
```
by multiplying the bounds $`\rho_{l+1}/\rho_l\le1-1/l`$ beyond a fixed index. Each factor for $`k\ne j`$ is bounded by $`C_2 M/|j-k|`$, with two factors per pair. Their product is at most $`((C_2 M)^{M-1}/((j-1)!(M-j)!))^2`$. The partner at $`j`$ costs $`O(\log M)`$ and the fixed head a bounded factor.

For each such $`j`$ prescribe $`t_j P(t_j)=i v_j`$, $`v_j`$ real, with conjugate prescriptions and all the other selected values zero. Multiply each Lagrange summand for node $`t`$ by $`(x/t)^{\lceil C_3 M\rceil}`$, preserving the interpolation. At omitted nodes $`|x/t|\le1/2`$ for the active summands by (6), so a fixed sufficiently large $`C_3`$ makes the tail norm $`o(1)`$ as before. The selected part of (5) with $`L=1`$ is $`-2\sum v_j^2`$. The required degree is $`O(M)`$. This proves the asserted positive proportion by taking $`M`$ a sufficiently small fixed fraction of $`m`$. The argument also tolerates the rounding in §1. In particular bounded negative index for the infinite unshifted Hankel form is enough.

## 6. A scalar test on a short grid

The following alternative was developed with a separate calculation. For real $`x`$ set
```math
\mathcal L_A(x)=F_A'(x)^2-F_A(x)F_A''(x).
```
At the true constant this is nonnegative by the real-rooted product (4), first away from its zeros by logarithmic differentiation and then by continuity. There is the useful exact linear relation
```math
\mathcal L_A(x)=\mathcal L_C(x)-(A-C)F_C''(x).      \tag{7}
```
If $`A\ne C`$, eventual nonnegativity as $`x\to-\infty`$ is already impossible. Indeed $`F_A`$ tends there to $`A-C`$ by the gamma decay. Nonnegativity would make $`\log|F_A|`$ concave on a negative ray. At the infinitely many zeros of $`F_C`$ there it has the same finite value. Three ordered points of that value would force equality with the constant chord between the outer ones, contradicting nonconstancy.

Here is a finite, robust version. For large integer $`T`$ use $`A_T`$ from (2). Compute the coefficients through degree $`T^2`$ of $`F_{A_T}`$ with error at most $`2^{-T^4}`$ each, including the arithmetic constant. Call the resulting rational polynomial $`f_T`$. Take $`L=\lceil\log_2 T\rceil`$, and a uniform rational grid of $`1+L^{13}`$ points in $`T-L\le t\le T+L`$. Then for all sufficiently large $`T`$ in the case $`C=A_*`$ the following inequalities hold on the entire grid,
```math
(f_T'^2-f_T f_T'')(-t^2)\ge-2^{-5T}.              \tag{8}
```
If $`C\ne A_*`$, for every sufficiently large $`T`$ at least one inequality fails.

Here are details of the resolution needed in (8). Put $`G=F_C`$. On $`|z|=4T^2`$ the growth of the completed function is bounded by $`\exp(O_E(T\log T))`$ by the functional equation, Stirling and fixed-strip polynomial growth. Cauchy's estimate gives error $`\exp(-c T^2)`$ in the first three derivatives and the value on the grid interval for the global Taylor truncation. Rounding the coefficients costs at most $`2^{-T^4}\exp(O(T^2\log T))`$ in each of these quantities. The $`A_T`$ are bounded, so the error in the scalar inequality is $`o(2^{-5T})`$.

There is a $`t`$ within 1 of $`T`$ with
```math
|G(-t^2)|\ge T^{-C_4}e^{-\pi T/2}
```
for a fixed $`C_4`$. To see this, use the square $`1\le\Re w\le3,\ |\Im w-T|\le1`$. The absolute Euler product gives a uniform positive lower bound for $`|L(E,2+iT)|`$. The maximum on the three sides other than the left is $`O_E(T^{C_5})`$. Subharmonicity of the log modulus and harmonic measure $`1/4`$ for each side at the center give a lower bound $`T^{-O_E(1)}`$ for the maximum on the left. Stirling gives the assertion.

On both sides of this central interval find two distinct ordinates of zeros of the completion, using separated subintervals of $`[T-L,T-L/2]`$ and of $`[T+L/2,T+L]`$. This uses the usual zero count with error $`O_E(\log T)`$ and elliptic RH. Indeed each fixed positive fraction of either interval contains order $`(\log T)^2`$ zeros counted with multiplicity. Choose critical points of $`G`$ by Rolle's theorem between the corresponding zeros on each side, in the variable $`x=-t^2`$. On the resulting interval $`[a,b]`$ of length $`W\asymp T\log T`$ there is a zero and the large value just found, and $`G'(a)=G'(b)=0`$. Put $`H=\max_{[a,b]}|G|`$. The mean value theorem gives some $`|G'|\ge H/W`$, hence values of $`G''`$ of both signs, each with magnitude at least $`H/W^2`$.

To see that these signs are captured, approximate $`G`$ on the whole window in $`x`$ by its local Taylor polynomial at $`-T^2`$ of degree $`D=\lceil K(\log T)^2\rceil`$. On a disk of radius $`10TL`$, the square root has imaginary part of absolute value $`T+O(\log T)`$ and real part $`O(\log T)`$. The same analytic bounds give
```math
\max |G|\ \le\ \exp(-\pi T/2+O_E((\log T)^2))
```
there, reflecting to the right half-plane as needed. Cauchy's bounds therefore give error $`o(H/W^3)`$ through three derivatives on the window for sufficiently large fixed $`K`$. Markov's polynomial inequality iterated on $`[a,b]`$ yields
```math
\sup_{[a,b]}|G^{(j)}|\ll D^{2j}H/W^j
                           \qquad (1\le j\le3).
```
Each required sign of $`G''`$ therefore persists with magnitude at least $`H/(2W^2)`$ on a one-sided interval of length $`\gg W/D^6`$. The grid spacing in $`x`$ is $`O(W/L^{13})=o(W/D^6)`$. At these two samples $`|\mathcal L_C|\ll D^4 H^2/W^2`$, while $`H\le T^{O_E(1)}e^{-\pi T/2}`$ by the vertical strip bound. If (8) holds, (7) at both signs implies
```math
|A_T-C|\ll D^4 H+2^{-5T}W^2/H
                       \le T^{O_E(1)} e^{-\pi T/2}.
```
This proves the dichotomy since $`A_T`$ stabilizes. It also explains why computing a small number of finite instances to high precision does not prove equality.

## 7. Model checks

For a separate exact test take $`F_A(z)=A-1+\sinh(\sqrt z)/\sqrt z`$. The true value for this model is $`A=1`$, whose inverse roots are $`1/(\pi j)^2`$ for $`j=1,2,\ldots`$. The shifted Hankel tests gave these negative indices, without numerical rounding.

| $`A`$ | $`m=1`$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 1 | 1 | 2 | 2 | 3 | 3 | 4 |
| $`1/2`$ | 0 | 1 | 1 | 2 | 2 | 2 | 3 |

For reproduction, with $`A=a/b`$ I used (1) on the integers $`P_j=(3j)!\,a^j p_j`$. Each recurrence multiplier after pulling out $`b a^{k-1}`$ is $`(3j)!/((3j-3k)!(2k+1)!)`$, an integer for $`k\ge1`$. I cleared denominators in the matrix by multiplying every entry of index $`j`$ by $`a^j`$ and one common factorial, which is positive diagonal congruence up to a positive scalar. Fraction-free elimination gave the signs of all leading principal minors. None vanished. These checks test the moment recurrence and inertia calculation on a model, separate from the elliptic theorem.

**Status.** The dichotomies (3) and (8) are deductions conditional on the indicated inputs. The uncontrolled assertion is a bound on the actual matrices or the actual scalar tests using (2). The rank and finiteness inputs alone do not give that bound.

## 8. A single scalar test without any noncentral zero hypothesis

There is a shorter test if only equivalence to the arithmetic assertion is wanted. This uses a confluent form of the Pick inequality suggested by a separate calculation. Set
```math
z=(1+iT)^2,\qquad y=\Im z=2T,\qquad
        Q(f)=\big(\Im(\overline{f(z)}f'(z))\big)^2
              -y^2 |f(z)f''(z)-f'(z)^2|^2 .
```
Use precisely the rational polynomial $`f_T`$ of §6, now at this one Gaussian integer. With the rank formula, finiteness and classical modularity inputs alone,
```math
\boxed{\quad C=A_*
        \quad\Longleftrightarrow\quad
         Q(f_T)\ge-2^{-10T}\quad
                  \text{for arbitrarily large integers }T.\quad}    \tag{9}
```
In the forward implication the test passes for every sufficiently large $`T`$. Each finite test uses rational arithmetic after the coefficient approximations.

To see the origin of this test, if $`G=F_C`$ has only real zeros, (4) gives
```math
|(G'/G)'(z)|\le\sum_\zeta |z-\zeta|^{-2}
                        =-\Im(G'/G)(z)/y.
```
This implies $`Q(G)\ge0`$. On our prescribed sequence of points there is a direct argument without the real-zero hypothesis. At $`s=1+iT`$ the function $`h(s)=\log G(s^2)`$ exists locally since $`L(E,2+iT)`$ is in the region of absolute convergence. By the Euler product and Stirling,
```math
|G(z)|\asymp_E T^{3/2-r}e^{-\pi T/2},\qquad
   h'(s)=\log T+O_E(1),\qquad h''(s)=O_E(1).
```
Thus for $`Z=G'/G`$, with derivatives now in $`z`$,
```math
Z=\frac{h'}{2s}=-\frac{i\log T}{2T}+O_E(T^{-1}),\qquad
    Z'=\frac{h''}{4s^2}-\frac{h'}{4s^3}=O_E(T^{-2}).
```
Consequently $`Q(G)=|G|^4((\Im Z)^2-y^2|Z'|^2)>0`$ at all sufficiently large $`T`$.

For the reverse implication $`F_A=G+A-C`$ and the two derivatives of positive order are unchanged. If $`Q(F_A)\ge-\epsilon`$, the triangle inequality gives
```math
|F_A|(y|G''|-|G'|)\le y|G'|^2+\sqrt\epsilon .
```
Now $`y|G''|/|G'|=y|Z+Z'/Z|\sim\log T`$. Taking $`\epsilon=2\cdot 2^{-10T}`$ shows $`|A-C|=O_E(|G|)`$. The polynomial truncation and rounding proof of §6 applies on these points as well, with error $`o(2^{-10T})`$ on the test. Stabilization in (2) completes the proof.

**Precision forced by this inequality.** One can sharpen the estimate. Write $`G=|G|w`$ with $`|w|=1`$, $`d=(A-C)/|G|`$. Divide $`Q(F_A)`$ by $`|G|^4|Z|^2`$. The result is
```math
\left(\Im((1+dw)Z/|Z|)\right)^2
   -\left|\frac{y}{|Z|}\left(d w Z^2+(w^2+dw)Z'\right)\right|^2 .
```
The allowed negative tolerance tends to zero even in these units. For bounded $`d`$ the first term is bounded and the modulus in the second is $`|d|y|Z|+O_E(1/\log T)`$. Hence a passing test implies $`d=O_E(1/\log T)`$. For $`d=u/\log T`$ with bounded real $`u`$, the expression tends to $`1-u^2`$ uniformly on compact $`u`$-intervals. Thus the unrounded admissible interval has endpoints
```math
C\pm(1+o(1))\,|G((1+iT)^2)|/\log T .
```
It is an interval because the expression is a quadratic polynomial in $`d`$ with strictly negative leading coefficient for all large $`T`$. This test has low dimension, but it requires an exponentially precise comparison of the arithmetic and analytic constants. The argument gives no reason from finite descent alone for the arithmetic value to lie in that interval.
