# Integral comparisons for three curves

> [Check of the symbol identities](symbols-audit.md). An integral congruence does not control the real logarithm of a lift. The transfer result requires a fixed polynomial as the prime varies.

This is a finite calculation, independent of the strong BSD formula. It tests the real modular symbols against the actual rational point denominators in the integral augmentation quotient. It neither computes Sha nor proves that the comparison holds for all conductors.

## 1. The tested equality

For $`q`$ prime let $`C=\mathbb F_q^\times`$ and $`J`$ be the augmentation ideal of $`\mathbb Z[C]`$. If $`u\in C`$, write $`[u]`$ for the corresponding group element and put $`\delta(u)=[u]-[1]`$. The map
```math
u_1\otimes\cdots\otimes u_r\longmapsto
                 \prod_{i=1}^r\delta(u_i)\pmod {J^{r+1}}
```
is multilinear because $`\delta(uv)=\delta(u)+\delta(v)+\delta(u)\delta(v)`$. It identifies $`C^{\otimes r}`$ with $`J^r/J^{r+1}`$. In fact for a generator $`t`$ set $`x=[t]-1`$. In $`\mathbb Z[x]/((1+x)^{q-1}-1)`$ the class of $`x^r`$ generates this quotient and has order $`q-1`$. The least nonzero coefficient of any polynomial multiple of the defining relation is divisible by $`q-1`$.

In the notation of [`rational.md`](rational.md) use the displayed rational points, the rigidification of §4 and the sign convention of §2. The curves have trivial finite component groups since the minimal discriminant equals the prime conductor in each case. Use $`b=1`$ and lifts normalized at all finite places, which exist by the integral norm on the connected models. Write $`\mathcal R_q^\circ`$ for the tensor in (3) of that note, viewed in the augmentation quotient. The signs of the lifts are immaterial after multiplication by 2. The tested formula is
```math
\begin{aligned}
       \Theta_q&=\sum_{a=1}^{q-1}2S(a/q)[a]\in J^r,\\
       \Theta_q&=(-1)^{r+1}2\mathcal R_q^\circ
                                      \pmod {J^{r+1}}.             \tag{1}
 \end{aligned}
```
The multiplier of the specified determinant is tested as **one** after extracting the displayed sign and 2. This choice is a test hypothesis. No value of the order of Sha is used by the program. The points are fixed, so (1) is a statement about those lists, with no saturation step needed.

All three equations have the shape $`y^2+y=x^3+B x^2+C x+E_0`$. The labels indicate the conductors and the tested ranks.

| $`N`$ | $`r`$ | $`(B,C,E_0)`$ | Points | Primes $`q`$ | Passed | Nonzero in $`J^r/J^{r+1}`$ |
|---:|---:|---|---|---|---:|---:|
| 37 | 1 | $`(0,-1,0)`$ | $`(0,0)`$ | $`7\le q\le151,\ q\ne37`$ | 32 | 31 |
| 389 | 2 | $`(1,-2,0)`$ | $`(0,0),(1,0)`$ | $`7\le q\le199`$ | 43 | 43 |
| 5077 | 3 | $`(0,-7,6)`$ | $`(1,0),(2,0),(0,2)`$ | $`7\le q\le151`$ | 33 | 31 |

## 2. Certifying the modular-symbol inputs

The denominator bound can be obtained as follows. The discriminants and point counts are computed on the displayed minimal models. For each possible rational prime isogeny degree
```math
2,3,5,7,11,13,17,19,37,43,67,163
```
from Mazur's theorem, at least one good prime $`p\in\{2,3,5,11\}`$ distinct from the degree gives a Frobenius polynomial $`X^2-a_pX+p`$ with no root modulo that degree. The program checks this by enumeration. Thus there is no rational invariant line and hence no rational prime-degree isogeny. Any isogeny to another curve over $`\mathbb Q`$ with noncyclic kernel factors through a multiplication map after removing a full subgroup $`E[n]`$. Removing the maximal such subgroup leaves a cyclic kernel, necessarily trivial by the preceding check. The curves are therefore themselves isomorphic to their optimal quotients. At these squarefree levels the Manin constant is $`\pm1`$ by Česnavičius, Theorem 1.2, https://arxiv.org/pdf/1703.02951.

For $`1\le t<N`$ the cusp $`t/N`$ is equivalent to infinity. Thus $`F(t/N)`$ is a period of the minimal differential, where $`F`$ is the primitive in [`fricke.md`](fricke.md). Adding the conjugate makes twice its real part a real period. The full real length is twice the positive primitive period in these three cases, so $`4S(t/N)`$ is integral.

For $`t'`$ inverse to $`t\bmod N`$, a matrix in $`\Gamma_0(N)`$ with first column $`(t,N)^{\mathsf T}`$ and second lower entry $`t'`$ gives
```math
4S(t/N)=\frac{4}{\Omega_E}\operatorname{Re}
           \left(F((t+i)/N)-F((-t'+i)/N)\right).
```
The program computes interval enclosures for these expressions with Arb at 96-bit working precision. The truncation at $`7N`$ in each series has error bounded by
```math
\frac{2e^{-14\pi}}{1-e^{-2\pi/N}}<2^{-45}
```
using $`|a_n|\le\tau(n)\sqrt n\le2n`$. Each series is enlarged by $`2^{-45}`$. The coefficients are built by point counting and the good and bad Hecke recursions. For the three real roots $`e_1>e_2>e_3`$ of $`x^3+Bx^2+Cx+E_0+1/4`$, the full real length is
```math
\Omega_E=\frac{2\pi}{\operatorname{AGM}
               (\sqrt{e_1-e_3},\sqrt{e_1-e_2})}.
```
The root enclosures come from dyadic bisection with exact integer signs. Every one of the $`36+388+5076=5500`$ intervals for $`4S(t/N)`$ contained exactly one integer. The program also checks that each recovered integer is **even**, so that $`2S(t/N)`$ is integral.

The program verifies the central vanishing separately. The image of the cusp zero relative to infinity is rational torsion by Manin–Drinfeld and thus zero by the exclusion of rational prime isogenies. In particular $`4F(0)/\Omega_E`$ is an integer. Fricke symmetry gives $`F(0)=(1+a_N)F(i/\sqrt N)`$. For 37 and 5077 the sign forces zero. For 389 an interval computed at $`i/\sqrt N`$, with the same truncation and tail bound, contains zero as its unique integer after multiplying by $`8/\Omega_E`$.

Finally each continued-fraction edge has a determinant-one matrix with bottom row $`(w,v)`$, oriented from its image of zero to its image of infinity. For $`w\not\equiv0\bmod N`$ its left coset has representative $`\left(\begin{smallmatrix}0&-1\\1&t\end{smallmatrix}\right)`$ with $`t\equiv v/w\bmod N`$. Its real integral in units of $`\Omega_E`$ is $`-\epsilon_N S(t/N)`$ by Fricke and the central vanishing. For $`w\equiv0`$ the integral is zero. The sign is fixed by $`-\epsilon_N=a_N=(-1)^r`$ on the models, and the required central vanishing was checked above. In the code the closing path values are exact quarter integers after certification. The earlier floating point estimates are used only as cross-checks.

## 3. Rational witnesses and the integral quotient

For each prime put $`h=\#E(\mathbb F_q)`$. We use a matrix $`V`$ with $`r`$ columns of integers, such that $`\delta=\det V>0`$ divides $`h`$. The column argument $`X_j=\sum_i V_{ij}P_i`$ satisfies $`q\mid d_{X_j}`$ in the notation of the rational lift, so $`X_j`$ reduces to the origin. These conditions suffice, with no requirement that the columns generate the whole relation lattice. Indeed the proof of (1) of the rational lift uses only integrality of the relation coefficients and of the prefactor $`h/\delta`$. Thus in $`J^r/J^{r+1}`$
```math
2\mathcal R_q^\circ=
       2\frac{h}{\delta}\det\big([w_{ij}]-[1]\big),\qquad
  w_{ij}=\frac{d_{X_j-S_i}d_{P_i-S_i}}{d_{X_j+P_i-S_i}d_{S_i}}\bmod q ,
                                                                    \tag{2}
```
where $`S_i=k_iP_i`$, $`k_i\in\{2,4,6\}`$, and both $`S_i`$ and $`S_i-P_i`$ avoid the origin after reduction. The entries in (2) use the positive absolute values from (5) of the rational lift. Replacing a residue by its negative adds an element killed by 2 in $`J/J^2`$, so the factor 2 suffices. All group operations on the original rational points and denominator computations use GMP exact arithmetic.

The program first obtains the witnesses from a fixed table of rational points. For rank one it uses the single column $`h`$. For ranks two and three it enumerates rational combinations with coefficients of absolute value at most 42 and 14, respectively, up to simultaneous negation. Only the witness conditions above matter for verification.

To check ideal membership directly in the integral group ring, let $`t`$ generate $`C`$. A vector of coefficients $`a`$ belongs to $`J`$ precisely when its sum vanishes. In that case one can solve $`a_x=b_{tx}-b_x`$ in integers by partial sums around the cycle. All solutions differ by a constant. Thus $`a\in J^k`$, $`k\ge2`$, precisely when an integral solution $`b`$ of sum zero exists and that solution belongs to $`J^{k-1}`$. This gives the test in the program. The loop uses 128-bit integers. It also tests all divisors of $`q-1`$ in increasing order for annihilation to obtain the exact order of the class.

For an additional check, use the quotients of prime order $`\ell\in\{3,5,7,11,13\}`$ with $`\ell>r,\ \ell\mid q-1,\ \ell\nmid h`$. For an exponent $`\lambda:C\to\mathbb F_\ell`$ on such a quotient, (1) implies
```math
\sum_a 2 S(a/q)\lambda(a)^r =
        (-1)^{r+1}2r!\,\frac{h}{\delta}\det(\lambda(w_{ij}))\pmod\ell .
```
This follows by expanding $`(1+x)^{\lambda(a)}`$, using the vanishing lower coefficients. The program evaluates the products of augmentation differences on both sides in the group algebra of the quotient, multiplying to degree $`\ell-1`$ by a fixed nonzero first-degree class. Reading the identity coefficient then recovers a common nonzero multiple of the two sides. In these 75 tests 59 comparisons were nonzero and 16 vanished on both sides. These quotients are checks of the same data and should not be added to the number of independent prime cases.

## 4. What the computed orders imply

If a fixed integer $`z`$ can multiply the right side of (1) and still give all the tested identities for a given row, then $`z-1`$ annihilates every tested class. Conversely that condition suffices for the tested identities. Thus $`z\equiv1`$ modulo the least common multiple of the recorded orders.

| $`N`$ | Modulus for $`z`$ |
|---:|---:|
| 37 | 4927924472070600 |
| 389 | 832745376047944005847200 |
| 5077 | 1642641490690200 |

The comparison is finite. It does not show that a single integer works at all primes, or that the real ratio $`C_E/(\Omega_E\operatorname{Reg}_E)`$ must be an integer fitting these congruences. In particular the real ratio does not enter the interval reconstruction of the symbols.

## 5. Reproduction

The source is [`moment-check.cc`](../checks/moment-check.cc). It includes [`fricke-check.cc`](../checks/fricke-check.cc) and [`rational-check.cc`](../checks/rational-check.cc). I used GCC 16.2.1, FLINT 3.6.0 with Arb and GMP 6.3.0. The run used C++20, optimization level two and the undefined-behavior sanitizer with recovery disabled. The data in [`finite-tests.tsv`](../checks/finite-tests.tsv) give the 108 witnesses. Vector entries inside each tab-separated field are comma-separated. The relation matrix is stored by columns and the torus residues by rows. The index in the table is $`h/\delta`$. The order refers to the class **with** the factor 2. These calculations rely on the stated theorems, software and arithmetic conventions. They are not formal proofs in Lean.

**Separate check of the saved table.** A second implementation checked the rational coordinates with $`Y=2y+1`$, counted the finite points, recomputed the matrix determinants, verified every column denominator and independently recovered all the residues. It evaluated the 8,906 symbols for the table numerically at the two cusps with height $`1/(q\sqrt N)`$, without continued-fraction paths. Finally it checked the identities and class orders by reducing Taylor coefficients modulo the relation $`(1+x)^{q-1}-1`$ by successive integer division. All 108 rows passed. The direct Fourier evaluation in this separate check is numerical. The interval argument of §2 supplies the certification in the main implementation.

**Relation to the literature.** One should distinguish the analytic and algebraic versions of the generalized Perrin-Riou conjecture. Burns, Kurihara and Sano make this distinction in §§3–4 of https://arxiv.org/pdf/2103.11535. Their Theorem 4.1 assumes their Hypothesis 2.2 and the algebraic generalized Perrin-Riou conjecture. Their Lemma 3.5 uses BSD in comparing the two versions. Invoking this conditional route as a proof of the real comparison here would leave those inputs unresolved. The finite calculations above use their own normalization throughout and do not appeal to that theorem.
