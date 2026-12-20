# Squarefree moduli and a test at two primes

> [Check of the symbol identities](symbols-audit.md). An integral congruence does not control the real logarithm of a lift. The transfer result requires a fixed polynomial as the prime varies.

The comparison at a squarefree product in degree $`r`$ reduces to comparisons at products of at most $`r`$ of its primes. This is integral, including primes dividing $`r!`$. In rank two the new term for a pair of primes is a mixed determinant. At conductor 389 all 528 pairs in the specified range pass with multiplier one. These results concern a particular finite comparison. The real comparison remains open.

## 1. A symbol with the point-count factors

Use $`D,S,\Theta_M`$ as in [`augmentation.md`](augmentation.md). Work at positive rank. For squarefree $`M`$ prime to $`N`$, put $`C_M=(\mathbb Z/M)^\times`$, let $`J_M`$ be the integral augmentation ideal, and put $`h_p=\#E(\mathbb F_p)=p+1-a_p`$, $`h_M=\prod_{p\mid M}h_p`$. Write $`\pi_{M,d}`$ for projection and $`\nu_{d,M}`$ for the additive map taking each basis element to the sum of all lifts from $`d`$ to $`M`$. Thus $`\nu`$ is inflation in the Chinese remainder decomposition times the group sum on the omitted coordinates. Use
```math
A_M=\sum_{d\mid M}(-1)^{\omega(M/d)}\nu_{d,M}\Theta_d,
                    \qquad \Theta_1=0.                              \tag{1}
```
This choice matters away from the mixed term. For $`p\nmid dN`$ the good-prime Hecke identity gives
```math
\pi_{pd,d}\Theta_{pd}=(a_p-[p]-[p]^{-1})\Theta_d.
```
Indeed evaluate the primitive Hecke identity
$`a_p F(z)=F(pz)+\sum_{j\bmod p}F((z+j)/p)`$
at $`z=a/d`$, removing the one term whose numerator is divisible by $`p`$. The remaining sum is precisely the sum over the unit lifts.

Suppose $`\Theta_e\in J_e^r`$ at every $`e\mid d`$. Then
```math
\pi_{pd,d} A_{pd}\equiv -h_p A_d\pmod{J_d^{r+1}}.       \tag{2}
```
In the terms of (1) containing $`p`$ the factor on a degree-$`r`$ symbol acts by $`a_p-2`$. In the other terms the projected norm contributes $`p-1`$ with a minus sign. Their difference is $`-h_p`$. The maps $`\nu`$ preserve augmentation powers, which justifies doing this separately for each divisor.

## 2. The integral arithmetic side

Use the fixed lifts $`W`$ of [`rational.md`](rational.md). At each prime write $`H_p=E(\mathbb F_p)`$. Use the product presentation of $`\prod_{p\mid M}H_p`$ and the reduced lifts in the product of the Poincaré extensions. This defines
```math
R_M=\det\begin{pmatrix}d&t\\-c&u\end{pmatrix}\in J_M^r/J_M^{r+1}
                                                                    \tag{3}
```
with the blocks of (8) in [`symbols.md`](symbols.md). Here $`d`$ is the block diagonal matrix of the cyclic orders at the different primes, $`t`$ records the reductions of the points in those generators, $`c`$ gives the torus images of the lifted relations and $`u`$ gives the torus corrections of the point lifts. A torus element $`x`$ in the last $`r`$ rows is read as $`\delta(x)=[x]-1`$ modulo $`J_M^2`$. Thus each determinant term has precisely $`r`$ such factors. A relation column for $`p`$ has $`c`$ supported at $`p`$, using lifts supported there.

For clarity, $`t`$ and the kernel below use the original points $`P_a`$. In the normalized presentation take the block $`c`$ of (3) here to be $`b`$ times the original relation block and $`u`$ to be the original torus block multiplied by $`b`$ and corrected by the fixed torus translations, as in (3) of the rational lift note. This convention accounts for $`W_{ia}`$ lying over $`bP_a`$.

Equivalently, let $`U`$ be a positive basis matrix for the kernel of $`\mathbb Z^r\to\prod H_p`$. Exactly as for a single prime, the Schur complement identity in formal variables gives
```math
R_M=\frac{h_M}{\det U}\det\big(\delta(\operatorname{red}_M(WU)_{ij})\big).
```
Indeed $`d^{-1}tU`$ and $`h_M/\det U`$ are integral and the identity is an equality of integer polynomials before substitution. This proves independence of the presentation. In (3), projecting away $`p`$ kills the bottom entries of its relation columns, leaving the determinant of its diagonal block as a factor. Hence
```math
\pi_{pd,d} R_{pd}= h_p R_d.                  \tag{4}
```

## 3. How many primes have to be tested

Fix integers $`B,L`$ with $`B\ne0`$. At positive rank the following system is equivalent to its restriction to those divisors with at most $`r`$ distinct primes:
```math
\Theta_d\in J_d^r,\qquad B A_d\equiv (-1)^{r+\omega(d)} L R_d
                           \pmod {J_d^{r+1}}\qquad(d\mid M).       \tag{5}
```
The condition at 1 is vacuous. A factor $`B`$ used to clear denominators is never cancelled from a torsion group.

To see the assertion, split each group ring as $`\mathbb Z[1]\oplus J_p`$ and tensor over all $`p\mid M`$. The summands are indexed by their support, the set of factors where $`J_p`$ occurs. An element vanishing modulo $`J_d^{k+1}`$ on projection to every set of at most $`k`$ factors belongs to $`J_M^{k+1}`$. Indeed terms supported on more than $`k`$ factors are already in this ideal. The component of any smaller support is an alternating sum of projections to its subsets followed by inclusions, all preserving the stated ideal.

First apply this observation with $`k=r-1`$ to the raw $`\Theta`$, using the Hecke identity to descend. Thus all the symbols lie in their required power. Then apply it with $`k=r`$ to the difference in (5). Equations (2) and (4) show that its projection to a smaller support is $`(-1)^{\omega(M/d)}h_{M/d}`$ times the corresponding difference there. This proves (5) without any cyclicity assumption on the product.

## 4. The mixed component in rank two

For distinct odd primes $`p,q`$, the summand of $`J_{pq}^2/J_{pq}^3`$ supported on both factors is
```math
(J_p/J_p^2)\otimes(J_q/J_q^2)
          = C_p\otimes C_q\simeq \mathbb Z/g,\qquad g=(p-1,q-1).
```
Indeed its numerator is $`J_p\otimes J_q`$ and its denominator is the sum with a square on either side. The pure components are exactly the single-prime projections. Choose exponents $`e_p,e_q`$ in cyclic bases of the two groups. With $`D=2c_\phi`$ and even positive rank, (6) of the integral lift note proves $`\Theta_d\in J_d^2`$ at every modulus. The mixed component of $`A_{pq}`$ is
```math
m_{pq}=\sum_{a\in C_{pq}} D S(a/(pq))
                           e_p(a)e_q(a)\pmod g .                    \tag{6}
```
The single-prime transfers contribute nothing here, since each starts in degree two on its own factor.

Use the local two-by-two matrix
```math
T_p(i,j)=e_p\big(\operatorname{red}_p([h_p] W_{ij})\big).
```
No division by $`h_p`$ is used. The mixed component of $`R_{pq}`$ is
```math
\begin{aligned}
     r_{pq}={}&T_p(1,1)T_q(2,2)-T_p(1,2)T_q(2,1)\\
              &+T_q(1,1)T_p(2,2)-T_q(1,2)T_p(2,1)\pmod g.            \tag{7}
 \end{aligned}
```
To verify it, take the mixed part of the formal determinant in (3), choosing one bottom row at each prime. Its Schur complement multiplies each local row $`u_p+c_pd_p^{-1}t_p`$ by $`h_p`$. The result is the indicated row because multiplication by $`h_p`$ takes each lift to the torus. Both sides are integral polynomials, so this reasoning loses no factor, even when $`g`$ and the point counts have common primes.

Thus (5) at two primes requires just their individual tests and $`B m_{pq}=L r_{pq}\bmod g`$. For even $`L`$, changing the signs of any of the torus representatives in (7) has no effect on this equality.

## 5. Tests at conductor 389

Use the two points from [`finite-tests.md`](finite-tests.md) and its certified Manin paths. Here $`D=2,\ b=1`$. Use the point list as given without any saturation assumption. With $`B=1,\ L=2`$, (5) holds for every squarefree product of primes in
```math
\{p:7\le p\le151,\ p\text{ prime}\}.
```
This is a computer-assisted finite result relying on the modularity, Manin constant and integral lift arguments in these notes. Here is the verification.

* All 33 individual checks are among the rows of [`finite-tests.tsv`](../checks/finite-tests.tsv). In rank two (5) at a single prime has a minus sign.
* For each pair, [`mixed-check.cc`](../checks/mixed-check.cc) computes (6) by exact paths, and (7) by taking the point $`h_pP_j`$ in the denominator identity (5) of [`rational.md`](rational.md). The two alternating products use the row order in (7). The factor 2 kills all sign ambiguities. Each choice of cyclic basis is the first integer from 2 upwards generating the group.
* The program checked 2,724,604 terms for the pairs. All 528 comparisons $`m_{pq}=2r_{pq}\pmod g`$ passed. There were 412 zero classes and 116 nonzero classes. Of the latter, 96 distinguish the sign. The five columns in [`mixed-tests.tsv`](../checks/mixed-tests.tsv) give the two primes, $`g`$, $`m_{pq}`$, and $`2r_{pq}`$. For instance $`p=7,q=19`$ gives $`4=4\bmod6`$.
* The mixed tests and the individual tests suffice by §§3–4. Thus the 8,589,934,591 nonempty subsets are consequences of 561 comparisons. They are not independent samples. The point and symbol inputs for these checks use no value of Sha.
* A separate loop at 389 checked the augmentation, inversion, sign symmetry and decomposition $`k_a=b_a+b_{-(Na)^{-1}}`$ of §4 of the integral lift note. This used 1,212,706 unit symbols over all 1,993 integers $`3\le M\le2000`$ prime to 389. All 2,158 fixed coefficients were even, including 1,346 nonzero ones.

Build the program like the single-prime check, for example in a scratch directory using
~~~sh
g++ -O2 -std=c++20 -fsanitize=undefined -fno-sanitize-recover=all mixed-check.cc -o mixed-check -lflint -lgmpxx -lgmp
./mixed-check
~~~
The main computation uses the interval-certified quarter integers from the included code. All sums of those quarter integers in the range above are exact in the floating type used for the path sums. The program also checks the expected integrality after multiplication by two. The paired check should report zero negative-only and zero failed comparisons.

## 6. A matching real normalization at many primes

Take $`D=2c_\phi`$ as in §3 of [`augmentation.md`](augmentation.md). Assume the curve has algebraic and analytic rank two. Take a squarefree $`M>1`$ with all prime divisors sufficiently large and outside the fixed support. Let $`k=\omega(M)`$. Use the ordinary integral group ring of rational numbers that are positive units at the primes dividing $`M`$, with augmentation ideal $`I`$. We construct $`Z_M^*\in I^2`$ with
```math
\boxed{\begin{aligned}
       \rho Z_M^*&\equiv A_M\pmod{J_M^3},\\
       \frac{1}{M}[s^2]\Phi_s(Z_M^*)&=(-1)^k D\, C_E/\Omega_E+o(1).
 \end{aligned}}                                                       \tag{8}
```
The second assertion holds, for example, if all $`p\mid M`$ are at least $`X\to\infty`$ and $`k\le X^{1/4-\delta}`$ for fixed $`0<\delta<1/4`$. It is useful that the sign in this real identity changes in the same way as the sign in (5).

**Sampling all fractions.** For $`d\mid M,\ d>1`$, keep the whole grid $`a/d`$, even when $`(a,d)>1`$. For $`1\le |j|\le d/2`$ the additive estimate is
```math
\frac1d\sum_{a\bmod d} S(a/d)e(-ja/d)
          =\widehat T(j)+O_{E,\epsilon}(d^{-1/4+\epsilon}),            \tag{9}
```
with the notation of [`fricke.md`](fricke.md). The mean is zero by §3 of the integral lift note. To prove (9), separate $`F`$ into its value at height $`Y=d^{-3/2}`$ and the transformed value by the cusp identity at the **reduced** denominator. For the first part the entire grid is present, and Fourier summation in progressions modulo $`d`$ gives exactly the estimate in (2) of [`symbols.md`](symbols.md), with no missing zero residue.

For each reduced denominator $`e\mid d`$, the second part for the unnormalized $`F`$ costs at most
```math
\frac{\tau(e)\sqrt e}{d}\sum_{n\ge1}
       \frac{\tau(n)}{\sqrt n}(n,e)^{1/2}
                       \exp(-2\pi n d^{3/2}/(Ne^2))
```
by the Weil bound for the complete Kloosterman sum, since $`e`$ is prime to $`N`$. This also bounds the single term at $`e=1`$. Put $`Y_e=e^2/d^{3/2}`$. Inserting $`(n,e)^{1/2}\le\sum_{b\mid e,\ b\mid n}\sqrt b`$ and $`\tau(n)\ll_\epsilon n^\epsilon`$ bounds the inner sum by $`O_{E,\epsilon}(\tau(e)Y_e^{1/2+\epsilon})`$, using the exponential integral bound also for $`Y_e/b<1`$. The largest power of $`d`$ after the prefactor is $`d^{-1/4+O(\epsilon)}`$. Summing over the divisors and rescaling $`\epsilon`$ proves (9).

**Lifting a divisor.** Use (7) of [`augmentation.md`](augmentation.md) with denominator $`d`$, $`m_d=\lfloor dc\rfloor`$, all $`m_d<n\le m_d+d^2`$, and with $`A=M^3`$ in the arguments. For nonunit $`n`$ set $`b'_n=0`$, using the full $`D S(n/d)`$ as the coefficient of $`[y_n]-[v_n]`$. At unit $`n`$ replace the additive $`n`$ in $`An+n`$ by the integer in $`[1,M]`$ congruent to $`n\bmod d`$ and $`1\bmod M/d`$. In $`h`$ replace $`-N`$ in the denominator $`A-N`$ by the representative congruent to $`-N\bmod d`$ and $`1\bmod M/d`$. These choices make every argument an $`M`$-unit with trivial residue off $`d`$. Call the resulting element $`Z_{d,M}`$. It belongs to $`I^2`$ by (8) of that note and reduces to $`\Theta_d`$ embedded by trivial coordinates.

In the real evaluation the changes in the additive numerator give relative error $`O(M^{-2}/n)`$ per argument, and $`h=1+O(M^{-2})`$. Thus replacing those arguments by the unperturbed values $`n/m_d,(n+1)/m_d`$ in the difference, and $`h`$ by 1 after summation, gives a negligible error on $`|s|\le1/4`$. More explicitly, the numerator errors cost $`O_E(d^{1/4}M^{-2}\log^2 d)`$ after summation, and the unreflected difference is bounded by the sampling estimate. The same bounded-variation proof as in (2) of the integral lift note with (9) now gives
```math
[s^2]\Phi_s(Z_{d,M})=-D C_E/\Omega_E
                          +O_{E,\epsilon}(d^{-1/4+\epsilon}).
```

**Inclusion and exclusion.** Let $`N_{M/d}`$ be the sum of positive integral representatives of the group elements with trivial $`d`$ coordinate, written as basis elements in the group ring. Set
```math
Z_M^*=\sum_{1<d\mid M}(-1)^{\omega(M/d)}
                    N_{M/d}\,(\varphi(d)+1) Z_{d,M}.
```
Multiplication by $`\varphi(d)+1`$ leaves degree two unchanged on the $`d`$ factors, since $`J_d^2/J_d^3`$ is killed by $`\varphi(d)`$. This proves the first line of (8). For the real coefficient the group sum enters only by its augmentation $`\varphi(M/d)`$, since each $`Z_{d,M}\in I^2`$. The exact scalar sum divided by $`M`$ is
```math
\frac{1}{M}\sum_{1<d\mid M}(-1)^{\omega(M/d)}
        \varphi(M/d)(\varphi(d)+1)
      =(-1)^{k+1}\left(2\prod_{p\mid M}(1-1/p)
                           -\prod_{p\mid M}(1-2/p)\right).
```
The parenthesis tends to 1. The total error is at most a constant times
$`\prod_{p\mid M}(1+p^{-1/4+\epsilon})-1=o(1)`$ for $`0<\epsilon<\delta`$, since each coefficient in absolute value after division by $`M`$ is at most 2. This proves (8).

## 7. Comparing the two leading terms

For the same $`M`$ take the relation lattice of §2. With the sections, signs and fixed $`b`$ from §3 of [`rational.md`](rational.md), let
```math
W_M^*=\frac{h_M}{\det U}\det\big([\,|w_{ij}|\,]-1\big)\in I^2.
```
Then
```math
2\rho W_M^*\equiv 2R_M\pmod {J_M^3},\qquad
  \frac1M[s^2]\Phi_s(W_M^*)=b^2\operatorname{Reg}_E+o(1).             \tag{10}
```
For the first assertion the sign of any entry is killed by 2 in the first augmentation quotient. For the second use a reduced relation basis as in the rational lift note. Every nonzero relation gives a nonzero point reducing to the origin at **all** primes dividing $`M`$, so $`M`$ divides its point denominator. Thus its Euclidean length is $`\gg_E\sqrt{\log M}`$. The bounded errors in the logarithm matrix after multiplying by $`U^{-1}`$ are $`O_E(1/\sqrt{\log M})`$, by the same cofactor estimate. The only remaining factor is $`h_M/M=1+O(k/\sqrt X)`$ by Hasse. This proves (10) in the range of (8).

Put $`g_E=\#\mathrm{Ш}(E)\prod_p c_p(E)/|E(\mathbb Q)_{\rm tors}|^2`$, assuming finiteness. Choose a positive integer $`B`$ so $`L=BDg_E/b^2`$ is an even integer. Now
```math
Y_M=BZ_M^*-(-1)^k L W_M^*\in I^2,\qquad
       \frac{(-1)^k}{BD M}[s^2]\Phi_s(Y_M)
              \longrightarrow C_E/\Omega_E-g_E\operatorname{Reg}_E.   \tag{11}
```
The finite comparison (5) at $`M`$ is exactly $`\rho Y_M\in J_M^3`$, using (6) of the integral lift note. It remains to prove that the limit in (11) is zero by an argument retaining the real normalization. Even the finite condition at all squarefree products does not suffice as a formal argument on the lifts. For example, in the construction of each $`Z_{d,M}`$ change $`A(n+1)+1`$ to $`A(n+t)+1`$ for a fixed positive integer $`t`$. The real first difference and hence the analytic limit in (8) are multiplied by $`t`$. The finite elements remain unchanged, including all of (1), (2), (5) and the fixed-point decompositions. The Mellin calculation singles out the width one. The finite tests do not recover that width.
