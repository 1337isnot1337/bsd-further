# A first moment on moving prime twists in one Selmer class

Proof attempt. We assume the extended Riemann hypothesis for Dedekind zeta functions from [The / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex). This is an additional input beyond the rank and finiteness results. The first moment itself uses classical modularity, Sato–Tate, the prime number theorem and Rankin–Selberg theory. Its later arithmetic application uses the separate low-corank results. All limits over moving primes below are taken with **fixed** curve, seed and congruence conditions.

## 1. The prime average

Let $`A/\mathbb Q`$ be an elliptic curve of conductor $`N_A`$ and root number $`-1`$. Write $`a(n)`$ for its coefficients in the normalization centered at 1, $`\lambda(n)=a(n)/\sqrt n`$, $`Q=\sqrt{N_A}/(2\pi)`$. Fix an integer $`H`$ divisible by $`8N_A`$. Let $`F/\mathbb Q`$ be a fixed finite Galois extension containing $`\mathbb Q(\mu_H)`$, unramified outside the primes of $`H`$. Let $`\mathcal P`$ be a nonempty union of Frobenius classes of primes restricting to the identity on that cyclotomic field. Write $`\delta>0`$ for its prime density. Thus $`P\equiv1\bmod H`$ on $`\mathcal P`$. Let $`\Phi`$ be smooth, nonnegative, supported inside $`(1,2)`$ with integral 1. Then
```math
\boxed{\displaystyle
 \lim_{X\to\infty}\frac1{2\delta X\log X}
    \sum_{P\in\mathcal P}(\log P)\Phi(P/X)L'(A^{(P)},1)
       =\prod_{p\mid H}L_p(A,1)\prod_{p\nmid H} K_p(A) .}           \tag{1}
```
At good primes $`K_p(A)=\sum_{j\ge0} a(p^{2j})/p^{2j}`$. The latter product has its symmetric-square interpretation at the boundary. In particular the right side is strictly positive.

**The absolute coefficient saving.** We use
```math
\sum_{n\le x}|\lambda(n)|=o_A(x).               \tag{2}
```
Here is a proof needing no uniform prime equidistribution. The mean of $`|\lambda(n)|^2`$ is a finite positive constant $`C`$ by Rankin–Selberg. Fix a finite set $`S`$ of good primes. For a fixed list of valuations $`j_p`$ on $`S`$, the density is $`\prod_{p\in S}w_p(j_p)`$, where $`w_p(j)=(1-p^{-1})p^{-j}`$. The second moment restricted to this list, divided by $`x`$, tends to
```math
C\prod_{p\in S}\frac{w_p(j_p)|\lambda(p^{j_p})|^2}
                          {\sum_{l\ge0}w_p(l)|\lambda(p^l)|^2}.
```
Indeed one removes the fixed Euler factors from the Rankin–Selberg series and rescales. At a good prime the local series in $`y`$ for the squared normalized coefficients is
$`(1+y)/((1-y)(1-\alpha_p^2 y)(1-\bar\alpha_p^2 y))`$ for normalized Satake parameters of absolute value one. The reciprocal power series is absolutely convergent at $`y=1/p`$, so ordinary convolution with the mean value suffices.

By Cauchy–Schwarz on each list, summing first over bounded valuations, the upper limit of the first absolute mean is at most
```math
\sqrt C\prod_{p\in S}
             \frac{\sum_j w_p(j)|\lambda(p^j)|}
                  {\sqrt{\sum_j w_p(j)|\lambda(p^j)|^2}}.
```
The omitted valuation lists have density tending to zero for fixed $`S`$, hence contribute negligibly by global Cauchy–Schwarz. Each factor is $`1-(1-|\lambda(p)|)^2/(2p)+O(p^{-2})`$ by $`|\lambda(p^j)|\le j+1`$. Sato–Tate gives a positive density of primes with $`|\lambda(p)|\le1/2`$ for a non-CM curve. For CM one can use the inert primes. Increasing $`S`$ through these primes proves (2).

**Chebotarev with a quadratic character.** Put $`\chi_P(n)=(P/n)`$ in Kronecker notation. If some $`p\nmid H`$ occurs to odd order in $`n`$, then for any smooth $`W`$ supported in $`(1,2)`$,
```math
\sum_{P\in\mathcal P}(\log P)\chi_P(n)W(P/X)
                 \ll_{A,F,W}\sqrt X\log(2n X).                     \tag{3}
```
The conductor of the primitive quadratic character in the prime variable has that odd ramified prime, so its quadratic field intersects $`F`$ trivially. Its degree in compositum is two over $`F`$ and the log discriminant is $`O_F(\log(2n))`$ by the compositum bound. The Frobenius weight has mean zero and is conjugacy invariant. Apply the smooth prime-ideal estimate via induction of cyclic characters as in §5 of [`transfer.md`](transfer.md). The group has bounded order here. Primes dividing $`n`$ removed for imprimitive factors cost $`O_W(\log(2n))`$. The implied constant can be taken to depend on finitely many supremum norms of derivatives of $`W`$, by Mellin integration by parts. The single logarithm in (3) is important.

**Approximate functional equation.** Write
```math
V(y)=\frac1{2\pi i}\int_{(2)} e^{z^2}\Gamma(1+z)y^{-z}\frac{dz}{z^2}.
```
The twist has conductor $`N_AP^2`$ and sign $`-1`$. Contour reflection gives
```math
L'(A^{(P)},1)=2\sum_{n\ge1}
             \frac{\lambda(n)\chi_P(n)}{\sqrt n}\,
                           V\!\left(\frac n{QP}\right).
```
This is the odd-sign formula of the nonvanishing section in [Goldfelds / build/sections/01-nonvanishing.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/01-nonvanishing.tex). For the weight $`W(v)=\Phi(v)V(n/(QXv))`$ the seminorm in (3) is
```math
\ll_{A,\Phi,B}
   \begin{cases}1+\log(X/n)&n\le X,\\(X/n)^B&n>X,\end{cases}
```
for each fixed $`B>0`$, by shifting the contour left past zero or right. Therefore all $`n`$ to which (3) applies contribute in total
```math
\ll \sqrt X \sum_{n\ge1}\frac{|\lambda(n)|}{\sqrt n}
       \log(2nX)\,(1+\log^+(X/n))\min(1,(X/n)^3)
                         =o_A(X\log X) .                           \tag{4}
```
To see the little-oh, split dyadically about $`X`$. At each fixed block (2) gives the saving. The trivial linear bound for the first absolute mean gives a summable geometric bound in the block number, even with both logarithmic factors after division by $`X\log X`$. In particular an additional factor of $`\log X`$ in (3) would not be absorbed by this argument.

**Diagonal.** In the remaining $`n`$ every exponent away from $`H`$ is even, and $`\chi_P(n)=1`$ unless $`P\mid n`$. In that event $`n\ge P^2`$ and the rapid decay gives a negligible error. The Dirichlet series for the diagonal at shift $`z`$ is
```math
D_H(z)=\prod_{p\mid H}L_p(A,1+z)
     \frac{L^{(H)}(\operatorname{Sym}^2 A,1+2z)}
          {\zeta^{(H)}(2+4z)}
```
in the unitary normalization of the symmetric square, with superscripts removing Euler factors. This follows at a prime outside $`H`$ by taking the even part of the Hecke series. The function is regular for $`\Re z\ge-1/8`$ with polynomial growth in vertical strips in the region of the contour shift. The Rankin–Selberg residue gives $`D_H(0)>0`$. Shifting the Mellin integral to $`-1/8`$ gives the diagonal sum before its initial factor 2 as
```math
D_H(0)\log P+(\log Q-\gamma)D_H(0)+D_H'(0)+O_{A,H}(P^{-1/8}).
```
Chebotarev in the fixed field $`F`$ and (4) now prove (1).

## 2. Specialization to one prescribed nonzero class

Use the family in [`double-theta.md`](double-theta.md). The hypotheses here are narrower than (1). Let $`E/\mathbb Q`$ have positive rank $`r`$, irreducible $`E[2]`$ and an odd prime $`p_0`$ of multiplicative reduction with $`v_{p_0}(\Delta_{\min})`$ odd. Assume the rank, finiteness and low-corank results of the supplied papers. Set
```math
m=\dim_{\mathbb F_2}\operatorname{Sel}_2(E),\quad
    B_E=\Omega_E\prod_p c_p(E),\quad d_E=\#E(\mathbb Q)_{\rm tors}.
```
The mod-two image is $`S_3`$ since it contains a transposition and is irreducible. Fix $`0\ne c\in\operatorname{Sel}_2(E)`$. For $`t`$ sufficiently large, choose a positive squarefree seed $`D=D_c(t)`$ with the following properties.

* Its $`m-1`$ prime factors exceed $`e^t`$ and are good primes of transposition type. Their evaluations on the original Selmer group span the annihilator of $`c`$.
* Each is 1 modulo 8 and modulo every odd prime through $`e^t`$ except $`p_0`$, where it is a nonsquare.

The seed construction only requires finitely many Chebotarev conditions at each $`t`$. The cyclotomic intersection check is unchanged on increasing the congruence modulus. The joint Selmer extension over the 2-division field has group a direct sum of copies of the natural plane. Its coinvariants under $`S_3`$ vanish, so every abelian subextension is in the sign field. The imposed residues give the nontrivial sign there by the odd valuation at $`p_0`$. Take the first available primes in increasing order for a fixed list of evaluations, so the choices can be made measurable and locally constant off discrete thresholds. The empty product is allowed if $`m=1`$.

Put $`A=E^{(D)}`$, $`H=8N_E D^2\prod_{p\le e^t}p`$, and in (1) use primes $`P\equiv1\bmod H`$ of 3-cycle type in the 2-division field. The density is $`\delta=2/(3\varphi(H))`$ since the cyclotomic intersection is the sign field. The seed descent gives
```math
\operatorname{Sel}_2(A)=
       \operatorname{Sel}_2(E^{(DP)})=\langle c\rangle.              \tag{5}
```
At $`P`$ the local Kummer spaces vanish and at the other exceptional places $`P`$ is a local square. The Selmer dimension one, finiteness of Sha and the alternating Cassels–Tate pairing give rank one and trivial 2-primary Sha on both twists, so that (1) applies. In particular the prime average does not select twists by an unknown analytic nonvanishing condition.

For $`n=DP`$ write $`R_n,h_n,d_n`$ for the regulator, order of Sha and rational torsion order of $`E^{(n)}`$. Put
```math
\eta=\frac{c_{p_0}(A)}{c_{p_0}(E)},\qquad
       \kappa=\frac{L_{p_0}(A,1)}{L_{p_0}(E,1)} .
```
Both constants are independent of the choice of primes and of $`t`$. They equal 1 if $`m`$ is odd. All bad places except $`p_0`$ have trivial twisting character. At $`p_0`$ the twist is by a unit, so a minimal differential has no extra factor there. At each seed prime the Tamagawa factor is 2, and at $`P`$ it is 1, by the count of fixed 2-torsion in the good-reduction cubic. The full real period changes by $`1/\sqrt{DP}`$, since the twist is positive, square at 2, and the unit and good-prime twisting models are minimal at odd primes. Thus the low-corank formula gives
```math
L'(E^{(DP)},1)=
          B_E\,\eta\,2^{m-1}\frac{R_{DP}h_{DP}}{d_{DP}^2\sqrt{DP}} .   \tag{6}
```
In the statement below normalize the prime average by
```math
U_c(t)=\frac{\eta\,2^{m-1}}{\kappa\sqrt D}
       \lim_{X\to\infty}
       \frac1{2\delta X\log X}
       \sum_{P\in\mathcal P}(\log P)\Phi(P/X)
                  \frac{R_{DP}h_{DP}}{d_{DP}^2\sqrt P}.
```
Equations (1) and (6) show **exactly**
```math
B_E U_c(t)=\prod_{p\le e^t}L_p(E,1)
              \prod_{\substack{p>e^t\\p\nmid D}} K_p(E).             \tag{7}
```
Indeed the seed primes are additive for $`A`$, giving Euler factors 1, while the even coefficients away from $`D`$ are unchanged. Multiplying $`U_c(t)`$ by $`\prod_{p\mid D}K_p(E)`$ makes this value independent of $`c`$ even at fixed $`t`$. That adjustment is $`1+O_E(m e^{-t})`$, since $`K_p(E)=1+O(1/p)`$. Thus the **same** prime average, up to this explicit local correction, is obtained from a prescribed class whether or not it comes from a rational point.

## 3. Distinguishing classes by quadratic points inside the average

Fix $`t`$, the seed and $`P`$ as in §2. Write $`K=\mathbb Q(\sqrt{DP})`$, let $`\sigma`$ be its nontrivial automorphism, and let $`A_P\in E(K)`$ be the image of a generator modulo torsion of $`E^{(DP)}(\mathbb Q)`$. Use $`H_E=2\widehat h_{\rm abs}`$ in the quadratic field, with absolute rather than relative height. Thus $`H_E(A_P)=R_{DP}`$. Define
```math
{\cal T}_{c,P}(t)=
  \sum_{\substack{Q\in E(K)\\ Q-\sigma Q=A_P}}
        \exp\!\left(-\frac{\pi(4H_E(Q)-R_{DP})}{4e^\gamma t}\right).
```
The trace $`Q\mapsto Q+\sigma Q`$ identifies this set with the points $`Z\in E(\mathbb Q)`$ whose 2-Kummer class is $`c`$, by (5) and the Kummer argument of the double-theta note. There is no 2-torsion over a quadratic extension by irreducibility. In particular each allowed trace produces exactly one $`Q`$. The height parallelogram gives $`4H_E(Q)=H_E(Z)+R_{DP}`$. Thus $`\mathcal T_{c,P}(t)`$ is identically zero if $`c`$ has nonzero image in $`\mathrm{Ш}(E)[2]`$. Otherwise it has the common value
```math
\sum_{Z\bmod 2=c} \exp\!\left(-\frac{\pi H_E(Z)}{4e^\gamma t}\right)
    =\frac{d_E(e^\gamma t)^{r/2}}{\sqrt{R_E}}\,
          (1+O_E(e^{-a_Et}))                                         \tag{8}
```
for $`a_E>0`$, by lattice Poisson summation on a translate of twice the Mordell–Weil lattice. The odd torsion is present in full. The factor 4 in the denominator compensates for the index $`2^r`$.

Let $`V_c(t)`$ be defined exactly as $`U_c(t)`$, inserting $`\mathcal T_{c,P}(t)^2`$ in each summand. Then $`V_c`$ vanishes for each class outside the rational subgroup. For every nonzero rational class, elliptic RH, rank equality and §2 of [`twists.md`](twists.md) give
```math
\boxed{\displaystyle
 \lim_{T\to\infty}\int_1^2 \phi(v)
          \log\!\big(\sqrt2\,V_c(Tv)\big)\,dv
    =\log\frac{C_E d_E^2}{B_E R_E},\qquad
         C_E=\frac{L^{(r)}(E,1)}{r!}.}                              \tag{9}
```
Here $`\phi`$ is a smooth probability density compactly supported in $`(1,2)`$. The log of the tail of the $`K_p`$ product in (7) is negligible in this average, by the symmetric-square prime estimate there, since its first local term is $`\lambda_E(p^2)/p`$ with remainder $`O(p^{-2})`$. The log of the other product contributes $`\log C_E-r(\gamma+\log t)-(\log 2)/2`$ in the smoothed sense. Equation (8) cancels the $`t`$-dependence.

The actual analytic evaluation in (9) involves rank-one twists in one prescribed 2-Selmer line, with a genuine trace height inside the same prime sum. The odd parts of their Sha orders enter (6). Those orders are not identified with the order of the original Sha. Even though the zero pattern of (8) distinguishes its 2-torsion quotient, (9) does not prove that the displayed limit is $`\log\#\mathrm{Ш}(E)`$. The prime mean, including its exact agreement (7) between lines, is insensitive to that distinction.
