# A two-variable comparison at the central point

The aim is an exact higher-rank height formula for a specific Petersson pairing. The calculation below produces the analytic pairing and the arithmetic value that must be proved for it. The height formula in general is still missing. This is an application of Rankin–Selberg unfolding with two Eisenstein variables, with no originality claim.

## 1. A product of two weight-one series

Let $`E/\mathbb Q`$ have conductor $`N`$, and take the normalized newform $`f(z)=\sum a_n e^{2\pi i n z}`$. Let $`D=-M<0`$ be an odd fundamental discriminant prime to $`N`$, $`\chi=\chi_D`$, and write $`E^D`$ for the quadratic twist. Define, initially in absolute convergence,
```math
A(z,s)=\frac12\sum_{(c,d)\ne(0,0),\ M\mid c}
  \frac{\chi(d)y^s}{(cz+d)|cz+d|^{2s}},\qquad
 H(z,s)=\frac{\sqrt M}{2\pi}(M/\pi)^s\Gamma(1+s) A(z,s).
```
The lattice sum is over all integral pairs indicated. The factor $`1/2`$ removes the common sign. We use the usual meromorphic continuation of Eisenstein series, regular here near $`s=0`$. Write $`H_j(z)=[s^j]H(z,s)`$. Use the unnormalized Petersson integral at the indicated level, linear in the first entry. Then
```math
\boxed{\displaystyle
 \int_{\Gamma_0(NM)\backslash\mathbb H}
 H(Nz,u) H(z,v)\overline{f(z)}\,dx\,dy
 =
 \frac{\Lambda(E,1+u+v)\Lambda(E^D,1+u-v)}{2N\sqrt M}.}\tag{1}
```
Here the completion for a curve of conductor $`L`$ is $`(\sqrt L/(2\pi))^s\Gamma(s)L(E,s)`$, and $`E^D`$ has conductor $`NM^2`$. No division by a subgroup index is made. Both sides continue near the origin.

**Level correction.** Write $`P(z,u)`$ for the primitive weight-one Eisenstein series with the same summand as $`A`$, but with $`NM\mid c`$ and $`(c,d)=1`$, retaining the factor $`1/2`$. Then
```math
L^{(N)}(1+2u,\chi)P(z,u)=
 N^{-u}\sum_{k\mid N}\mu(k)\chi(k)k^{-1-u} A(Nz/k,u).
```
The superscript on this Dirichlet function omits the factors at primes dividing $`N`$. To prove the formula impose $`(d,N)=1`$ on the all-pairs sum of level $`NM`$. Extracting the common divisor gives the left side. Möbius inversion on $`d`$ gives the right side. This correction is important when $`N`$ is not squarefree as well.

Pair against $`A(z,v)\overline{f(z)}`$. Every term $`k>1`$ vanishes. The weight-two product has level dividing $`NM/k`$ with trivial character, and the trace of $`f`$ to this lower level is zero. Indeed the cosets for tracing $`NM`$ to $`NM/k`$ can be represented by those for tracing $`N`$ to $`N/k`$ with the condition at $`M`$ added, by the Chinese remainder theorem. The latter trace is zero by newness. Polynomial growth of the Eisenstein factors is harmless against the cusp form.

**Unfolding.** For $`n>0`$ the $`e^{2\pi i n x}`$-coefficient of $`A(z,v)`$ is
```math
\tau(\chi) M^{-1-2v} y^v
 \left(\sum_{b\mid n} b^{-2v}\chi(n/b)\right)
 \frac{-2\pi i\,e^{-2\pi ny}}{\Gamma(1+v)\Gamma(v)}
 \int_0^\infty e^{-2yt}(t+2\pi n)^v t^{v-1}\,dt .
```
Indeed for $`c=Mb>0`$, the sum on $`d\bmod c`$ is zero unless $`b\mid n`$, in which case it is $`b\tau(\chi)\chi(n/b)`$. The real Fourier integral follows by applying the two gamma integrals to $`-i(y-ix)^{-1-v}(y+ix)^{-v}`$. Use $`\tau(\chi)=i\sqrt M`$ for negative fundamental discriminant and the positive-exponent Fourier convention.

Unfold $`P(z,u)`$, first for $`v`$ in absolute convergence and $`\Re u`$ sufficiently larger. Multiply the displayed coefficient by $`a_n e^{-2\pi n y}y^u`$ and integrate in $`y`$. The $`y`$-integral gives $`\Gamma(1+u+v)/(2(2\pi n+t))^{1+u+v}`$. The remaining beta integral contributes
```math
(2\pi n)^{-1-u+v}\frac{\Gamma(v)\Gamma(1+u-v)}{\Gamma(1+u)}.
```
Thus the common scalar on the Dirichlet series before multiplying by $`N^u L^{(N)}(1+2u,\chi)`$ is
```math
\frac{M^{-2v}}{2\sqrt M}(4\pi)^{-u}\pi^v
 \frac{\Gamma(1+u+v)\Gamma(1+u-v)}
 {\Gamma(1+u)\Gamma(1+v)}.
```
The series is
```math
\sum_{n\ge1}\frac{a_n}{n^{1+u-v}}\sum_{b\mid n} b^{-2v}\chi(n/b)
 =
 \frac{L(E,1+u+v)L(E^D,1+u-v)}
 {L^{(N)}(1+2u,\chi)} .
```
For $`p\nmid N`$, setting $`X=p^{-1-u+v}`$, the numerator of the local generating function is $`1-p^{1-2v}\chi(p)X^2`$, and the denominator is the product of the two local quadratic polynomials evaluated at $`p^{-2v}X`$ and $`\chi(p)X`$. At $`p\mid M`$ the second polynomial is one. At $`p\mid N`$ there is no numerator correction, by the geometric recurrence for $`a_{p^j}`$. Multiplication by the displayed level factor and the two completion factors now gives (1). In particular no extra Euler factors at primes dividing the level survive.

## 2. Mixed derivatives and the first missing rank

Let $`r,s`$ be the analytic ranks of $`E,E^D`$, respectively, and $`C_E,C_{E^D}`$ their leading Taylor coefficients without completion. Every pairing $`\langle H_i(Nz)H_j(z), f\rangle_{NM}`$ with $`i+j<r+s`$ vanishes. At total degree $`r+s`$ one has
```math
\sum_{i+j=r+s} u^i v^j\langle H_i(Nz)H_j(z), f\rangle_{NM}
 =\frac{\sqrt M}{8\pi^2}C_E C_{E^D}(u+v)^r(u-v)^s .\tag{2}
```
The $`H_j`$ are Taylor coefficients, so factorials are already included. The weight-one Laplacian acts on $`H(z,u)`$ by $`-u^2`$. In particular $`H_0`$ is holomorphic and $`H_1`$ is harmonic with $`\xi_1 H_1=H_0`$, as follows by applying $`\xi_1=2iy\overline{\partial_{\bar z}}`$ to the defining series. For $`r=2,s=0`$ the mixed derivative gives
```math
\langle H_1(Nz)H_1(z), f\rangle_{NM}
 =\frac{\sqrt M}{8\pi^2}L''(E,1)L(E^D,1).\tag{3}
```
The sign condition requires $`\chi(N)=-1`$ for an auxiliary twist of rank zero when $`r=2`$. It is available if $`N`$ is nonsquare, by prescribing the character on the primes dividing $`2N`$ with that product and applying the signed-squarefree density input to a fixed positive-density progression. When $`N`$ is square this particular choice is impossible. For every conductor one can instead impose splitting at every level prime and arrange $`s=1`$. Then $`[u^2v](u+v)^2(u-v)=1`$, so the corresponding test uses $`H_2(Nz)H_1(z)`$ and coefficient $`\sqrt M C_E C_{E^D}/(8\pi^2)`$. This is a different integral, since $`H_2`$ need not be harmonic.

## 3. The arithmetic normalization

Use a modular parametrization $`\varphi:X_0(N)\to E`$ normalized by $`\varphi^*\omega_E=2\pi i c_\varphi f(z)\,dz`$, the full real period $`\Omega_E`$, and the area
```math
A_E=\int_{E(\mathbb C)}|\omega_E\wedge\overline{\omega_E}|,
 \qquad (\deg\varphi) A_E=8\pi^2 c_\varphi^2\|f\|_N^2.
```
This is twice the ordinary Euclidean area of the period lattice. Let $`c_\infty=\#\pi_0 E(\mathbb R)`$ and $`\Omega_E^-`$ be the total length of the anti-real locus. Then $`\Omega_E\Omega_E^-=c_\infty A_E`$. For a lattice with basis $`a,ib`$ the two total lengths are $`2a,2b`$. For a lattice with basis $`a,a/2+ib`$ they are $`a,2b`$. In each case $`A_E=2ab`$. As $`D`$ is odd and prime to $`N`$, $`\Omega_{E^D}=\Omega_E^-/\sqrt M`$. One can see this by comparing minimal differentials over $`\mathbb Q(\sqrt D)`$. At primes away from $`D`$ twisting is unramified and minimal differentials are compatible with unramified base change. At primes dividing $`D`$ the original curve has good reduction and twisting the odd-prime integral model gives discriminant valuation six, hence is minimal.

Write $`B(A)=\operatorname{Reg}_A\#\mathrm{Ш}(A/\mathbb Q)\prod_p c_p(A)/\#A(\mathbb Q)_{\rm tors}^2`$. For $`s=0,1`$ assume the October low-corank theorem and the supplied finiteness and rank inputs. Define
```math
F_{ij}=\frac{\deg\varphi}{c_\varphi^2\|f\|_N^2}
             \langle H_i(Nz)H_j(z),f\rangle_{NM}.
```
Equation (2) gives, at total degree $`r+s`$,
```math
F_{ij}=c_\infty\, [u^iv^j](u+v)^r(u-v)^s\,
                 \frac{C_E}{\Omega_E}\, B(E^D).
```
For any nonzero polynomial coefficient on the right, strong BSD is equivalent to replacing $`C_E/\Omega_E`$ by $`B(E)`$. In particular for $`r=2,s=0`$ the target becomes
```math
\boxed{\displaystyle F_{11}=2c_\infty B(E) B(E^D).}\tag{4}
```
The equivalent formula in rank two for an auxiliary twist of rank one is $`F_{21}=c_\infty B(E)B(E^D)`$.

**Independent calibration in total degree one.** Suppose all level primes split, $`D<-4`$, and $`r+s=1`$. Then $`\langle H_1(Nz)H_0(z),f\rangle_{NM}/\|f\|_N^2=2H_{\mathrm{abs},f}(P_X)`$ by (2) and the split Gross–Zagier normalization. Equivalently $`F_{10}=2H_{\mathrm{abs}}(P_K)/c_\varphi^2`$. The conventions and formulas are those of lines 214–257 in the October source below. For $`r\ge2`$ the same one-derivative pairing vanishes, and this calibration cannot be used to compute the two-derivative pairing.

## 4. The positive Fourier coefficients in rank two

Define $`\rho(n)=\sum_{d\mid n}\chi(n/d)`$, $`q_z=e^{2\pi iz}`$ and
```math
D_\chi(n)=\sum_{d\mid n}\chi(n/d)\log(n/d^2),\qquad
 G=H_1+(\log M)H_0.
```
Then the strictly positive Fourier part of $`H_0`$ is $`\sum_{n\ge1}\rho(n)q_z^n`$. The positive Fourier part of $`G`$ is
$`\sum_{n\ge1} D_\chi(n)q_z^n`$.
Indeed in the Fourier integral of §1 the factor
```math
\frac{y^v}{\Gamma(v)}\int_0^\infty e^{-2yt}(t+2\pi n)^v t^{v-1}dt
```
equals $`(\pi n)^v+O_{n,y}(v^2)`$. Replace $`(t+2\pi n)^v`$ by $`(2\pi n)^v`$. The difference is $`O(vt)`$ near zero and the integral of the difference before dividing by $`\Gamma(v)`$ is $`O(v)`$. The remaining constants in $`H`$ give $`M^{-v}`$. For negative indices the analogous integral interchanges the exponents $`v,v-1`$. Its first derivative, using $`\chi(-1)=-1`$, gives the nonholomorphic part
```math
-\sum_{n\ge1}\rho(n)\Gamma(0,4\pi n y)q_z^{-n}.
```
The constant term of $`G`$ is
```math
\frac{\sqrt M L(1,\chi)}{2\pi}
 \left(\log y+2\log M-\log\pi-\gamma+
 2 L'(1,\chi)/L(1,\chi)\right).
```
This follows from $`c=0`$ in the lattice sum, since the nonzero rows have zero constant coefficient by the nontrivial character. The shift from $`H_1`$ to $`G`$ leaves (3) unchanged by the lower-order vanishings.

For a prime power, direct summation gives
```math
\begin{array}{c|c}
 \text{condition} & D_\chi(p^k)/\log p \\ \hline
 \chi(p)=1 &0\\
 \chi(p)=0 &-k\\
 \chi(p)=-1,\quad k\ {\rm even}&0\\
 \chi(p)=-1,\quad k\ {\rm odd}&-(k+1)
 \end{array}
```
and for coprime $`m,n`$,
$`D_\chi(mn)=\rho(m) D_\chi(n)+\rho(n)D_\chi(m)`$.
These formulas specify a kernel with explicit logarithmic coefficients. The negative and constant modes cannot be dropped when taking its Petersson pairing.

## Status

All calculations above precede the unproved arithmetic evaluation in (4). No identification with an integer index or regulator follows from the unfolding alone. The real test in (4) is quadratic in the two Eisenstein derivatives. The unavailable comparison is with a height determinant on the original elliptic curve.

The source conventions for the simple-zero test and the modular area can be found in [exact-low / build/sections/02-classical.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/02-classical.tex). The present two-variable calculation is a separate deduction.
