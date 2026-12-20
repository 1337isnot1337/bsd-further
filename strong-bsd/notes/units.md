# Closed algebraic periods approaching the first nonzero Taylor coefficient

Let $`f`$ be the weight-two normalized newform of $`E/\mathbb Q`$, $`N`$ its conductor and $`r=\operatorname{ord}_{s=1}L(E,s)>0`$. Write $`C_E=L^{(r)}(E,1)/r!`$. This note gives an explicit limit of single periods, each the integral of a holomorphic differential defined over the rationals over an absolute rational homology cycle. The limit has an explicit one-sided error asymptotic. The calculation does not use a regulator, a numerical approximation to the answer, or the period orbit hypothesis.

## 1. The curves and the result

Let $`\Delta(z)=q\prod_{n\ge1}(1-q^n)^{24}`$, $`q=e^{2\pi iz}`$. For a positive multiple $`k`$ of $`N`$, set
```math
g(z)=\frac{\Delta(z)^2}{\Delta(2z)},\qquad
 V_k(z)=(\sqrt N z)^{12}\frac{g(kz)}{g(-k/(Nz))},\qquad
 v_k(\tau)=V_k(2k\tau).
```
By the modular transformation of $`\Delta`$,
```math
v_k(\tau)=\left(\frac{k}{2\sqrt N}\right)^{12}
 \frac{\Delta(2k^2\tau)^2\Delta(N\tau)}
 {\Delta(4k^2\tau)\Delta(2N\tau)^2}.                               \tag{1}
```
It is a rational modular unit on $`X_0(4Nk^2)`$. In particular no choice of a logarithm enters the equation of the curve.

Put $`m=\lceil\sqrt k\rceil`$, $`d=12Nkm+1`$. Let $`Y_k`$ be the smooth projective normalization of the cover
```math
T^d=v_k(\tau).
```
Over the path $`2k\tau=iy`$, $`+\infty>y>0`$, choose the positive real branch of $`T`$, oriented from infinity to zero. Write $`\beta`$ for the lifted path, and let
```math
\gamma_k=\beta-\frac1d\sum_{\zeta^d=1}[\zeta]_\ast\beta,
 \qquad [\zeta](T)=\zeta T.
```
Define a rational polynomial and an algebraic differential by
```math
P_{m,d}(T)=\frac{(d/12)^r}{r!}
       \sum_{j=0}^{m} \bigl([u^j]\log^r(1+u)\bigr)(T-1)^j,\qquad
 \eta_k=P_{m,d}(T)\,2\pi i f(2k\tau)\,2k\,d\tau .
```
Write $`J_k=\int_{\gamma_k}\eta_k`$ and $`K=\sqrt{k/N}`$.

**Result.** The cycle is closed, the differential is holomorphic, and as $`k`$ tends to infinity through multiples of $`N`$,
```math
\boxed{\displaystyle
 J_k-C_E\ \sim\
 \frac{16\pi}{(r-1)!}
 \sqrt{\frac K2}\,(\log\sqrt k)^{r-1} e^{-4\pi K}.}                  \tag{2}
```
In particular these periods approach $`C_E`$ from above for all sufficiently large $`k`$. This is an asymptotic assertion, with no claim of monotonicity.

## 2. Closed cycles and holomorphy

Equation (1) gives order $`-3N`$ at infinity. The Fricke involution of level $`4Nk^2`$ induces $`z\mapsto-1/(Nz)`$ on $`z=2k\tau`$ and sends $`v_k`$ to $`1/v_k`$. Thus its order at zero is $`3N`$. Since $`d`$ is prime to $`3N`$, even over the complex numbers the cover has degree $`d`$ and is totally ramified over each of these cusps. All deck translates have the same two endpoints. This proves the assertion about $`\gamma_k`$.

The differential $`2\pi i f(z)\,dz`$ is algebraic over $`\mathbb Q`$ by the modular parametrization or the rational Fourier expansion. To check holomorphy on the cover take a cusp with primitive column $`(a,c)^{\mathsf T}`$ and width $`w`$ on $`X_0(4Nk^2)`$. Write $`e_h=\gcd(c,h)^2/h`$. In the local parameter of the cusp the order of the weight-twelve expansion of $`\Delta(h\tau)`$ is $`w e_h`$. Indeed factor the dilation times a scaling matrix into an integral determinant-one matrix and an upper triangular matrix with diagonal $`\gcd(c,h),h/\gcd(c,h)`$. This rescales imaginary parts by $`e_h`$. The order of the weight-two expansion of $`f(2k\tau)`$ is at least $`we_{2k}/N`$, since all widths at level $`N`$ are at most $`N`$.

If $`h`$ and $`2k`$ divide one another in either direction, then $`e_h/e_{2k}\le\max(h/(2k),2k/h)`$. Apply this separately at $`2k^2,4k^2,N,2N`$, using $`N\mid k`$. Formula (1) gives
```math
|\operatorname{ord}v_k|\le (4k+4k/N)w e_{2k}\le 8kw e_{2k}.
```
For $`0\le j\le m`$ multiplication by $`T^j`$ leaves the order of the coefficient of the logarithmic differential strictly positive, since $`8km/d<1/N`$. On the normalization the orders scale by the ramification index and are integral. Positive order cancels the simple pole of the logarithmic differential. There are no poles off the cusps. Thus $`\eta_k`$ is holomorphic.

The deck average of $`P_{m,d}`$ is the coefficient of $`T^0`$, since $`m<d`$. Its contribution to the integral is this coefficient times $`L(E,1)=0`$. Hence the closed-cycle integral equals the integral on $`\beta`$ itself.

## 3. The error from the algebraic root

Write $`t=\log(\sqrt N y)`$. Mellin transformation gives
```math
2\pi\int_0^\infty f(iy)e^{st}\,dy
  =(\sqrt N/(2\pi))^s\Gamma(1+s)L(E,1+s).
```
The $`s^r`$-coefficient on the right is $`C_E`$, by the lower vanishings. On the positive imaginary axis let
```math
G(u)=\log g(iu)=24\sum_{n\ge1}\log\tanh(\pi n u),\qquad
 b(y)=\frac1{12}\log V_k(iy)
     =t+\frac{G(ky)-G(k/(Ny))}{12}.                              \tag{3}
```
For $`u>0`$, $`|G(u)|\ll 1/u`$ by comparison with the integral of the positive decreasing function $`-\log\tanh(\pi v)`$, integrable at both ends. For $`u\ge1/N`$,
```math
G(u)=-48e^{-2\pi u}+O_N(e^{-4\pi u}).            \tag{4}
```
This follows by expanding the logarithms, with the bound extended down to $`1/N`$ by continuity.

Under $`y\mapsto1/(Ny)`$ both $`t`$ and $`b`$ change sign. The measure $`f(iy)\,dy`$ transforms, using the absolute Jacobian, by $`(-1)^r`$. Thus for estimating errors one may work on $`y\ge1/\sqrt N`$, allowing both signs of $`b`$. There $`|f(iy)|\ll_E e^{-2\pi y}`$.

For $`1/\sqrt N\le y\le k`$, (3) gives $`|b(y)|=O_N(1+\log k)`$. The Taylor expansion defining $`P_{m,d}`$, using Cauchy's bound on the circle of radius $`1/2`$, gives uniformly for either sign
```math
\left|P_{m,d}(e^{\pm12 b/d})-\frac{(\pm b)^r}{r!}\right|
 \ll_r d^r\left(\frac{C_N\log k}{d}\right)^{m+1}
 \ll_{E,r}\exp(-c\sqrt k\log k)
```
for large $`k`$ and some $`c>0`$. For $`y>k`$, use $`|b|\ll_N 1+\log y+y/k`$ and
```math
|P_{m,d}(e^{\pm12 b/d})|
 \ll_r d^r 2^{m+1}\exp(12m|b|/d).
```
The tail against $`|f(iy)|`$ is $`O_{E,r}(e^{-\pi k})`$ for large $`k`$, since $`m/d=O_N(k^{-1})`$. The same holds for the powers of $`b`$ and $`t`$. Consequently
```math
J_k-C_E=
 \frac{4\pi}{r!}\int_{1/\sqrt N}^k f(iy)(b(y)^r-t^r)\,dy
 +O_{E,r}(\exp(-c\sqrt k\log k)).                                 \tag{5}
```

## 4. The first term of the error

On this interval (3) and (4) imply
```math
b(y)-t=4e^{-2\pi K^2/y}
      +O_N(e^{-4\pi K^2/y}+e^{-2\pi ky}).
```
Using $`f(iy)=e^{-2\pi y}+O_E(e^{-4\pi y})`$ in (5) gives
```math
J_k-C_E=
 \frac{16\pi}{(r-1)!}
 \int_{1/\sqrt N}^k t^{r-1}\exp\!\left(-2\pi(y+K^2/y)\right)dy
 +o_{E,r}(e^{-4\pi K}).                                           \tag{6}
```
Indeed all terms with at least two decaying factors of the second argument or with a higher Fourier mode of $`f`$ have exponent at most $`-4\pi\sqrt2 K`$, by the arithmetic-geometric mean inequality. Length and logarithmic factors cost at most $`O_{E,r}(k(1+\log k)^r)`$. The $`ky`$ term is exponentially small in $`k`$.

The integral in (6) localizes at $`y=K`$. Outside $`[K/2,2K]`$ the phase $`y+K^2/y`$ is at least $`5K/2`$. Inside that interval set $`y=K+\sqrt K\,u`$. Then
```math
y+K^2/y=2K+\frac{u^2}{1+u/\sqrt K},\qquad
 t=\log\sqrt k+\log(1+u/\sqrt K).
```
After removing the leading factors the integrand is bounded by a constant times $`e^{-\pi u^2}`$ and tends to $`e^{-2\pi u^2}`$. Its integral tends to $`1/\sqrt2`$. This proves (2).

## 5. Scope and numerical check

This construction replaces the logarithmic Mellin integral by a limit of ordinary holomorphic periods with algebraic equations of controlled degree. It does not produce one fixed period expression for the limit. Under the extra orbit hypothesis in the height note and strong BSD, $`C_E`$ would in fact be transcendental over the field of all the finite $`J_k`$, by algebraic independence of the rational height entries over abelian periods. Each term belongs to that field via the Jacobian of $`Y_k`$. Algebraic independence does not persist under real limits.

The numerical check in [`period-check.cc`](../checks/period-check.cc) uses the models $`y^2+y=x^3+bx^2+cx+e`$ with $`(b,c,e)=(0,-1,0),(1,-2,0),(0,-7,6)`$ respectively. It computes coefficients by finite-field point counts and the Hecke recurrence. It integrates on $`0\le t\le7.5`$, using reflection, with 1024 and 2048 Simpson subdivisions. These are floating-point checks of (3)–(5), with no rigorous quadrature error enclosure.

| Conductor | Rank | Mellin coefficient | Difference at $`k=N`$ | At $`4N`$ | At $`9N`$ |
|---:|---:|---:|---:|---:|---:|
| 37 | 1 | 0.3059997738340523 | $`1.276\cdot10^{-4}`$ | $`6.203\cdot10^{-10}`$ | $`2.637\cdot10^{-15}`$ |
| 389 | 2 | 0.7593165002884268 | $`3.925\cdot10^{-4}`$ | $`2.304\cdot10^{-9}`$ | $`1.083\cdot10^{-14}`$ |
| 5077 | 3 | 1.7318499001193007 | $`1.219\cdot10^{-3}`$ | $`7.761\cdot10^{-9}`$ | $`3.835\cdot10^{-14}`$ |

Both meshes give the displayed digits. At $`16N`$ the check runs into floating-point precision. It does not test the identity of the limit with the arithmetic BSD expression.
