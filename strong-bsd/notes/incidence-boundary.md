# A natural boundary for the residual incidence product

For a smooth bidegree $`(2,2)`$ model at the good odd primes, take the diagonal expansion of [`incidence-diagonal.md`](incidence-diagonal.md) (2)–(4) as input. Let $`S`$ be a finite set including two and all exceptional primes. Write $`c_p`$ for the scalar at the diagonal of the two pencil variables, $`C_p`$ for the comparison factor of that note and
```math
\mathcal R(u)=\prod_{p\notin S}
            \frac{c_p(p^{-2u})}{C_p(p^{-2u})},\qquad \Re u>0 .
```
This product converges normally there and is positive on the positive real axis by §§5–7 of the diagonal expansion. The positive real asymptotic already excludes a meromorphic extension through zero.

**Claim under that input.** The whole imaginary axis is a natural boundary for $`\mathcal R`$. In every open interval of that axis, the zeros approaching it violate the Blaschke condition. The same conclusions hold after omitting any finite set of additional primes. The proof uses the scale $`p(1-q)`$ at a moving prime, with $`q=p^{-2u}`$.

## 1. The limiting series

Write $`\lambda=1/p`$, $`L_p(q)=L(q)`$ in the diagonal formula and $`\Phi_p(q)=c_p(q)/L_p(q)`$. Both $`L_p`$ and $`C_p`$ are holomorphic and nonzero for $`|q|<1`$, by their products. Set
```math
q=\exp(-\lambda/s),\qquad t=\exp(-\lambda/(2s)),\qquad
 X=z+z^{-1},\quad Y=w+w^{-1}.
```
For $`s`$ in the open right half-plane we claim locally uniform convergence
```math
\begin{split}
  \Phi_p\big(\exp(-1/(ps))\big)&\longrightarrow
       \Phi(s)=[z^0w^0]\exp\big(s(X^2+Y^2+XY-4)\big)\\
        &=e^{-s}\sum_{k\ge0}T_k^2\frac{s^k}{k!},\qquad
        T_k=\sum_{j=0}^{\lfloor k/2\rfloor}\binom{k}{2j}\binom{2j}{j}.
 \end{split}                                                       \tag{1}
```
Constant terms are taken on the unit circles. The convergence is uniform in the Hasse range of the trace $`a_p`$.

To prove this, in the notation of the diagonal formula we have
```math
\Phi_p(q)=\sum_{n\ge0}(\lambda t)^nD_n J_n^2,\qquad
    J_n=[z^0]\frac{P_n(z)}{\mathcal D(z)} .
```
The odd terms vanish. For each fixed $`n`$, uniformly on a compact set of $`s`$'s,
```math
\lambda^nP_n(z)\longrightarrow\frac{s^n X^n}{n!},\qquad
  \lambda^{-n}D_n\longrightarrow \frac{n!}{s^n},\qquad
  \mathcal D(z)^{-1}\longrightarrow e^{s(X^2-2)} .                  \tag{2}
```
The first two limits follow from $`(1-q^j)/\lambda\to j/s`$ for each fixed $`j`$, and $`F(q^j)=1+O(\sqrt\lambda)`$ by Hasse. For the last, use the series
```math
\log\mathcal D(z)^{-1}
      =\sum_{h\ge1}\frac{\lambda^h(z^{2h}+q^h z^{-2h})}
                              {h(1-q^h)} .
```
On $`|z|=1`$ the first term tends to $`s(z^2+z^{-2})`$ and the rest is $`O(\lambda)`$, since $`1-|q|\gg\lambda`$.

Here is a uniform tail bound. Choose $`c>0`$ with $`\Re(1/s)\ge c`$ on the compact set. The last logarithm is uniformly bounded. In $`P_n`$, multiplication by $`(q;q)_n`$ inserts Gaussian binomial coefficients. Their absolute values are bounded by $`\binom nj`$, by the recurrence with nonnegative coefficients evaluated at one. The remaining products of factors $`1-\lambda q^i`$ have absolute value at most $`(1+\lambda)^n`$. Therefore
```math
|(q;q)_n J_n|\le C[2(1+\lambda)]^n,\qquad
 |D_n/(q;q)_n|\le C A_0^n.
```
For the second bound all denominator factors besides $`(q;q)_n`$ in the formula for $`D_n`$ are bounded away from zero by Hasse. For an absolute $`A`$ after enlargement, the $`n`$-th summand is bounded by
```math
C'\frac{(A\lambda)^n}{|(q;q)_n|}
 \le C'\prod_{j=1}^n\frac{A\lambda}{1-e^{-c\lambda j}}
 \le C'\prod_{j=1}^n\left(A\lambda+\frac{A}{cj}\right).           \tag{3}
```
For all sufficiently large primes the factors past a fixed index are at most $`1/2`$. This proves summable domination. Summing the limits from (2) puts $`e^{sXY}`$ inside the double constant term and proves the first equality in (1).

The second equality is particularly useful for certification. Put $`v=zw,\ r=z/w`$. The change of variables preserves constant terms because the map on the two Laurent exponents is injective. Then
```math
X^2+Y^2+XY-4
           =(1+v+v^{-1})(1+r+r^{-1})-1 .
```
In each variable the constant coefficient of the $`k`$-th power of its trinomial is $`T_k`$. Absolute convergence justifies expansion of the exponential.

## 2. A simple nonreal zero with positive real part

Put
```math
s_0=\frac{24218+49880i}{100000},\qquad
    \delta=10^{-4},\qquad G(s)=e^s\Phi(s).
```
There is exactly one zero $`s_*`$ of $`\Phi`$, counted with multiplicity, in $`|s-s_0|<\delta`$. In particular it is simple.

For $`j=0,1`$ form $`P_j=\sum_{k=0}^{24}T_{k+j}^2s_0^k/k!`$. Exact integer arithmetic gives
```math
|P_0|^2<10^{-10},\qquad |P_1|^2>16 .
```
The program [`incidence-boundary-check.py`](../checks/incidence-boundary-check.py) checks these two inequalities by rational Horner evaluation. Since $`T_k\le3^k`$ and $`9(|s_0|+\delta)<5`$, each of the two discarded tails has modulus at most
```math
\frac{9\cdot 5^{25}}{25!}\,(1-5/26)^{-1}<10^{-6}.
```
Also $`|G''(s)|\le81e^5<81\cdot3^5`$ on the closed disk. Hence on its circle
```math
|G(s)-G'(s_0)(s-s_0)|
      \le11\cdot10^{-6}+\tfrac12\,81\cdot3^5\delta^2
      <3\delta<|G'(s_0)(s-s_0)|.
```
Rouché's theorem proves the assertion. The conjugate disk gives a second simple zero.

## 3. Zeros at every boundary point

By the locally uniform convergence in (1), for every sufficiently large $`p`$ there is a simple zero $`s_p`$ in the disk from §2 of the left side, and $`s_p\to s_*`$. There is also its conjugate. Since $`L_p/C_p`$ is holomorphic and nowhere zero in the disk of the local parameter, each of
```math
u_{p,k}=\frac{1}{2p\,s_p\log p}+\frac{\pi i k}{\log p},
                     \qquad k\in\mathbb Z                          \tag{4}
```
is a zero of the local factor. There is another such progression using $`\bar s_p`$. These progressions are disjoint for all sufficiently large $`p`$. At any one of these points the product of all the other factors is holomorphic by the same normal convergence. Thus these are zeros of $`\mathcal R`$, including multiplicity if several primes contribute.

The real parts in (4) are positive and tend to zero. For any given $`\tau\in\mathbb R`$, choose $`k`$ so that the imaginary part differs from $`\tau`$ by at most $`\pi/(2\log p)`$. This gives a sequence of zeros approaching $`i\tau`$. A meromorphic continuation to a neighborhood there would vanish identically after clearing a possible pole, contradicting positivity at positive real $`u`$.

For a quantitative statement take a bounded interval $`J`$ of positive length, fix $`\sigma_0>0`$, and let $`N_J(\epsilon)`$ count zeros with multiplicities in $`\epsilon\le\Re u\le\sigma_0`$, $`\Im u\in J`$. Then
```math
\liminf_{\epsilon\downarrow0}
        \epsilon\log(1/\epsilon)N_J(\epsilon)
                \ \ge\ \frac{|J|}{\pi}\Re(1/s_*).                 \tag{5}
```
Indeed put $`b=\Re(1/s_*)>0`$ and choose $`0<b'<b`$. Every sufficiently large prime with $`p\log p\le b'/(2\epsilon)`$ contributes at least $`2|J|\log p/\pi-O(1)`$ zeros. The prime number theorem in the form $`\sum_{p\le x}\log p\sim x`$ now gives (5) on letting $`b'\uparrow b`$.

There is a related obstruction even inside the half-plane. For the zeros from primes $`p`$ large enough, the sum of their real parts in this strip with $`\epsilon=0`$ dominates a positive constant times $`\sum_p1/p`$, which diverges. Thus near no point of the axis can $`\mathcal R`$ be a quotient of two bounded holomorphic functions on a right half-disk. Indeed the numerator would have to vanish at all these zeros with their multiplicities. On a shorter central interval of the diameter the disk Blaschke weight $`1-|z|`$ after conformal mapping is comparable to distance from the diameter. For a half-disk of radius $`R`$ centered at zero this follows by composing $`((u-iR)/(u+iR))^2`$ with a Cayley map of the upper half-plane to the disk. The map has nonzero derivative in a neighborhood of the shortened interval. Jensen's formula for a nonzero bounded holomorphic numerator contradicts the divergent sum.

## 4. Scope

The proof uses a uniformly controlled prime-dependent scale, so dropping an arbitrary fixed finite set does not affect the obstruction. The positive real asymptotic in the diagonal note alone would give no information at the other points of the imaginary axis.

For the coefficient ratio of [`affine-residues.md`](affine-residues.md) the same $`\mathcal R(u)`$ multiplies all three coefficients on their common initial domain. It cancels algebraically in $`T^2/(NR)`$. One must make the cancellation before separately trying to continue the scalar across the boundary. Equations (1)–(5) do not show that the ratio has a natural boundary or determine its value at zero.
