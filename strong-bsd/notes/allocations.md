# Counting balanced allocations of prime powers

Calculation for the secant construction in

[`secants.md`](secants.md)

The estimate counts ordered allocations to two coefficients. It does not assert which allocations give primitive vectors on a particular model. The only prime distribution input is the ordinary prime number theorem.

## 1. Statement and normalization

Write $`X=e^t`$ and $`K=\prod_{p\le X}p^{b_p}`$, where
```math
0\le b_p\le\lfloor t/\log p\rfloor,\qquad
                  b_p=1\quad(\sqrt X<p\le X).
```
The exponents are integers. Let $`s=\#\{p:b_p>0\}`$, $`a_p=b_p\log p`$, and $`\sigma^2=\sum_{p\le X}a_p^2`$. Uniformly over the allowed exponents,
```math
\sigma^2\sim Xt .
```
Indeed the small primes contribute $`O(\sqrt X\,t^2)`$. The remaining sum of $`(\log p)^2`$ is asymptotic to $`Xt`$ by partial summation. These hypotheses include the full least common multiple $`M=\operatorname{lcm}(1,\ldots,\lfloor X\rfloor)`$ and $`K=M/g^2`$ for $`\log g=o(t)`$, $`g`$ a positive integer. In the latter case for all sufficiently large $`t`$, each $`p\mid g`$ has $`(2v_p(g)+1)\log p\le3\log g<t`$. Thus all adjusted powers are positive and $`s=\pi(X)`$. One can also omit any fixed finite set of primes, counting only the remaining choices in $`s`$.

For a bounded interval $`I\subset\mathbb R`$ of length $`|I|`$, with either convention at either endpoint, and a real shift $`h`$, let
```math
N(I,h)=\#\{(A,D): A,D\ge1,\ AD=K,\ (A,D)=1,\
                                      \log(A/D)+h\in I\}.
```
The coefficients are positive integers. Uniformly for all such $`I,h`$,
```math
\boxed{\displaystyle
   \frac{N(I,h)}{2^s}
     =\frac{1}{\sqrt{2\pi}\,\sigma}\int_{I-h}
                              \exp(-x^2/(2\sigma^2))\,dx
           +O\!\left(\frac{(1+|I|)t}{X\sigma}\right).}             \tag{1}
```
In particular if $`w=o(t)`$, $`|h|=O(w)`$ and $`I\subset[-Cw,Cw]`$ for fixed $`C`$, then
```math
\boxed{\displaystyle
      N(I,h)=\frac{2^s}{\sqrt{2\pi}\,\sigma}
             \left(|I|+O\!\left((1+|I|)t/X\right)\right).}          \tag{2}
```
In fact $`\sup_{I-h}x^2/\sigma^2=O(w^2/(Xt))=o(t/X)`$. Thus the main term in (2) is asymptotic to $`2^s |I|/\sqrt{2\pi Xt}`$ even for fixed positive interval lengths or lengths tending to zero with $`|I|X/t\to\infty`$. When $`h=\log(U/V)`$ the variable is $`\log(AU/(DV))`$. If using $`\log A-\frac12\log(KV/U)`$ instead, that variable is half as large and one must **double** the interval for (1)–(2).

## 2. The characteristic function

Allocate each nontrivial prime power independently to $`A`$ or $`D`$ with equal probability. Then $`Z=\log(A/D)`$ is a sum of independent symmetric signs times $`a_p`$, with
```math
\varphi(\tau)=\mathbb E e^{i\tau Z}
                             =\prod_{p\le X}\cos(a_p\tau).
```
For $`|\tau|\le1/(2t)`$, Taylor's theorem and $`\log\cos x\le -x^2/2`$ on $`|x|\le1/2`$ imply
```math
\left|\varphi(\tau)-e^{-\sigma^2\tau^2/2}\right|
          \ll e^{-\sigma^2\tau^2/2}t^2\sigma^2\tau^4 .
```
Indeed $`\sum a_p^4\le t^2\sigma^2`$, and the logarithmic remainder is nonpositive. The integral of this error is $`O(t^2/\sigma^3)=O(t/(X\sigma))`$.

There are absolute constants $`c_0,c_1>0`$ such that for all sufficiently large $`t`$,
```math
|\varphi(\tau)|\le \exp(-c_1 X/t^5)
                 \qquad\left(1/(2t)\le|\tau|\le T:=c_0X/t\right).
                                                                    \tag{3}
```
To see this put $`u=|\tau|`$ and $`\eta=c_2\min(1,u)/t`$, for a small absolute $`c_2>0`$. Among **all integers** in $`[X/2,X]`$, those with $`\operatorname{dist}(u\log n,\pi\mathbb Z)<\eta`$ lie in $`O(1+u)`$ intervals of length at most $`2\eta X/u`$ by the mean value theorem. Their number is therefore
```math
\ll (1+u)(1+\eta X/u)
                   \ll 1+c_0X/t+c_2X/t .
```
This integer count includes the endpoint cost. Choose $`c_0,c_2`$ sufficiently small compared with the absolute implied constants. By the prime number theorem at least a fixed positive multiple of $`X/t`$ primes in the interval are outside these intervals. Each has $`a_p=\log p`$ and contributes a factor of absolute value at most $`\exp(-c_3\eta^2)`$. Since $`\eta\gg t^{-2}`$, their product proves (3).

## 3. Smoothing and removal of the endpoints

Use the probability density
```math
k(x)=C\left(\frac{\sin(x/4)}{x/4}\right)^4,\qquad
       k_T(x)=T k(Tx).
```
The constant $`C>0`$ gives integral one. This density is bounded below by a positive constant on $`[-1,1]`$ before scaling, and has finite first and second absolute moments. With Fourier sign $`e^{i\tau x}`$, the transform of $`k`$ is supported on $`[-1,1]`$ by convolution of four interval indicators. It satisfies $`|\widehat k|\le1`$ and $`\widehat k(\tau)=1+O(\tau^2)`$.

Let $`f_T(x)=\mathbb E k_T(x-Z)`$. By Fourier inversion, §2 gives uniformly for all real $`x`$
```math
f_T(x)=\frac{1}{\sqrt{2\pi}\sigma}e^{-x^2/(2\sigma^2)}
                              +O(t/(X\sigma)).
```
Indeed integrate the small-frequency error, then use $`2T\exp(-c_1 X/t^5)`$ on the rest of the support. The Gaussian tail beyond $`1/(2t)`$ is exponentially small in $`X/t`$ times $`O(1/\sigma)`$. Multiplying the Gaussian by $`\widehat k(\tau/T)`$ costs at most $`O(1/(T^2\sigma^3))`$ after integration.

In particular the lower bound on $`k`$ and $`f_T(x)\ll1/\sigma`$ give
```math
\Pr(|Z-x|\le T^{-1})\ll (T\sigma)^{-1}.
```
Thus for any fixed displacement $`v/T`$, the probability that moving $`Z`$ by this displacement changes membership in $`I-h`$ is $`O((1+|v|)/(T\sigma))`$, by covering the two endpoint neighborhoods by intervals of radius $`1/T`$. This also controls atoms exactly at the endpoints. Integrate in $`v`$ against $`k(v)`$. The difference between the original interval probability and $`\int_{I-h} f_T(x)\,dx`$ is $`O(1/(T\sigma))`$. Since $`1/T=t/(c_0X)`$, this proves (1).
