# Prime sums, heights and a heat kernel

**OPEN.** Strong BSD in rank at least two remains open here. The heat identity below gives exponential convergence to an analytic quantity. Exponential convergence alone does not identify that quantity with the order of Sha.

**CONDITIONAL inputs.** Throughout, the source version is da599f2cecbc41da346df8a6f7af76ef37f27771 in [OpenAI Math](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771). I use the December elliptic RH manuscript, Theorem 1.1 and the explicit formula behind Corollary 1.4 (proof via Lemma 11.13), as hypotheses. The December BSD rank manuscript Theorem 1.1 identifies the analytic rank with the rational rank when comparing the two kernels. Finiteness of Sha uses the finiteness manuscript Theorem 1.1. Low-rank arithmetic comparisons use these together with October exact BSD Theorem 1.1 via Kummer exactness. I assume no higher-rank formula. These manuscripts are unrefereed.

## 1. Normalizations

**PROVED.** Write $`y=j\log p,\ b_y=A(p^j)/(jp^j)`$, using $`A(p^j)=a_p^j`$ at bad primes. For $`F(t)=-\sum_y y b_y(t-y)_+`$, the statistic is $`T_t=2F(t)/t^2`$. Since $`2y\int_y^L(t-y)t^{-3}dt=(1-y/L)^2`$, exactly
```math
\int_0^L T_t\,dt/t=-W(L),\qquad W(L)=\sum_{y<L}b_y(1-y/L)^2.
```

**CONDITIONAL.** Put $`a=\gamma+\log(2\pi/\sqrt N)`$, $`c=L^{(r)}(E,1)/r!`$, and let $`u>0`$ enumerate ordinates of noncentral zero pairs with multiplicity. Use
```math
F(t)=rt^2/2+at+G(t)-D(t),\quad
 G(t)=2\sum_{u>0}(1-\cos ut)/u^2,\quad D(t)=\zeta(2)-\operatorname{Li}_2(e^{-t}).
```
Indeed the Laplace transform of $`F`$ times $`z^2`$ is $`L'/L(1+z)`$ for real $`z>1/2`$. The completed product centered at 1 contributes $`r/z+\sum 2z/(z^2+u^2)`$ by parity and order one, and removing the completion adds $`a-\sum_{m\ge1}z/[m(m+z)]`$. These are the Laplace transforms of the displayed terms multiplied by $`z^2`$, with absolute convergence by the order-one zero bound. Uniqueness gives the formula. Section 1 of [`asymptotic.md`](asymptotic.md) then gives
```math
W(L)=\log c+r(3/2-\gamma-\log L)+2a/L+2\int_L^\infty(G-D)(t)t^{-3}dt .
```
For clarity, integration gives an undetermined constant in place of $`\log c+r(3/2-\gamma)`$. Taking the average of $`W(x/z)`$ with density $`e^{-x}x^2/2`$ gives $`\log L(E,1+z)`$ first by summation for $`z>1/2`$, then by real analytic continuation to $`z>0`$. The average logarithm of $`x`$ is $`3/2-\gamma`$. The $`O(1/L)`$ remainder after the constant and log is integrable under this scaling and averages to $`O(z)`$, fixing the constant. Thus the scale note’s scale integral, including its sign, follows on taking the limit.

## 2. An exponential replacement

**CONDITIONAL.** For $`s>0`$, define
```math
h_s(y)=\operatorname{erf}(y/(2\sqrt s))/y,\quad h_s(0)=(\pi s)^{-1/2},
 \qquad B_s=\int_0^\infty\frac{h_s(0)-h_s(y)}{e^y-1}dy,
```
```math
W_s^H=\sum_y b_y\operatorname{erfc}(y/(2\sqrt s)),\qquad
 Q_s^H=W_s^H-a h_s(0)+B_s.
```
Then, with $`E_1(x)=\int_x^\infty e^{-v}dv/v`$,
```math
\boxed{Q_s^H+\tfrac r2(\log s+\gamma)=\log c+\sum_{u>0}E_1(su^2).} \tag{H}
```
The residual is positive, decreasing, and bounded by
$`s^{-1}e^{-su_1^2}\sum u^{-2}`$ for first positive ordinate $`u_1`$.

**Proof.** Write $`g_s(y)=h_s(0)e^{-y^2/(4s)}`$. Absolute convergence permits differentiation on compact positive $`s`$-intervals by the Hasse bound. Since $`2s\partial_s\operatorname{erfc}(y/(2\sqrt s))=yg_s(y)`$,
```math
2s\partial_s W_s^H=-\int_0^\infty F(t)g_s''(t)\,dt .
```
The half-line Gaussian has mass one and cosine transform $`e^{-su^2}`$. Two integrations by parts against each term of $`F`$ give contributions to the integral $`r,\ a h_s(0),\ 2\sum e^{-su^2},\ -\int_0^\infty(g_s(0)-g_s(t))/(e^t-1)\,dt`$, respectively. For the last term use $`g_s-g_s(0)`$ before integrating by parts, since $`D'=-\log(1-e^{-t})`$ diverges at zero. Both boundary terms vanish. Interchange for $`G`$ follows from $`\sum u^{-2}<\infty`$ before integration by parts. Now $`2s\partial_s h_s=-g_s`$, proving (H) up to an additive constant.

To fix it, average $`W(t)`$ with signed density $`t^2 g_s''(t)/2`$ on the half-line. Two integrations by parts on each $`(t-y)_+^2`$ give precisely $`W_s^H`$. The interchange is absolutely convergent for fixed $`s`$. The density has mass one and log moment
$`3/2+\int g_s(t)\log t\,dt=3/2+(\log s-\gamma)/2`$
by the gamma integral. It is a fixed rapidly decreasing signed density dilated by $`\sqrt s`$, with finite absolute inverse first moment before dilation. The Riesz expansion above therefore identifies the constant as $`\log c`$ since $`B_s=O(s^{-3/2})`$ by $`1-e^{-x}\le x`$ in the erf integral.

**CONDITIONAL finite variant.** Put $`k_s(y)=\operatorname{erfc}(y/(2\sqrt s))/y`$. Replace $`W_s^H`$ by
```math
W_{s,L}^H=\sum_{y<L}b_y\{\operatorname{erfc}(y/(2\sqrt s))-(y/L)\operatorname{erfc}(L/(2\sqrt s))\}.
```
Integrating $`F''`$ twice gives
```math
W_s^H-W_{s,L}^H=-F(L)k_s'(L)-\int_L^\infty F(t)k_s''(t)dt .
```
The subtraction makes the weight continuous at $`L`$, so no bound on $`F'(L)`$ is needed. For $`L\ge1`$, $`|F(t)|\ll_E t^2`$ on the tail. Since $`k_s''\ge0`$, integrating $`t^2k_s''`$ twice reduces the bound to a constant times $`L^2|k_s'(L)|+Lk_s(L)+\int_L^\infty k_s(t)dt`$. For $`s=\eta L`$, fixed $`\eta>0`$, this is $`O_{E,\eta}(\sqrt L e^{-L/(4\eta)})`$ by the Gaussian tail bound. Balancing exponents with $`\eta=1/(2u_1)`$ gives $`O_E(\sqrt L e^{-u_1 L/2})`$. Any fixed positive $`\eta`$ gives exponential decay without knowing a zero.

**CONDITIONAL match and OPEN comparison.** Let $`H(P)=\langle P,P\rangle`$, $`R=\det H`$ in a free basis, $`d=\#E(\mathbb Q)_{\rm tors}`$, $`b=\Omega_E\prod c_p`$, and $`\Theta(\tau)=\sum_P e^{-H(P)/\tau}`$. For arbitrary $`\tau>0`$, Poisson summation gives exactly
```math
\frac{\exp(Q_s^H)\Theta(\tau)^2}{b}
 \left(\frac{\sqrt{s e^\gamma}}{\pi\tau}\right)^r
 =M_E\,\exp\!\left(\sum E_1(su^2)\right)
 \left(\sum_{v\in\Lambda^*}e^{-\pi^2\tau\|v\|^2}\right)^2 .
```
Here $`\Lambda`$ is the free height lattice. Taking $`\tau=s`$ gives exponential accuracy in $`s`$ on both sides, also with the finite variant. Taking $`\tau=\sqrt{s e^\gamma}/\pi`$ removes the explicit rank factor but reduces the dual decay to exponential in $`\sqrt s`$. No arithmetic information about $`\#\mathrm{Ш}`$ has been inserted.

## 3. Curves and controls

**HEURISTIC numerical checks.** The eight minimal models and input bases in [`numerics/gens.txt`](../numerics/gens.txt) are the corresponding rows of John Cremona's ecdata allgens table, https://raw.githubusercontent.com/JohnCremona/ecdata/master/allgens/allgens.00000-09999 (file SHA-256 d4200efe89ce8cb7874040711878fa11f04468e3181e9b8e43fd0f84ae0f1175). These are Cremona labels. No tabulated BSD quotient or analytic Sha order is an input. PARI checked the conductor, minimal change of variables, points, torsion, rank bounds by descent and saturation through 101. Treat full generation as a table input. The height Gram determinant uses ellheightmatrix, the period is the first real period times two for positive discriminant and once otherwise. The analytic derivative from ellanalyticrank divided by the factorial agreed with a direct lfun series coefficient to $`10^{-20}`$ absolute. The linear coefficient of $`\log(L(E,1+z)/z^r)`$ checked against $`a`$. The tests are floating point, with no independent certification of every input.

| Curve | $`r`$ | $`d`$ | $`\prod c_p`$ | $`\Omega`$ | $`R`$ | $`c`$ | $`M_E`$, rounded | $`u_1`$, sampled |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 11a1 |0|5|5|1.2692093|1|0.25384186|1|6.36261|
| 37a1 |1|1|1|5.9869173|0.051111408|0.30599977|1|5.00317|
| 389a1 |2|1|1|4.9804251|0.15246018|0.75931650|1|2.87610|
| 433a1 |2|1|1|4.2147102|0.22469416|0.94702078|1|3.13653|
| 571a1 |0|1|1|0.43234126|1|1.7293650|4|1.27440|
| 571b1 |2|1|1|5.0953146|0.17725314|0.90316052|1|2.49870|
| 1088j1 |2|2|4|3.4388774|0.53166563|1.8283329|1|2.68864|
| 5077a1 |3|1|1|4.1516880|0.41714356|1.7318499|1|2.05247|

**CONDITIONAL control, 571a1.** The computed descent tuple $`[0,0,2,[]]`$ gives a separate check of two independent order-two classes via the Cassels pairing. Here is a small bound sufficient to determine the entire order under the named low-rank inputs, without trusting decimal recognition. The model has discriminant $`-571`$, conductor 571 and a split multiplicative fiber of type $`I_1`$ ($`a_{571}=1`$). Thus its sign is positive and the component product is one. The orders at 5 and 7 are 8 and 6, and at 11 it is 7, so reduction on prime-to-characteristic torsion gives trivial torsion. Split the modular Mellin integral at the Fricke fixed point. This gives $`L(1)=2\sum a_n q^n/n`$, $`q=\exp(-2\pi/\sqrt{571})`$. Point counting and Hecke recursion through 40 give, in order,
```math
1,0,2,-2,-2,0,2,0,1,0,5,-4,3,0,-4,4,0,0,0,4,
 4,0,4,0,-1,0,-4,-4,9,0,5,0,10,0,-4,-2,-7,0,6,0.
```
Using $`0.768785<q<0.768786`$ in the polynomial gives a value between 1.729 and 1.730. The bound $`|a_n|\le d(n)\sqrt n\le2n`$ gives tail at most $`4q^{41}/(1-q)<0.00037`$. Hence rank zero by the rank hypothesis. Write $`x^3-x^2-929x-42379/4=(x-e)((x-A)^2+B^2)`$. The unique real root satisfies $`35<e<36`$, $`A=(1-e)/2`$, and $`B^2=42379/(4e)-A^2<14`$. Thus $`52<e-A<54`$. The full real period is
```math
\int_e^\infty\frac{dx}{\sqrt{x-e}\sqrt{(x-A)^2+B^2}}
 \in \left[\frac{\pi}{\sqrt{54}\sqrt{1+14/52^2}},\,\frac{\pi}{\sqrt{52}}\right].
```
This puts $`L(1)/\Omega`$ strictly between 3 and 5. Under the finiteness and low-rank hypotheses it is an integer, necessarily 4.

## 4. Scale tests through ten million

**HEURISTIC numerical checks.** PARI ellap supplied traces on all 664579 primes through $`10^7`$, including bad primes. Frobenius power recursion and a separate geometric recursion at bad primes gave the prime powers. The integral of $`T_t/t`$ was computed independently interval by interval from the two running sums $`\sum y b_y,\sum y^2 b_y`$ at sorted prime powers. The maximum absolute difference against $`-W`$ on 64 rows was $`2.39\cdot10^{-16}`$ or less. No adjustment to the scale note’s constants was indicated.

The table uses $`L=\log(10^7)`$. The raw error is $`W-\log c-r(3/2-\gamma-\log L)`$. The raw ratio divides $`\exp W\,\Theta(L)^2`$ by $`(\pi e^{3/2-\gamma})^r b h_0`$, with $`h_0=4`$ on 571a1 and 1 everywhere else. **In higher ranks this is a test against a benchmark, not a computation of Sha.** The heat column gives the additive error versus $`\log c`$ of the finite (H) using the sampled $`u_1`$. Numbers near machine precision have no meaningful sign.

| Curve | $`T_L`$ | raw error | $`\Delta`$ from (1) | raw ratio | finite heat error |
|---|---:|---:|---:|---:|---:|
| 11a1 |0.14016|+0.14556|0.000985|1.15668|below $`10^{-14}`$|
| 37a1 |1.06602|+0.07076|0.001451|1.07333|below $`10^{-14}`$|
| 389a1 |1.92448|−0.07348|0.003168|0.92915|$`2.34\,10^{-11}`$|
| 433a1 |1.91560|−0.08023|0.003072|0.92291|$`2.73\,10^{-12}`$|
| 571a1 |−0.09055|−0.09189|0.008569|0.91220|$`3.21\,10^{-6}`$|
| 571b1 |1.90401|−0.09675|0.003709|0.90778|$`5.17\,10^{-10}`$|
| 1088j1 |1.85944|−0.13651|0.003952|0.87240|$`1.08\,10^{-10}`$|
| 5077a1 |2.77027|−0.23030|0.005727|0.79429|$`3.02\,10^{-8}`$|

**CONDITIONAL shape and HEURISTIC check of (1) in [`asymptotic.md`](asymptotic.md).** The raw error is
```math
\frac{2a}{L}+\frac{2S_2-\zeta(2)}{L^2}
 +\frac4{L^3}\sum_{u>0}\frac{\sin(uL)}{u^3}+O_E(L^{-4}),\qquad S_2=\sum_{u>0}u^{-2}.
```
This follows by two integrations by parts in the cosine tail. For a sharper comparison the code uses the exact expression
```math
\Delta=\frac{2}{L^2}\left[S_2-\sum_{u>0}
 \frac{\cos x-x\sin x+x^2\operatorname{Ci}(x)}{u^2}\right],\qquad x=uL .
```
Here $`S_2=[z^{r+2}]L(E,1+z)/c+\pi^2/12-a^2/2`$ by the completed product. For the oscillating part, PARI lfunzeros searched $`[0.1,50]`$. Assuming no missed zeros through 50 including below 0.1, the discarded contribution is at most $`8(S_2-\sum_{u\le50}u^{-2})/(50 L^3)`$ by integration by parts. The largest observed discrepancy divided by this bound was 0.037 or less. The signed residuals were positive and decreased in all eight sequences. This does not certify the zero samples.

For 389a1 the heat errors at $`L=4,8,12,\log(10^7)`$ were $`1.77\,10^{-3},3.92\,10^{-6},1.01\,10^{-8},2.34\,10^{-11}`$. For 5077a1 they were $`1.61\,10^{-2},1.76\,10^{-4},2.40\,10^{-6},3.02\,10^{-8}`$. These include the finite cutoff correction. The positive spectral $`E_1`$ sum is the prediction for the infinite heat weight only. The primal theta sum used $`H\le46\tau`$ and coordinate bounds from the inverse Gram diagonal, counting each lattice point with its torsion multiplicity. At the eight tabulated scales per curve, its normalized value agreed with the corresponding independently enumerated dual sum to $`3\cdot10^{-15}`$.

## 5. A rank-free finite kernel with exponential error

**CONDITIONAL.** This version has nonnegative cutoff weights, no zero input, no rank input in the statistic and no explicit archimedean correction other than the scale. Let $`Y_i`$ be iid uniform on $`[1,2]`$, $`t=Y_1+\cdots+Y_m,\ m\ge4`$, and set
```math
w_m(y)=\Pr(t>y),\quad \ell_m=\mathbb E\log t,\quad
 \tau_m=e^{\gamma+\ell_m}/\pi,\quad P_m=\sum_y b_y w_m(y).
```
Only $`p^j<e^{2m}`$ occur. For some $`\epsilon_E>0`$,
```math
\boxed{\frac{\exp(P_m)\Theta(\tau_m)^2}{b}=M_E(1+O_E(e^{-\epsilon_E m})).}\tag{U}
```
The same holds with the theta sum restricted to $`H(P)\le m^2`$. The extra error is $`O(e^{-m^2/(2\tau_m)})`$ relative to the full theta sum by comparing with $`\Theta(2\tau_m)`$ and using Poisson summation.

**Proof.** Let $`P(t)=\sum_{y<t}b_y`$. In distributions $`P=(t^2W(t)/2)''`$. In the expression of §1 for $`W`$, the constant parts of $`G-D`$ and $`2a/t`$ disappear upon this differentiation. Substitute $`x=tv`$ in the remaining integral. Differentiating the oscillatory terms twice gives the exact averaged formula
```math
P_m=\log c-r(\gamma+\ell_m)+
 \sum_{k\ge1}\mathbb E E_1(kt)
 +2\sum_{u>0}\int_1^\infty \Re\!\left(\left[e^{3iuv/2}\operatorname{sinc}(uv/2)\right]^m\right)\frac{dv}{v}. \tag{5}
```
Here the real part is taken **after** raising the complex characteristic function to the power $`m`$, and $`\operatorname{sinc} x=\sin x/x`$. To justify this step, first pair against the second derivative of the density of $`t`$, which is continuous and compactly supported. The undifferentiated cosine series times $`v^{-3}`$ is absolutely integrable in the sum and integral since $`\sum u^{-2}<\infty`$. Integrate by parts twice for each frequency and each $`v`$. The resulting integrals converge absolutely after averaging since
```math
\left|\int_1^\infty\mathbb E\cos(uvt)\frac{dv}v\right|
 \le \rho^{m-2}\frac{2}{u^2},\qquad
 \rho=\sup_{x\ge u_1/2}|\operatorname{sinc} x|<1 .
```
The real exponential terms give the indicated $`E_1`$ terms and their sum is at most $`-\log(1-e^{-m})/m`$. Thus the additive error versus $`\log c-r(\gamma+\ell_m)`$ is bounded by $`4S_2\rho^{m-2}-\log(1-e^{-m})/m`$. Since $`\tau_m\asymp m`$, Gaussian Poisson summation proves (U). This derivation averages the sharp cutoff before summing the zero terms. It requires no pointwise convergence of a conditionally convergent zero series.

**CONDITIONAL extension to whole good factors.** In addition assume the standard analytic continuation and nonvanishing of normalized $`\operatorname{Sym}^2 E`$ near 1 as used in [`twists.md`](twists.md) §2 (also implied by the supplied RH manuscript Theorem 1.3 for $`m=2`$). For $`V(t)`$ and $`Z(t)`$ as in [`volume.md`](volume.md),
```math
\mathbb E\log\frac{h V(t)}{\sqrt2\,Z(t)^2}
 =\log(h/M_E)+O_E(e^{-\epsilon_E m}),\qquad h=\#\mathrm{Ш}. \tag{6}
```
This concerns a new, $`m`$-dependent smoothing and does not claim that rate for the fixed test function in volume (2).

**Proof.** Write $`U(z)=\mathbb E e^{zY_1}=(e^{2z}-e^z)/z`$. For $`\beta_p=a_p^2/p-1`$ and fixed $`\alpha\in[1/2,1]`$, the smoothed sum of $`\beta_p/p`$ over good $`p\le e^{\alpha t}`$ equals
```math
\frac{1}{2\pi i}\int_{(1/m)} g(z/\alpha)U(z)^m\frac{dz}{z},
 \qquad g(z)=\sum_{p\nmid N}\frac{\beta_p}{p^{1+z}}.
```
This is Laplace inversion of $`w_m`$. The symmetric square logarithm up to absolutely convergent terms continues $`g`$ to a disk around zero. Shift only the segment $`|\Im z|\le\delta`$ to $`-\delta`$, with $`\delta>0`$ small enough for all $`\alpha`$. The left edge is exponentially small by $`|U|\le e^{-\delta}`$. On the horizontal edges and remaining vertical rays $`|U|\le\rho'<1`$ for sufficiently large $`m`$, by the strict characteristic function bound away from zero, continuity on compacta and $`U=O(1/|z|)`$ at infinity on the strip. Retain two factors for integrability. Absolute convergence on the right bounds $`g`$ there by $`O(m)`$. The result is $`g(0)+O(e^{-\epsilon m})`$, uniformly. The same argument with
```math
\frac{d}{d\alpha}\mathbb E\sum_{p\le e^{\alpha t}}\frac1p
 =\frac{1}{2\pi i\alpha^2}\int_{(1/m)} U(z)^m
 \sum_p\frac{\log p}{p^{1+z/\alpha}}\,dz
```
gives $`1/\alpha+O(e^{-\epsilon m})`$, by the simple pole of the prime series with residue 1 in its argument from the zeta logarithmic derivative. The derivative formula follows by evaluating the density at $`(\log p)/\alpha`$. Integrate over $`[1/2,1]`$. The extra whole-factor squares contribute $`-\tfrac12\log2+O(e^{-\epsilon m})`$ since their coefficients are $`(\beta_p-1)/(2p)`$. Higher powers cost $`O(e^{-m/6})`$ by summing $`O(p^{-3/2})`$ for $`p>e^{t/3}`$ and $`O(e^{-t/2})`$ per smaller prime. Bad factors have exponential tails. Finally $`V=b/\prod_{p\le e^t} L_p(E,1)`$ once all bad primes occur, and $`Z(t)=d(e^\gamma t)^{r/2}R^{-1/2}(1+O_E(e^{-\epsilon t}))`$ by Poisson and truncation. Equation (5) now gives (6).

**CONDITIONAL extension to twists.** Assuming in addition the uniform progression first-moment estimate (2) in [`twists.md`](twists.md), with its stated local comparison and bounds on the main term and derivative, the same averaging gives
```math
\mathbb E\log(\sqrt2\, Z(t)^2 U_{X_m}(t))=\log M_E+O_E(e^{-\epsilon_E m}),
 \qquad X_m=\exp(\exp(3m)).
```
Indeed, for all large $`m`$ the bad and 2, 3 factors are forced. The unforced tail has $`\log D_p(0)=\beta_p/p+O(p^{-2})`$, hence exponentially small averaged logarithm by the argument for $`g`$. The first-moment relative error is smaller than exponential by $`\log H=O_E(e^{2m})`$, and the odd derivative correction is $`O_E(e^{-m})`$. The uniform progression estimate is an additional hypothesis here. I did not verify that step of the twist argument.

**OPEN obstruction.** The analytic errors in (H) and (U) and the dual lattice error can all be made exponentially small independently. This works for arbitrary unrelated positive definite lattices of matching rank, with their own regulators replacing $`R`$. Good convergence alone cannot single out the arithmetic lattice or its Sha factor. A genuine next target is an arithmetic comparison of the finite quantity in (6) with zero, for example a two-sided $`o(1)`$ bound using the image and relaxed torsors in volume (1) that never uses $`c`$ or assumes $`M_E=h`$.

**HEURISTIC checks of (U) and (H).** The finite weights use
$`m!\,w_m(y)=\sum_{j=0}^m(-1)^j\binom mj(2m-y-j)_+^m`$
by inclusion-exclusion in a cube. Integrating $`\log t`$ on that cube with $`m`$ successive primitives gives
```math
\ell_m=(m!)^{-1}\sum_{j=0}^m(-1)^j\binom mj(2m-j)^m(\log(2m-j)-H_m),
 \quad H_m=\sum_{i=1}^m1/i .
```
For example $`\tau_8=6.78736045`$. The full-theta left side of (U) was as follows, including the torsion factor in both copies of theta.

| Curve | $`m=4`$ | $`m=6`$ | $`m=8`$ |
|---|---:|---:|---:|
|11a1|1.000378|1.000014|1.000001|
|37a1|1.000652|1.000012|1.000001|
|389a1|1.024373|0.995823|0.999248|
|433a1|1.004640|0.998641|1.000421|
|571a1|3.363924|4.459849|3.845629|
|571b1|0.967935|1.005246|1.007349|
|1088j1|1.009590|1.010787|0.997106|
|5077a1|1.027425|1.021660|1.010723|

The rate is curve dependent and there is no monotonicity assertion. The small first ordinate on 571a1 makes it a useful slow control. Separately, using the original erfc weight of (H) at $`s=1/2,1,2`$, simply stopping at $`10^7`$, the maximum discrepancy from the $`E_1`$ prediction through ordinate 50 was $`7.6\cdot10^{-16}`$ or less, at the precision of the numerical check. See [`numerics/uniform.csv`](../numerics/uniform.csv).

## 6. Isogeny test

**PROVED for the two explicit curves by finite computation and elementary descent.** A common analytic kernel at the same scale cannot turn $`\Theta^2`$ into an exact identity up to curve constants for all scales, even in rank two. The model 1088j1 has the rational point $`(3,0)`$ of order two. Vélu quotient by it gives 1088j2, with coefficients $`[0,1,0,-65,-161]`$. Thus the $`L`$-functions agree. Both torsion orders are two. Their shortest heights are different, as can be verified without assuming the bases are complete.

Here is an interval proof of the last claim. On either $`y^2=x^3+x^2+ax+b`$, doubling has homogeneous forms
```math
F(U,V)=U^4-2aU^2V^2-8bUV^3+(a^2-4b)V^4,\quad
 G(U,V)=4V(U^3+U^2V+aUV^2+bV^3).
```
They are coprime by nonsingularity (at a finite root the numerator equals the squared cubic derivative). Each coefficient has magnitude below 5000. For coprime integral $`U,V`$, put $`M=\max(|U|,|V|)`$. The eight rows of the Sylvester matrix represent $`F,G`$ times the four degree-three monomials. Its nonzero determinant $`D`$ is divisible by the evaluated gcd of $`F,G`$, by applying the adjugate to get both $`DU^7`$ and $`DV^7`$. The same identities give
```math
|D|M^7\le 8!\,5000^7 M^3\max(|F|,|G|).
```
After cancellation the maximum is at least $`M^4/(8!\,5000^7)`$ and at most $`5\cdot5000 M^4`$. Hence $`|h_x(2P)-4h_x(P)|<72`$, so $`4^{-7}h_x(2^7P)`$ has error at most $`24/4^7`$ by telescoping. Using integer bit lengths and $`0.69314<\log2<0.69315`$, [`numerics/height_bounds.py`](../numerics/height_bounds.py) gives the following enclosing intervals for the diagonal entries $`A,B`$ and off-diagonal $`C`$ via the sum of the two basis points.

| Curve | $`A`$ | $`B`$ | $`C`$ |
|---|---|---|---|
|1088j1|[.6327,.6358]|[.9589,.9620]|[.2762,.2807]|
|1088j2|[.4787,.4818]|[1.1903,1.1934]|[.1995,.2041]|

**Short-point certificate.** We can dispense with the completeness assumption by sharpening the naive-height bound. In the row order $`U^3 F,U^2VF,UV^2 F,V^3 F`$, followed by the corresponding four multiples of $`G`$, use the following two integer row combinations on each curve. Direct multiplication gives $`d U^7,d V^7`$ respectively, where $`d`$ is the first entry of the first row.
```math
\begin{array}{rrrrrrrr}
17408&69620&-98136&-207324&-17405&-175661&279941&623301\\
0&-12&-8&404&3&-1&125&-1103\\
2367488&-2262700&-101725816&-210814044&565675&-52077581&-547243419&-1593872019\\
0&-12&-8&1044&3&-1&325&4217
\end{array}
```
The row norms in $`\ell^1`$ are below $`2^{21}`$ on the first curve and $`2^{32}`$ on the second. By the same gcd argument,
$`h_x(2P)\ge4h_x(P)-e\log2`$
with $`e=21,32`$, respectively. Thus $`H(P)\le\log 2`$ implies $`h_x(P)\le(1+e/3)\log2`$. The only possible finite rational abscissas are $`u/v`$ in lowest terms with $`v`$ a positive square and $`\max(|u|,v)\le256,4096`$, respectively. Indeed the monic cubic gives $`2\operatorname{ord}_p y=3\operatorname{ord}_p x`$ at every denominator prime. The integer $`u^3+u^2v+auv^2+bv^3`$ must be a square. The exhaustive loops in [`numerics/height_bounds.py`](../numerics/height_bounds.py) check both row identities, enumerate exactly this box, exclude the single root of the cubic giving rational 2-torsion, and retain any candidate whose lower bound at four and seven doublings is at most $`0.69315`$. The surviving $`x`$ are $`-1,1`$ on the first curve and $`-5,27`$ on the second. The enclosing intervals are exactly the two intervals for $`A`$ above, respectively. This also rules out further torsion.

**Rank and saturation.** Translate the rational 2-torsion point to the origin. In the form $`y^2=x(x^2+ax+b)`$ the parameter pairs are now $`(10,8)`$ and $`(-20,68)`$. The 2-isogeny from the first to the second has $`x'=x+a+b/x`$, $`y'=y(1-b/x^2)`$. The dual uses the second parameters and scales the resulting coordinates by $`1/4,1/8`$. For each curve the map to square classes takes $`O`$ to 1, $`(0,0)`$ to $`b`$, and another point to its abscissa. It is a homomorphism since the abscissas on a nonvertical line multiply to the squared intercept when nonzero, and the other two multiply to $`b`$ when the line passes through $`(0,0)`$. Vertical lines give inverse pairs. Its kernel is the incoming isogeny image. Indeed the outgoing abscissa is $`(y/x)^2`$, and solving $`x'=x+a+b/x`$ for a nonzero square $`x'`$ gives discriminant $`y'^2/x'`$, a square. Then take $`y=\pm x\sqrt{x'}`$. The rescaling for the dual preserves square classes, and neither value of $`b`$ is a square.

Odd valuations of $`x`$ can occur only at primes dividing $`b`$, by the cubic equation. This gives at most four classes on the first curve, and at most four on the second since $`x\ge0`$ there and $`68=4\cdot17`$. Thus $`[E:2E]\le4\cdot4/2=8`$ on rational points of the first curve. The division by two accounts for the dual kernel, which meets the outgoing image trivially since the second $`b`$ is nonsquare. Since the 2-torsion has order two, the rank is at most two. The Gram intervals give positive determinant, hence rank two on both isogenous curves. In a rank-two lattice with shortest squared length $`\mu`$, the area is at least $`\sqrt3\,\mu/2`$ by completing a shortest vector to a basis and reducing the parallel component of the other vector. The two listed spans have area $`<0.79`$ from the Gram intervals. On both curves this is strictly below twice the lower bound for the full lattice area from the short-point certificate. The indices are therefore one.

In each case $`B>A>2|C|`$. When both coordinates are nonzero, the form is at least $`A+B-2|C|>A`$ by $`2|ij|\le i^2+j^2`$. The minimum is thus $`A`$, on opposite sides of $`9/16`$ for the two curves. As $`\tau\downarrow0`$, the ratio of the two theta functions tends to one but the first nonconstant exponent differs. This already rules out a constant ratio. In fact it cannot be constant along **any unbounded sequence** of common scales. For a binary Gram matrix $`G`$, its inverse is a 90-degree integral change of basis of $`G/\det G`$. The determinant intervals from the displayed boxes place the dual minima $`A/\det G`$ on opposite sides of 1.1. Poisson summation then gives a nonzero leading exponential difference from the limiting ratio for all sufficiently large scales. This obstructs exact equality at finite scale without a lattice-dependent correction. It is compatible with exponential convergence.

**HEURISTIC.** PARI gave equal regulators, half the period and twice the component product on the second curve. The computed ratio $`\Theta_{1088j2}^2/\Theta_{1088j1}^2`$ was 1.15284685 at $`\tau=.25`$ and 1.000000072 at 2. For $`Z(t)`$ at $`t=.75`$, the squared ratio was 2.710749, reflecting the split at $`9/16`$. See [`numerics/isogeny.csv`](../numerics/isogeny.csv).

## 7. Tests of the fixed smooth volume and twist formulas

**HEURISTIC numerical tests.** To specify the smooth cutoff used for [`volume.md`](volume.md) (2) and [`twists.md`](twists.md) (1), put $`x=(v-1.01)/.98`$,
```math
h(v)=\{1+\exp(1/(1-x)-1/x)\}^{-1}\quad(0<x<1),\qquad \Phi=\phi=-h'.
```
Extend $`h`$ by 1 on the left and 0 on the right. Here $`h(v)`$ denotes a tail function only. For the volume formula, use the finite duality identity (1) from that note, so the log integrand is
```math
\log(bh_0)-\sum_{p\mid N\ \mathrm{or}\ \log p\le t}\log L_p(E,1)-\tfrac12\log2-2\log Z(t).
```
There is an important small-scale convention. The volume column uses the forced-prime sum, including bad primes beyond the cutoff in accordance with $`b_0`$. The ordinary whole-product column cuts off every prime at the same threshold. The arithmetic order in higher ranks remains a benchmark. This method does not enumerate $`J_S`$ independently.

For the twist formula I made two separate tests.

**HEURISTIC direct finite test.** For $`T=.75,.765,.78`$, the entire support has $`H(t)=24N`$. The table shows the exponential of the left side with the actual squarefree progression and $`X=\exp(\exp(3T))`$, using the conditional low-rank equality $`b U_j(n)=L^{(j)}(E^{(n)},1)`$. This equality uses no higher-rank leading coefficient. A dash means zero weight, so the logarithm is undefined. Small $`T`$ is outside the claimed eventual positivity regime.

| Curve | .750 | .765 | .780 | predicted limit $`M_E`$, rounded |
|---|---:|---:|---:|---:|
|11a1|1.28145|0.96002|1.00501|1|
|37a1|0.95065|1.22164|1.21281|1|
|389a1|—|0.33126|2.70008|1|
|433a1|0.40166|8.12998|0.46447|1|
|571a1|$`8.93\,10^{-13}`$|1.27585|6.48336|4|
|571b1|$`1.70\,10^{-12}`$|3.24549|1.30800|1|
|1088j1|$`3.07\,10^{-34}`$|0.73091|—|1|
|5077a1|—|—|—|1|

For 389a1 at .75 the sole eligible twist $`n=18673`$ had descent bounds $`[2,2]`$. For 5077a1 the first candidate $`121849=7\cdot13^2\cdot103`$ is not squarefree. To exercise the odd high-rank branch I set $`X=243697/1.5`$, $`T=0.828252652389375`$, and narrowed the outer density to $`[1.1,1.9]`$ by affine rescaling to keep $`H=24N`$. The sole term $`243697=379\cdot643`$ gave $`L'=5.52269659`$ and the exponentiated average 1.98507. The number of terms, log point average and twist weights are in [`numerics/twists.csv`](../numerics/twists.csv). The fluctuations are large. These tests exercise the normalization and do not reach the asymptotic regime.

The central evaluations used Fricke splitting with $`q_n=n\sqrt N/(2\pi)`$, coefficients $`a_k`$ of the Dirichlet series of the original curve, and the real character $`\chi_n`$. The kernels in $`2\sum a_k\chi_n(k)K(k/q_n)/k`$ are $`K(x)=e^{-x}`$ for even sign and $`K(x)=E_1(x)`$ for odd sign, from integrating the exponential or integrating it against the Fricke log. The cut was $`40q_n`$. In the odd case the code accumulates $`E_1`$ backwards by Simpson integration and switches to a direct special function for the smallest 1500 indices. Changing 40 to 32 for the first twist per curve changed each value by less than $`3\cdot10^{-15}`$. A threshold of $`10^{-10}`$ labels numerical zeros. PARI independently gave $`L'=3.9181909630982842`$ for the twist of 37a1 by 14209. Of the 247 distinct curve-discriminant pairs, all passed the conductor, real period and component checks. On all 196 even-sign pairs, the central value divided by the twist's $`\Omega\prod c_p/d^2`$ was within $`5.7\cdot10^{-14}`$ of a square integer. The 171 positive squares, multiplied by the local 2-torsion product, satisfied the predicted $`2^{r+\dim\mathrm{Ш}[2]}`$ divisibility in the volume note. This is a numerical consistency check using low-rank BSD.

**HEURISTIC large-scale diagnostic.** At $`T=8`$, $`\log X=e^{24}`$, so actual enumeration of the family is infeasible. Here the twist column is the log statistic with **only the leading first-moment term** in place of $`U_X`$. It tests the local factors and smoothing. It does not test the progression error. The volume column uses $`h_0`$ as in §4 and the whole-factor product, including all bad primes. The last column tests the prime-square correction and is the average logarithm of the whole product cut off at $`e^t`$ minus the sharp prime-power sum plus $`\log(2)/2`$.

| Curve | volume (2) | twist main log | twist target log | square residual |
|---|---:|---:|---:|---:|
|11a1|−0.000420|0.000148|0|0.000387|
|37a1|0.001888|−0.002164|0|−0.001925|
|389a1|−0.007300|0.006903|0|0.006724|
|433a1|−0.002200|0.001853|0|0.002437|
|571a1|0.010394|1.375377|1.386294|0.006145|
|571b1|−0.003088|0.003207|0|0.006548|
|1088j1|−0.005718|0.005461|0|0.005584|
|5077a1|0.001638|−0.001692|0|0.003838|

For 389a1 the volume logs for $`T=2,4,6,8`$ were $`-0.33100,-0.06617,-0.00378,-0.00730`$. The variations are consistent with a smoothed limit. Neither the limit nor the required arithmetic equality follows from these decimals.

For reproducibility the leading moment uses PARI's good-prime symmetric-square product at arithmetic argument 2. With $`q=1/p,\ D=(1+q)^2-a_p^2 q^2`$, the local moment factor in the twist note divided by the symmetric-square local factor equals $`(1-q)^2(1+q+qD)`$. This follows from the even generating series $`(1+q)/D`$. The correction was accumulated up to $`10^7`$, then all forced moment factors were removed and replaced by $`L_p(E,1)`$. For $`p>10^7`$ expanding with $`0\le a_p^2/p\le4`$ bounds the omitted log correction by $`5.1/p^2`$, hence the total by $`5.1\cdot10^{-7}`$ even summing over integers. The optional odd derivative column in [`numerics/means.csv`](../numerics/means.csv) records the averaged relative linear correction separately. It is below $`2\cdot10^{-9}`$ in magnitude at $`T=8`$. All prime thresholds were integrated with their tail probabilities. The point integral split at the jumps $`\sqrt{H(P)}/T`$, using three-node Gauss quadrature on subintervals and a local order-nine expansion for the Gaussian sum. Doubling the base subdivision count from 64 to 128 changed the log point averages by at most $`1.83\cdot10^{-10}`$.

## 8. A finite one-sided heat estimate with computable error

**CONDITIONAL.** No sampled zero or leading coefficient is required in the following estimator. Take $`T_0>0`$ and compute
```math
J=T_0^{-3}\int_0^{T_0}G(t)dt,\qquad C=T_0^2 J .
```
If $`J<1/4`$, the argument of [`asymptotic.md`](asymptotic.md) §1 gives $`S_2\le C`$. Indeed $`J=\sum 2(1-\operatorname{sinc}(uT_0))/(uT_0)^2`$, and a term with $`uT_0\le2`$ contributes at least $`4/15`$ by the alternating series, so every sinc is at most $`1/2`$. This test holds for all sufficiently large $`T_0`$. Write $`A(t)=rt^2/2+at-D(t)`$. Use
```math
\widehat W=W_{s,L}^H-F(L)k_s'(L)-\int_L^\infty A(t)k_s''(t)\,dt,\qquad
 \widehat c_{\log}=\widehat W-a h_s(0)+B_s+\tfrac r2(\log s+\gamma).
```
The boundary identity of §2 gives the exact signed formula
```math
0\le\widehat c_{\log}-\log c
 =\sum_{u>0} E_1(su^2)+\int_L^\infty G(t)k_s''(t)dt
 \le \frac C{s}e^{-s/C}-4C k_s'(L). \tag{7}
```
Indeed $`u^{-2}\le C,\ 0\le G\le4C,\ k_s''\ge0`$. Set $`s=L\sqrt C/2`$ for exponent $`-L/(2\sqrt C)`$ on both terms. The correction can be evaluated as
```math
\widehat W-W_{s,L}^H=-G(L)k_s'(L)-A'(L)k_s(L)
 -\int_L^\infty k_s(t)\left(r+\frac1{e^t-1}\right)dt.
```
This sign uses the negative boundary term $`-F(L)k_s'(L)`$ in §2. The uncorrected finite heat residual need not have a sign in general. The upper bound here applies to the adjusted statistic only.

**HEURISTIC checks of (7).** For $`T_0=5`$ only primes through 148 are needed for $`J`$. The test $`J<1/4`$ passed on all eight examples. On the 40 rows at $`L=8,10,12,14,\log(10^7)`$, every measured error lay in the interval of (7) within floating point tolerance. At the last cutoff the error and its upper bound were $`1.54\cdot10^{-6},1.91\cdot10^{-5}`$ on 389a1 and $`2.80\cdot10^{-5},3.09\cdot10^{-4}`$ on 5077a1. These bounds are wider than the observed errors when tuning to a sampled first zero. The formula is rigorous under the hypotheses, while [`numerics/upper.csv`](../numerics/upper.csv) is a floating-point evaluation.

## 9. Reproduction and remaining target

**PROVED finite computations and HEURISTIC floating-point tables.** All scripts and input/output tables are under [`numerics/`](../numerics/). The height certificate only needs Python's standard library. Table generation used Python 3.14 with cypari2 2.2.9 (PARI 2.19.1) and mpmath 1.4.1. The trace producer used Python 3.12 and cypari2 2.2.4. The retained text sums allow all analyses to run without making prime arrays again. From a working copy of [`numerics/`](../numerics/) the light checks are

~~~bash
python -B height_bounds.py
python -B isogeny.py
python -B check_twists.py
python -B report.py
python -B uniform.py
python -B twists.py
python -B upper.py
~~~

Optional full regeneration, one process at a time, using a scratch copy of the inputs and scripts. The prime sums and multiple logarithmic means are accumulated in C++ long double. The temporary prime arrays are native endian. The supplemental high prime bound 112 million is for the single odd-sign twist of 5077a1 only.

~~~bash
python -B curves.py
python -B traces.py
python -B extra.py
python -c 'import json; [print(k,v["N"],v["zeros"][0]) for k,v in json.load(open("curves.json")).items()]' > jobs.txt
for step in primes uniform twists; do
    g++ -std=c++17 -O2 "$step.cpp" -o "$step"
done
./primes < jobs.txt > sums.txt
./uniform < jobs.txt > uniform.txt
./twists < jobs.txt > afe.txt
python -B upper_jobs.py > upper_jobs.txt
./primes < upper_jobs.txt | awk '$1=="R" && $3>=8' > upper_sums.txt
~~~

The auxiliary input [`numerics/pair.txt`](../numerics/pair.txt) contains the 1088j2 row of the same ecdata source. In [`numerics/sums.txt`](../numerics/sums.txt), R records give label, $`L,W,T_L`$, scale integral, $`s`$, finite erfc sum, and signed scale discrepancy. V records give label, $`T`$, ordinary and forced log products, log moment correction relative to the good symmetric square, its log derivative correction, the forced log derivative, and smoothed prime-power log. [`numerics/upper_sums.txt`](../numerics/upper_sums.txt) repeats the R format with $`s`$ selected solely from $`J`$. [`numerics/uniform.txt`](../numerics/uniform.txt) contains label, $`m`$, the uniform prime-power and whole-factor logs, and plain erfc sums at $`s=1/2,1,2`$ for $`m=4,6,8`$ respectively. [`numerics/afe.txt`](../numerics/afe.txt) contains label, discriminant, central value or derivative, and the optional cutoff comparison.

**OPEN.** The most useful next comparison is to estimate
```math
\mathbb E\log\frac{b_0[E(\mathbb Q):\Lambda_{S(t)}]\#J_{S(t)}}
 {\sqrt2\,P_{\rm good}(t)\,Z(t)^2}=o(1)
```
directly from the arithmetic of torsors for the sum-of-uniforms law of §5, with $`P_{\rm good}(t)=\prod_{p\le e^t,\ p\nmid N}p`$. Under the finite-duality identity and (6), the left side equals $`\log(h/M_E)+O_E(e^{-\epsilon_E m})`$. Replacing the torsor count by an expression involving the leading coefficient, or rounding the numerical estimates of $`M_E`$, would assume the missing comparison.
