# A rank-zero twist sum with a moving Kummer condition

> The last sections concern growing levels. See [the later calculations](../INDEX.md#characters-and-selmer-conditions) for the effect of changing the scale.

Derivation, December 19, 2026. The new calculation gives a second evaluation of the limit in (3) of [`rational-trace.md`](rational-trace.md) using rank-zero twist data, and then inserts the original curve's Selmer group. It does **not** prove strong BSD. In the calculation with the original Selmer group I can eliminate all the nonconstant Fourier terms. The constant term still needs an independent evaluation.

I use the progression estimate (1) in [`progression.md`](progression.md) at derivative order zero as a hypothesis. I also use the rank-zero arithmetic identity below on the twists. The analytic results can instead use central values as weights. The paper inputs and the progression estimate have not been independently checked here. The symmetric-square and Rankin–Selberg inputs are the ones in [`prime-spectrum.md`](prime-spectrum.md) §§2–3. No elliptic or Dedekind Riemann hypothesis is needed in this deduction.

## 1. Two finite sums

Let $`E/\mathbb Q`$ have conductor $`N`$, equal positive ranks $`r`$, root number $`\sigma=(-1)^r`$, full real and anti-invariant periods $`\Omega^+,\Omega^-`$, full logarithmic $`x`$-height regulator $`R`$, torsion order $`d`$ and Tamagawa product $`P_E`$. Write $`C=L^{(r)}(E,1)/r!`$. Fix $`H=24N`$, a nonnegative smooth function $`\Phi`$ of integral one compactly supported in $`(1,2)`$, and $`X=\exp(100T)`$, $`T\to\infty`$. Take positive squarefree $`u\equiv\sigma\bmod H`$, $`D=\sigma u`$, $`\chi_D=(D/\cdot)`$, and $`E_D=E^{(D)}`$. Give $`D`$ the mass
```math
v_D=\frac{H}{2X}\Phi(u/X)
 \mathbf1_{\mathrm{rank}(E_D)=0}
 \frac{|\mathrm{Ш}(E_D)|P_{E_D}}{d_{E_D}^{\,2}\sqrt u}.
```
Set the mass to zero on all other twists, without evaluating their Sha. The arithmetic input is
```math
v_D=\frac{H}{2X}\Phi(u/X)L(E_D,1)/\Omega^\sigma.                 \tag{1}
```
Indeed $`D\equiv1\bmod H`$ gives fundamental discriminant, local splitting at the fixed primes and sign $`+1`$. The period is $`\Omega^\sigma/\sqrt u`$ by the minimal differential calculation in [`twists.md`](twists.md) §§1,5. This uses rank equality and rank-zero BSD for the twists. At rank zero the Sha factor is also the eventual order of the factorial-level Selmer group divided by the torsion order, assuming finite Sha. No twist regulator occurs.

For $`p\nmid H`$, set $`b=1-1/p,\ x=\chi_D(p),\ y=\chi_{D'}(p)`$. Define multiplicative coefficients $`f_D,g_{D,D'}`$ by the local polynomials in $`t`$
```math
\begin{split}
  F_p(x,t)&=1+\frac{x}{b}t+\left(\frac{x^2}{b}-1\right)t^2,\\
  G_p(x,y,t)&=1+\left(\frac{(1+1/p)(x^2 y^2-xy)}{b^2}-1\right)t .
 \end{split}                                                       \tag{2}
```
Use local polynomial 1 on $`H`$. The coefficient of $`t^e`$ is the value at $`p^e`$. The first polynomial is $`1-t^2`$ at ramification, and $`(1+xt)(1+xt/(p-1))`$ otherwise. The second only distinguishes opposite nonzero signs from the rest. Both tests use no good-prime trace of $`E`$.

Put $`A_m=\sum_D v_D f_D(m)`$, $`B_m=\sum_{D,D'}v_Dv_{D'}g_{D,D'}(m)`$, with ordered pairs including equality. For a smooth function $`w`$ equal to one near zero and supported in $`(-1,1)`$, write
```math
U_T=\sum_m A_m\frac{(-\log m)^r}{r!}w(\log m/T),\qquad
 V_T=L_H^{-1}\sum_m B_m w(\log m/T),\qquad
 L_H=\prod_{p\mid H}L_p(E,1).
```
Use the constant $`\kappa`$ in (6) of [`prime-spectrum.md`](prime-spectrum.md), for this $`E,H`$. In particular its definition there by modular degree, rational differential multiplier, component number, $`\pi`$ and the fixed local factors does not involve either period. Then for every fixed $`J>0`$,
```math
U_T=\frac C{\Omega^\sigma}+O_J(T^{-J}),\qquad
 V_T=\kappa\frac{\Omega^{-\sigma}}{\Omega^\sigma}+O_J(T^{-J}).
                                                                    \tag{3}
```
Constants throughout may depend on the fixed curve and tests. In even rank use $`Z_T=1`$. In odd rank use $`Z_T=\kappa/V_T`$, well defined for large $`T`$. Thus $`Z_T U_T/R`$ has the same limit as (3) of the rational trace note. The pair sum handles odd rank even at square conductor, without a rank-one calibration. Section 5 gives an exponential error variant.

## 2. The local calculation and its uniformity

Write $`a_p=p+1-\#E(\mathbb F_p)`$ off $`H`$, and put
```math
K_p(z)=\frac{1+p^{-1-2z}}{(1+p^{-1-2z})^2-a_p^2p^{-2-2z}},
 \quad K_p=K_p(0),\quad \mu_p=\frac{a_p}{p+1},\quad
 D_p=b(K_p+1/p),\quad c_p^*=\frac{K_p}{D_p}.
```
Here $`K_p(z)`$ is the even part of the elliptic Euler series at $`1+z`$. In particular
```math
K_p(1-\mu_p^2)=(1+1/p)^{-1},\qquad K_p(1+\mu_p)=L_p(E,1).
```
Set $`K^H(z)=\prod_{p\nmid H}K_p(z)`$, initially for $`\Re z>0`$, and
```math
M=\frac{L_H K^H(0)}{\Omega^\sigma}\prod_{p\nmid H} D_p/K_p .
```
This is positive. The first product is continued by the unitary symmetric square divided by $`\zeta^H(2+4z)`$, with the same omissions on the numerator. At zero it is regular and nonzero by Rankin–Selberg. The correction product converges absolutely since $`K_p=1+O(1/p)`$ and $`D_p-K_p=O(p^{-2})`$.

For primes in a squarefree modulus $`l`$ prime to $`H`$, the model law of the signs is independent with probabilities
```math
{\Pr}_p(0)=\frac{b}{p D_p},\qquad
 {\Pr}_p(\epsilon)=\frac{bK_p(1+\epsilon\mu_p)}{2D_p}
                      \quad(\epsilon=\pm1).                     \tag{4}
```
For any function $`h`$ on these sign vectors bounded by one,
```math
\sum_D v_D h = M\,\mathbf E h +
 O_\epsilon(X^{-1/6+\epsilon} l^{4/3})\qquad(Hl\le X^{1/2}).       \tag{5}
```
To check the normalization, specify the product $`q\mid l`$ of the ramified primes. Apply the progression estimate with modulus $`Hl/q`$, divisibility $`q`$, and one unit class at each prime of $`l/q`$. Its main term after the outside normalization has a factor $`q/l`$. Summing classes of a prescribed sign at $`p\mid l/q`$ thus inserts $`b L_p(E\otimes\epsilon,1)/2=bK_p(1+\epsilon\mu_p)/2`$ in place of $`D_p`$. At $`p\mid q`$ the inserted factor is $`b/p`$. Across all $`q`$ and all signs the number of unit class choices is $`\sum_{q\mid l}\varphi(l/q)=l`$. This proves (5) including its uniform error. The analog for two independent draws follows by applying (5) twice, using the bounded total mass at $`l=1`$.

Under (4) the means of $`x/b,x^2/b`$ are $`c_p^*\mu_p,c_p^*`$. The mean local polynomials are therefore
```math
F_p^*(t)=1+c_p^*\mu_p t+(c_p^*-1)t^2,\qquad
 G_p^*(t)=1+(K_p/D_p^2-1)t .
```
For the second equality the mean at 1 is $`(1+1/p)(c_p^*)^2(1-\mu_p^2)=K_p/D_p^2`$. This explains the two draws. In particular $`F_p^*(1)=L_p(E,1)/D_p`$.

Write $`a(m),b(m)`$ for the resulting multiplicative coefficients, using the same omissions. All coefficients in (2) are bounded by $`O_\epsilon(m^\epsilon)`$ by a constant per prime. For every $`m\le e^T`$, (5) at $`l=\operatorname{rad}(m)`$ for $`(m,H)=1`$ gives
```math
A_m=M a(m)+O_\epsilon(X^{-1/6+\epsilon}m^{4/3+\epsilon}),\qquad
 B_m=M^2 b(m)+O_\epsilon(X^{-1/6+\epsilon}m^{4/3+\epsilon}).       \tag{6}
```
For excluded $`m`$ both sides vanish apart from the error. Even summed absolutely and multiplied by any fixed power of $`T`$, the errors here are $`O(e^{-10T})`$ for sufficiently small fixed $`\epsilon`$.

## 3. Extracting the leading coefficient

For $`\Re z>1/2`$ let $`F(z)=\sum a(m)m^{-z}`$ and $`G(z)=\sum b(m)m^{-z}`$. With superscript $`H`$ denoting omission of the primes dividing $`H`$, their factorizations are
```math
F(z)=\frac{L^H(E,1+z)}{K^H(z)}\,J_F(z),\qquad
 G(z)=\frac{1}{K^H(z/2)}\,J_G(z).                                \tag{7}
```
The correction factors are products of the ratios of the mean polynomials at $`t=p^{-z}`$ to the displayed local main factors. For $`F`$ that local main factor is $`1+a_p p^{-1}t/(1+t^2/p)`$. Its difference from $`F_p^*(t)`$ is $`O(p^{-3/2+3\eta}+p^{-2+2\eta})`$ on $`\Re z\ge-\eta`$, say $`\eta=1/16`$. For $`G`$ the main factor is $`1+t/p-a_p^2 t/(p^2(1+t/p))`$. Its difference from $`G_p^*(t)`$ is $`O(p^{-2+2\eta})`$, by $`D_p/K_p=1+O(p^{-2})`$ and expansion at $`t=1`$. The local main factors are bounded away from zero for large primes there. For the remaining primes the same nonvanishing follows from the good Euler roots of absolute value $`\sqrt p`$. Thus both corrections are bounded and holomorphic on a neighborhood of the closed right half-plane. At zero
```math
J_F(0)=\prod K_p/D_p,\qquad J_G(0)=\prod (K_p/D_p)^2
```
over $`p\nmid H`$. Consequently
```math
M F(z)=\frac C{\Omega^\sigma}z^r+O(z^{r+1}),\qquad
 \frac{M^2}{L_H}G(0)=\frac{L_H K^H(0)}{(\Omega^\sigma)^2}
                     =\kappa\frac{\Omega^{-\sigma}}{\Omega^\sigma}. \tag{8}
```
The last equality uses exactly the area convention in the cited Rankin–Selberg formula.

Here is the contour detail needed for these generally non-absolutely convergent sums. Both functions in (7) are holomorphic on $`\Re z>0`$ and across a disc at zero. On $`0<s=\Re z\le1`$ they are bounded by $`O(s^{-B}(1+|\Im z|)^B)`$ for a fixed $`B`$. Indeed the inverse $`K^H`$ products are bounded by a fixed power of $`\zeta(1+s)`$ for the arguments in (7), and the elliptic function has polynomial strip growth. This needs no bound on the rest of the boundary.

For a smooth compactly supported test $`\phi`$, set $`\widetilde\phi(v)=\int\phi(t)e^{vt}dt`$. Mellin inversion and a shift from $`\Re v=T`$ to 1 give
```math
\sum_m a(m)\phi(\log m/T)=
 \frac{1}{2\pi i}\int_{(1)}\widetilde\phi(v) F(v/T)\,dv .
```
The transform is rapidly decreasing on each fixed strip, and the shift is for fixed $`T`$. On $`|v|\le\epsilon_0 T`$ use the Taylor series to any fixed order in a smaller disc of regularity. Outside, rapid decay absorbs the polynomial losses, including the Taylor polynomial. The moment of $`v^j`$ is $`(-1)^j\phi^{(j)}(0)`$. Apply this to $`\phi(t)=(-t)^r w(t)/r!`$, multiplying by $`T^r`$, and to $`G`$ with test $`w`$. Only the indicated jets survive. Equations (6) and (8) now prove (3).

## 4. A Selmer condition depending on the coefficient index

Write $`\mathcal M=E(\mathbb Q)`$, $`\mathcal S_n=\operatorname{Sel}_n(E)`$, and let $`\kappa_n`$ be the Kummer map. Put
```math
a_n^\circ=|\kappa_n(\mathcal M)|=n^r|\mathcal M[n]|,\qquad
 h_n=|\mathcal S_n|/a_n^\circ=|\mathrm{Ш}(E)[n]|.
```
For $`0<\delta<1/2`$, take any $`1\le n\le T^{1/2-\delta}`$. Use the full canonical logarithmic $`x`$-height $`h`$. The following finite sum makes no use of a basis or regulator:
```math
\mathcal I_{T,n}=
 \frac{Z_T(a_n^\circ)^2}{\pi^r P_E |\mathcal S_n|}
 \sum_{m\ge1} A_m
 \sum_{\substack{P,Q\in\mathcal M\\\kappa_n(P)=[m]\kappa_n(Q)}}
 w\left(\frac{\log m+h(P)+h(Q)}{T}\right).
```
Then uniformly in this range, for each $`J>0`$,
```math
\boxed{\displaystyle
  \mathcal I_{T,n}=\frac{1}{h_n}
       \frac{C d^2}{\Omega^+ P_E R}+O_{\delta,J}(T^{-J}).}          \tag{9}
```
The same conclusion holds with any prescribed map from residues $`m\bmod n`$ to scalar multipliers modulo $`n`$, even a constant. In particular the apparent coupling in the finite sum cannot by itself force the value one.

**Proof.** The number of point pairs in the cutoff is $`O_E(T^r)`$ by lattice counting. The outside factor is $`O_E(n^r)`$ by (3) and $`h_n\ge1`$. Thus (6) applies with negligible total error. We give details of the cancellation needed to sum lattice errors, since a pointwise power saving multiplied by $`e^T`$ would be insufficient.

For each residue $`j\bmod n`$, let $`F_j(z)=\sum_{m\equiv j\bmod n}a(m)m^{-z}`$ initially in absolute convergence. Uniformly for $`0<s=\Re z\le1`$ these functions continue holomorphically with
```math
|F_j(z)|\ll \big(n(2+|\Im z|)/s\big)^B        \tag{10}
```
for some fixed $`B`$. To see this, put $`g=(j,n)`$ and $`m=gk`$. The restriction on $`k`$ is a unit class modulo $`n/g`$, including the trivial modulus when $`g=n`$. Expand it in Dirichlet characters $`\chi`$. At $`p\mid n`$ the local polynomial for $`\sum_k a(gk)\chi(k)k^{-z}`$ is
$`\sum_{i\ge0}a(p^{v_p(g)+i})\chi(p)^i p^{-iz}`$, bounded by a constant and possibly zero. Elsewhere substitute $`\chi(p)t`$ for $`t`$ in the first factorization of (7). The correction bound is unchanged and the inverse even factors still cost a fixed power of $`\zeta(1+2s)`$. The remaining function is the elliptic twist with primes of $`Hn`$ deleted. The primitive twist has conductor at most $`N n^2`$ and polynomial strip bounds by its functional equation and the absolutely convergent bound on the right. Deleting the extra factors costs $`O_E(n^B)`$ by the local parameter bounds. These are the standard twist inputs also used in [`progression-average.md`](progression-average.md) §2. Character orthogonality has an averaging denominator, and $`|g^{-z}|\le1`$. This proves (10) even for nonunit $`j`$.

For the scalar $`l_j`$ attached to $`j`$ set
```math
\Theta_j(z)=\sum_{\kappa_n(P)=[l_j]\kappa_n(Q)}
                            e^{-z(h(P)+h(Q))}.
```
The free pair lattice is the kernel of $`(P,Q)\mapsto P-l_j Q\bmod n`$ on the free coordinates. It has index $`n^r`$ and contains $`n\Lambda^2`$ for the full free height lattice $`\Lambda`$. Its covolume is $`n^r R`$. For the torsion coordinates there are $`d^2/|\mathcal M[n]|`$ choices since the first coordinate is unrestricted before imposing the equation. This works regardless of common factors of $`l_j`$ and $`n`$. Poisson summation of the complex Gaussian for $`\Re z>0`$ gives
```math
\Theta_j(z)=\frac{d^2}{a_n^\circ R}\left(\frac{\pi}{z}\right)^r
   \left(1+\sum_{\xi\in\Lambda_j^*\setminus\{0\}}
                         e^{-\pi^2\|\xi\|^2/z}\right),
```
where the dual lies in $`n^{-1}(\Lambda^*)^2`$. At $`z=v/T,\ \Re v=1,\ |v|\le T^{\delta/2}`$, the sum off zero is $`O_E(\exp(-c_E T^\delta))`$ since $`T/(n^2|v|^2)\ge T^\delta`$. On the whole line $`|\Theta_j(v/T)|\ll_E T^r`$ directly.

After (6), the double sum before normalization is the integral against $`\widetilde w(v)\,dv/(2\pi i)`$ on $`\Re v=1`$ of
```math
M\sum_{j\bmod n} F_j(v/T)\Theta_j(v/T).
```
This follows by inversion on the absolute line and the shift justified by (10). The preceding bounds, (10) and rapid decay allow replacement by the zero dual vector with error $`O_{\delta,J}(T^{-J})`$, even after all polynomial factors. The sum of $`F_j`$ is exactly $`F`$. By (8) the resulting integrand apart from the transform and $`d^2\pi^r/(a_n^\circ R)`$ is $`M F(z)/z^r`$, regular at zero with value $`C/\Omega^\sigma`$. The flat test kills every higher derivative as in §3. Applying $`Z_T`$ and the remaining factors proves (9).

For example take $`n`$ to be the largest factorial at most $`T^{1/4}`$. Under finite Sha, $`h_n=|\mathrm{Ш}(E)|`$ eventually, with no prior bound on its exponent. The still missing assertion is
```math
\mathcal I_{T,n}\longrightarrow1.    \tag{11}
```
Even without assuming finite Sha, (11) would imply it. Along these factorials $`h_n`$ is nondecreasing, and every Sha class is torsion. If the union were infinite then (9) would tend to zero. The only Sha input about the original curve in the calculation is the finite-level Kummer exact sequence.

## 5. Exponentially accurate rational terms for the separate quotient

There is a way to avoid a qualitative error in (3) without moving through unknown zeros of the symmetric square. For integers $`k\to\infty`$ take $`T=2k\log 2`$, $`X=2^{200k}`$. Replace the tests in $`U_T,V_T`$ respectively by
```math
W_{k,j}(m)=\frac1{2^k(k+j)!}
       \sum_{i=0}^k(-1)^i {k\choose i}
                 (2k-2i-\log_2 m)_+^{k+j},\qquad j=r,0 .
```
Here $`U_T`$ loses the entire old factor $`(-\log m)^r w/r!`$. Write the new answers as $`U'_k,V'_k`$. If $`Y`$ is the sum of $`k`$ independent uniforms on $`[0,2]`$, the test is the mean of $`(Y-\log_2 m)_+^j/j!`$ with the positive indicator at $`j=0`$. This follows by integrating over the box or by inclusion-exclusion. It has size $`O_r((1+k)^j)`$ and vanishes for $`m\ge 2^{2k}`$.

For the model series the integral for $`U'_k`$ is
```math
\frac{M}{(\log 2)^r}\frac1{2\pi i}\int_{(1)}
    F(z)\left(\frac{2^{2z}-1}{2z\log 2}\right)^k
                                         \frac{dz}{z^{r+1}}.
```
For $`V'_k`$ use $`M^2/L_H,G,z^{-1}`$ in place of $`M/(\log 2)^r,F,z^{-r-1}`$. This is ordinary inverse Laplace integration of the truncated power averaged over the box. For $`j=0`$ one may first truncate Perron inversion and pass to the mean by the bounded sine integral, or invert the continuous averaged step directly.

Move to $`\Re z=1/k`$. On $`|\Im z|\ge\epsilon_0>0`$ the absolute value of the parenthesized factor is bounded away from one on the low side for all large $`k`$, by the strict sinc bound on the imaginary axis and uniform decay $`O(1/|\Im z|)`$. Reserve a fixed number of powers for integrability against the polynomial strip bounds of §3. In the remaining interval move left to $`\Re z=-\epsilon_0`$, with $`\epsilon_0`$ so small that the rectangle lies in the regular disc of both functions. On this new segment the factor has modulus at most the mean of $`2^{-\epsilon_0 Y_1}<1`$ for a single uniform $`Y_1`$. On the horizontal connectors use the same strict inequality on the part with negative real coordinate and the strict sinc bound at zero real coordinate, then compactness and continuity. Thus all three segments cost $`O_E(e^{-c k})`$ for some $`c>0`$. Only the residues (8) remain:
```math
U'_k=\frac{C}{(\log 2)^r\Omega^\sigma}+O_E(e^{-c k}),\qquad
 V'_k=\kappa\frac{\Omega^{-\sigma}}{\Omega^\sigma}+O_E(e^{-c k}).
```

Use $`B_{2^k}`$ of (1) of [`rational-trace.md`](rational-trace.md), so its determinant is $`R/(\log 2)^r+O_E(2^{-2k})`$. For rational terms, approximate each $`v_D,\kappa`$ to absolute error at most $`X^{-3}`$ by rationals and replace $`\log_2 m`$ by $`X^{-1}\lfloor\log_2(m^X)\rfloor`$. Take $`\Phi`$ computable, for example the normalized bump proportional to $`\exp(-1/((t-1)(2-t)))`$ inside the interval. These choices are only to specify finite accuracy. Total mass error is $`O(X^{-2})`$, also for ordered pairs by bounded total mass. The averaged power is Lipschitz with constant $`O_r((1+k)^r)`$, since the sum of uniforms has density bounded by $`1/2`$. Hence (2) and the cutoff make the rounding loss exponentially small. The floor is an integer comparison. The resulting rational number
```math
\frac{U'_k}{\det B_{2^k}}\,
    \begin{cases}1&\sigma=+1,\\ \kappa/V'_k&\sigma=-1\end{cases}
               =\frac C{\Omega^+R}+O_E(e^{-c' k})                 \tag{12}
```
uses the rounded quantities on the left. The rate is existential, with no certified starting point. The finite data require actual ranks and rank-zero Sha orders on the twists or the corresponding input (1). A finite Selmer computation at an arbitrary fixed exponent cannot be substituted for those orders. Neither the error nor the rationality of the terms forces rationality of the limit.

## 6. A term that survives at levels comparable to the square root of the cutoff

The exponent $`1/2`$ in §4 is sharp for the assertion uniform over **all** scalar maps. Here is a family in which the extra term can be calculated. It does not settle the particular multiplier $`[m]`$ at this scale.

Take $`w\ge0`$ as before. Fix a nontrivial fundamental $`\Delta\equiv1\bmod H`$ of sign $`\sigma`$ with $`L(E_\Delta,1)\ne0`$, which exists by (5) at $`l=1`$ and (1). Write $`\chi=\chi_\Delta`$. Take $`n\to\infty`$ through multiples of $`d|\Delta|`$, and $`T=\lambda n^2`$ for a constant $`\lambda`$ strictly between zero and half the minimum positive height on $`\mathcal M`$. Define the scalar map modulo $`n`$ by
```math
l(m)=\mathbf1_{\chi(m)=-1}=\frac{\chi(m)^2-\chi(m)}2 .
```
Write $`\mathcal I^l`$ for the corresponding version of §4, and put
```math
J_w=\int_{\mathbb R^r} w(\|x\|^2)\,dx>0 .
```
Then
```math
\boxed{\displaystyle
 \lim \frac{h_n}{T^r}\mathcal I^l_{T,n}=
 \frac{d^2 J_w(1-2^{-r/2})}{2\pi^r P_E\sqrt R\,\lambda^{r/2}}\,
 \frac{L(E_\Delta,1)}{\Omega^+}\prod_{p\mid\Delta} D_p .}          \tag{13}
```
In particular the limit is nonzero. For finite Sha this version of the sum grows in magnitude like $`T^r`$.

Indeed the Kummer condition gives $`P-l(m)Q\in n\mathcal M`$. In the support of the test its height is at most $`2(h(P)+h(Q))<2T`$, whereas a nonzero free coordinate would give height at least $`n^2`$ times the minimum. Also $`n`$ kills torsion. Thus $`P=l(m)Q`$ exactly. Set
```math
W_i(t)=\sum_{Q\in\mathcal M}w\left(t+(1+i)h(Q)/T\right)
                      \qquad(i=0,1).
```
After (6) the inner expression to sum with weights $`M a(m)`$ is
```math
W_0(t)+\tfrac12(\chi(m)^2-\chi(m))(W_1(t)-W_0(t)),
                        \qquad t=(\log m)/T .
```

For $`\psi=1,\chi^2,\chi`$ let $`F_\psi(z)=\sum_m a(m)\psi(m)m^{-z}`$. The first two series vanish to order $`r`$ at zero, since $`\chi^2`$ deletes just the factors at $`p\mid\Delta`$, whose values at zero are nonzero. For the third series,
```math
M F_\chi(0)=\frac{L(E_\Delta,1)}{\Omega^\sigma}\prod_{p\mid\Delta} D_p .
```
To see this, off $`H\Delta`$ substitute $`\chi(p)t`$ in (7). The even factor stays unchanged and at zero the local correction is still $`K_p/D_p`$ since the mean polynomial now takes value $`L_p(E_\Delta,1)/D_p`$. At $`p\mid H`$ the twist is split. At $`p\mid\Delta`$ the polynomial is 1 and the twist Euler factor is 1 by good reduction of the original curve and ramification. Hence the full $`D_p`$ remains from $`M`$. This also proves regularity in a disc at zero in all three cases.

Uniformly in $`0\le u\le1`$, apply §3 with the translate $`w(t+u)`$, whose transform is $`e^{-uv}\widetilde w(v)`$. It gives
```math
\sum_m a(m)\psi(m) w((\log m)/T+u)=F_\psi(0)w(u)+O(T^{-1}).
```
Sum this over the $`O(T^{r/2})`$ points in each $`W_i`$. Only the $`\chi`$ term contributes at leading order. The Euclidean lattice Riemann sum is
```math
W_i(0)=\frac{d T^{r/2}}{\sqrt R(1+i)^{r/2}}(J_w+o(1)).
```
Finally $`h_n(a_n^\circ)^2/|\mathcal S_n|=a_n^\circ=d n^r`$ and $`Z_T\to\Omega^\sigma/\Omega^+`$. Substitution proves (13). In contrast, with the constant scalar zero the same computation gives zero after this rescaling. The surviving term detects the assignment of signs to point constraints even though every single congruence has the same index.

## Checks and limits

The companion [`selmer-sign-check.cc`](../checks/selmer-sign-check.cc) was built with GCC 16.2.1 and options `-std=c++20 -Wall -Wextra -O1`. Its exact rational checks passed on 2,167 pairs of a prime from 5 through 257 and an integer trace in the Hasse range, 1,632 finite lattice counts with a cyclic torsion factor, and 2,040 reflection checks of the averaged truncated powers against independent moments. They check the local algebra, multiplicities and kernel. They do not verify the analytic hypotheses, the contour or uniformity arguments, (11), or the asymptotic (13) numerically.
