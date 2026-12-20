# Check of the split selector and its normalization

**Verdict (b).** The local spectral calculations give the proposed leading constants. Under the named inputs the proposed limit is $`M_E=C_Ed^2/(bR_E)`$, so identifying it with $`\#\mathrm{Ш}`$ is **OPEN**. In particular the principal eigenvalue product is not the Haar zero coefficient of the proposed test on the compact elliptic groups. The distinction persists at leading order.

This is a audit of the following versions, identified by the opening SHA-256 digits.

* **I** is [`ideal-reflections.md`](ideal-reflections.md) (0458397d7025c6b6).
* **S** is [`split-sign.md`](split-sign.md) (a8bdbc055a1f58bc).
* **R** is [`real-quartic.md`](real-quartic.md) (9e625946a247bc38).
* **T** is [`triple-orbit.md`](triple-orbit.md) (a576d877fc0c05f5).

PROVED means re-derived below, using classical results as identified. CONDITIONAL marks the use of unrefereed inputs. Numerical approximations are checks only. I use $`r`$ for algebraic rank, $`\rho`$ for analytic rank, $`R_E`$ for the determinant of the full canonical $`x`$-height pairing, $`d`$ for torsion order and $`b=\Omega_E\prod c_p`$, with all real components. In the local computations $`z=p^{-s},\,z'=p^{s-1},\,R=z'/z,\,\beta=(1-z^2)/(1-(z')^2)`$.

## 1. Order factor and operator on the projective line

**PROVED, I §1 and (1), including the terminal factor.** For an integral primitive pair $`v=(X,Z)`$ the displayed monic polynomial has discriminant
```math
F=(a_1X+a_3Z)^2Z^2+4Z(X^3+a_2X^2Z+a_4XZ^2+a_6Z^3).
```
Scaling the pair by a unit scales the algebra generator by the square of that unit. Away from $`F=0`$ the quadratic order is $`\mathbb Z_p+p^k\mathcal O`$, since $`\mathcal O/\mathbb Z_p`$ is free of rank one. Its discriminant valuation is $`2k+v_p(d_{\max})`$. The latter discriminant term can be 2 or 3 at 2. In particular truncating $`v_2(F)/2`$ does not generally give $`k`$.

Here is a count independent of the angular calculation. In a basis $`1,\alpha`$, write an ideal in triangular form with generators $`p^a,c+p^b\alpha`$ and $`c`$ modulo $`p^a`$. Multiplying the first generator by $`\alpha`$ forces $`a\ge b,\ p^b\mid c`$. After division by $`p^b`$, stability under $`\alpha`$ says that $`-c/p^b`$ is a root of its polynomial modulo $`p^{a-b}`$. Thus the ideal series is $`(1-z^2)^{-1}\sum_{j\ge0}N_j z^j`$ with $`N_j`$ the root counts and $`N_0=1`$. On moving down one order step use the generator $`p\alpha`$. The counts become $`1,1,pN_0,pN_1,\ldots`$, by substituting $`x=pu`$. This works at 2 as well. Multiplying the ideal series by $`(1-z)(1-z^2)`$ gives
```math
H_k=(1-z^2)+pz^2 H_{k-1},\qquad H_0=\frac{1-z^2}{1-\chi z},
```
the last equality by counting all ideals in the maximal order, including the split product. This proves the corrected terminal factor. For instance an unramified nonsplit maximal order gives $`H_0=1-z`$, while a ramified one gives $`1-z^2`$. The polynomial $`H_k(z)(1-\chi z)/(1-z^2)`$ equals $`\sum_{j=0}^k(pz^2)^j-\chi z\sum_{j=0}^{k-1}(pz^2)^j`$. Reversing both sums gives I(1),
```math
W_s=H_k(z)/H_k(z')=\beta R^{-k}(1-\chi z')/(1-\chi z).
```
All identities of the series outside their initial domain refer to the rational local factors.

**PROVED, I(2).** Give the projective line the probability $`\mu_p`$ from primitive vectors, so a depth $`j\ge1`$ ball has mass $`p^{1-j}/(p+1)`$. Let $`P_j`$ average conditionally at that depth and $`P_0`$ take the mean. One gets
```math
D_s=(1-\beta R)P_0+\beta(1-R)\sum_{j\ge1}R^jP_j,\qquad
 K_{p,s}f=D_s(W_sf).
```
The coefficients are positive and sum to one for $`0<s<1/2`$. For the symplectic Fourier derivation, the radial shell $`p^{-j}`$ times primitive vectors has measure times homogeneity $`p^{2js}`$. At denominator $`p^j`$, summing over unit scalars in one projective class gives
$`p^{-2j}(p^j\mathbf1_{p^j\mid\det}-p^{j-1}\mathbf1_{p^{j-1}\mid\det})`$.
On a martingale difference of depth $`j`$ this sums to $`p^{-j}`$ times evaluation at the output direction. Lower denominators cancel by the zero mean on parent balls and higher ones by additive orthogonality. The total multiplier is $`R^j`$. For the constant the shells give $`(1-p^{-2})/(1-p^{-2s})-p^{-2+2s}=\beta^{-1}`$. Thus the raw transform is $`\beta^{-1}D_s`$ at primitive arguments. On $`w+s=1`$ the exponent changes in I §1 agree by substitution. This does not supply any global interchange.

**PROVED, I(3)–(4).** Multiplication by $`W_s`$ alone can be unbounded. The composition is well defined by the series. For fixed $`p`$, the finitely many local roots are simple and $`W_s\ll_p |F|_p^{s-1/2}`$ for small $`s\ge0`$, using the canceled split ratio. In a root neighborhood $`|F|_p`$ is a constant times distance to the root. Summing annuli gives $`\|P_j W_s\|_\infty\ll_p p^{j/2}`$. For $`s\le1/32`$ this makes the series a norm limit of finite-rank maps on continuous functions. For each other fixed $`0<s<1/2`$ use instead $`O_{p,s}(p^{j(1/2-s)})`$, which also works. Each positive $`s`$ gives strong positivity by the $`P_0`$ term and $`W_s>0`$ almost everywhere. At zero dominated convergence and $`\beta\to0`$ give the rank-one limit
```math
f\longmapsto\langle W_0 f\rangle\mathbf1,\qquad
 W_0=\frac{2p^k}{1+p^{-1}}\mathbf1_{\chi=1}.
```
The compact strongly positive operator theorem gives a simple positive principal eigenvalue. Equivalently around zero use the isolated nonzero eigenprojection applied to one, normalized by $`\langle g_{p,s}\rangle=1`$. Then $`g_{p,s}\to1`$ uniformly and the positive eigenvalue tends to $`\langle W_0\rangle`$.

Under $`x=X/Z`$, $`d\mu_p=dx/((1+p^{-1})\max(1,|x|_p)^2)`$. On a split fiber $`p^k=\max(1,|x|_p)^2|F(x,1)|_p^{-1/2}`$, also at 2. The two sheets have differential $`dx/(\pm\sqrt{F(x,1)})`$. The smooth reduction disks have mass $`1/p`$ for the absolute minimal differential, and translation gives $`c_p`$ copies of the group reducing to the smooth locus. Consequently
```math
\nu_p(0)=\langle W_0\rangle=\frac{c_p n_p/p}{(1+p^{-1})^2},
 \qquad x_*\,d{\rm Haar}_{E,p}=\frac{W_0}{\nu_p(0)}\,d\mu_p .       \tag{A}
```
Here $`n_p`$ counts smooth points of the minimal Weierstrass fiber and elliptic Haar is probability. Ramification points have measure zero. This computation is valid at the bad primes. For a locally soluble quartic as in T, replace $`p^k`$ on the split locus by $`|F(v)|_p^{-1/2}`$ and use the stipulated scaling of the differential.

## 2. Uniform estimates and checks of the eigen-equation

**PROVED, I(5)–(8).** At an odd prime of smooth reduction of the cover, a root disk has simple local coordinate $`F`$. Conditional on $`i=v_p(F)\ge j\ge1`$, the excess over $`j`$ has probabilities $`(1-1/p)p^{-a}`$ at $`a\ge0`$. At even $`i=2k`$ the two unit signs have equal conditional masses and $`W_s=R^{-k}(1+\chi z)/(1+\chi z')`$. At odd $`i=2k+1`$ we have $`W_s=R^{-k}\beta`$. In particular the **exact** mean on a disk about a root of depth $`j`$ is
```math
P_j W_s=R^{-\lfloor j/2\rfloor}T,\qquad
 T=\tfrac12\left(\frac{1+z}{1+z'}+\frac{1-z}{1-z'}\right)
 =\frac{1-1/p}{1-(z')^2}.
```
To check the odd-depth recursion use $`(1-1/p)\beta+T/(pR)=T`$. The even-depth recursion then gives the same value before rescaling. The geometric tail converges. Together with the nonroot disks this proves $`\|P_j W_s\|_\infty\ll p^{\lfloor j/2\rfloor}`$ and $`\langle(P_j W_s)^2\rangle\ll j+1`$. Each shallower valuation contributes $`O(1)`$ to the latter and at most four root disks are present. Also $`H_{1-s}=1+O(p^{-1+2\epsilon})`$, $`\epsilon=1/32,\ 0\le s\le\epsilon`$, by its geometric sum, so I(6) holds for $`H_s`$ too.

For an independent exact mean of $`H_s`$, the even-valuation terminal factor has mean one over the unit sign. For a fresh valuation starting at zero, let $`E_0,E_1`$ be the means conditional on valuation at least zero and one in the uniform local coordinate. Then $`E_0=(1-1/p)+E_1/p`$ and $`E_1=1-z^2+z^2 E_0`$ by the index recursion. Hence both are one. Off the roots $`H_s=1+\chi z`$ and the sum of characters over the projective residues is $`-a_p`$ by counting the double cover. Thus $`\langle H_s\rangle=1-a_p z/(p+1)`$.

Write $`m_p^W=\langle W_s\rangle`$ here to distinguish it from S's $`M_s`$. On the nonroot disks
$`W_s-H_s=-\chi z'(1+\chi z)+O((z')^2)`$. The total absolute integral of the difference on root disks is $`O(p^{-2+2\epsilon})`$ by I(6). Using Hasse and $`zz'=1/p`$ gives
```math
m_p^W=1-a_p z/p-1/p+O(p^{-3/2+2\epsilon}).
```
Put $`N_s=D_s-P_0,\ Af=N_s(W_s f)`$ in this paragraph. Bounding the differences of conditional means gives
```math
\|A\|\ll\beta\sum_{j\ge1}R^jp^{\lfloor j/2\rfloor}
       \ll\beta p^{-1+4s}.
```
The last sum is $`(R+pR^2)/(1-pR^2)`$. The rank-one map $`f\mapsto\langle W_s f\rangle`$ has projection of norm one and eigenvalue $`m_p^W\to1`$ uniformly. A resolvent expansion on the circle of radius $`1/4`$ around this eigenvalue gives $`g=1+O(\|A\|)`$ and $`\nu=m_p^W+O(\|A\|)`$. More directly, $`\nu=\langle W_s g\rangle`$ and $`g=1+\nu^{-1}Ag`$ imply
```math
\nu=m_p^W+(m_p^W)^{-1}\langle W_s N_s W_s\rangle+O(p^{-2+8\epsilon}).
```
The inner term equals $`\beta\sum_{j\ge1}R^j\|(P_j-P_{j-1})W_s\|_2^2`$ by finite conditional expectation, then passage to the convergent series. The tail $`j\ge2`$ is $`O(p^{-2+4\epsilon})`$. The first variance is $`z^2+O(p^{-1+2\epsilon})`$ by the unit values and the root-disk bound. Thus the inner term is $`(1-z^2)/p+O(p^{-2+4\epsilon})`$. In particular omitting it would change the coefficient at order $`1/p`$. We obtain I(5),
```math
\nu_p(s)=1-a_p z/p-z^2/p+O(p^{-3/2+2\epsilon}).                 \tag{B}
```

**Numerical checks of I(2) and S(2), finite matrices.** I took $`s=1/32`$, the Weierstrass equations $`y^2+y=x^3+A x^2-(A+1)x`$ with $`A=0,1`$ for 37a1 and 389a1 respectively, and levels $`J=2,3`$. Explicitly enumerate $`(x,1)`$ for $`0\le x<p^J`$ and $`(1,t)`$ for $`0\le t<p^J,\ p\mid t`$. With $`n_J=(p+1)p^{J-1}`$, the entire compressed matrix, including the deeper-level tail, is
```math
K_J(u,v)=\left(\frac{1-\beta R}{n_J}
 +\beta(1-R)\sum_{j=1}^J R^jp^{j-J}\mathbf1_{u\equiv v\ {\rm projectively}\bmod p^j}
 +\beta R^{J+1}\mathbf1_{u=v}\right) (P_JW_s)(v).               \tag{C}
```
This is $`P_J K_{p,s} P_J`$ on depth-$`J`$ functions, since all $`P_j`$ for $`j>J`$ collapse to $`P_J`$ after averaging. I used the exact conditional value above on the unresolved root disks. Starting at one, iterate the matrix and renormalize by the ordinary mean. The matrices have dimensions $`30,56,132`$ at depth two and $`150,392,1452`$ at depth three.

| Curve | $`p`$ | $`\nu_2`$ | $`\nu_3`$ | $`\Vert K_3g-\nu_3g\Vert_\infty`$ | Max S(2) error, depth 3 |
|---|---:|---:|---:|---:|---:|
| 37a1 | 5 | 1.105328089 | 1.105976024 | $`1.34\,10^{-15}`$ | $`7.8\,10^{-16}`$ |
| 37a1 | 7 | 0.990558743 | 0.990752199 | $`1.05\,10^{-14}`$ | $`4.9\,10^{-15}`$ |
| 37a1 | 11 | 1.273755757 | 1.273812472 | $`2.09\,10^{-14}`$ | $`8.5\,10^{-15}`$ |
| 389a1 | 5 | 1.232273265 | 1.232562814 | $`1.56\,10^{-15}`$ | $`8.9\,10^{-16}`$ |
| 389a1 | 7 | 1.387529915 | 1.387666627 | $`1.07\,10^{-14}`$ | $`2.9\,10^{-15}`$ |
| 389a1 | 11 | 1.204674427 | 1.204914623 | $`2.45\,10^{-15}`$ | $`7.8\,10^{-15}`$ |

The errors shown are rounded upwards, evaluated before rounding eigenvalues. The vectors were strictly positive. These are checks of the compressed eigen-equation. The change from depth two to three is real and much larger than floating-point residuals.

## 3. Real normalization and the product of eigenvalues

**PROVED, R(1), (4)–(6).** Pairing opposite unit directions leaves the radial cosine integral. For $`s=1-w\in(0,1/2)`$, damping at infinity and taking the real part gives
```math
c(w)|\sin(\theta-\phi)|^{-2s},\qquad
 c(w)=(2\pi)^{-2s}\Gamma(2s)\cos(\pi s).
```
The damped integrals are dominated in the output angle by a constant times this integrable kernel. The multiplier on $`e^{2in\theta}`$ for $`n=0`$ is the beta integral $`2c(w)B(w-1/2,1/2)`$. Integrating the derivative of $`\sin^{2w-1}t\cos((2n+1)t)`$ from 0 to $`\pi`$ gives the ratio $`(n+1-w)/(n+w)`$ for successive nonnegative modes. Therefore the multipliers are $`\pi^{2w-1}\Gamma(|n|+1-w)/\Gamma(|n|+w)`$, with no alternating sign. Analytic continuation of each homogeneous distribution on $`0<\Re w<1`$ follows by pairing with Schwartz functions. Polynomial growth of the multipliers on closed interior compact sets gives the mode-wise distribution identity and $`T_{1-w}T_w=1`$. At $`w=1/2`$ every multiplier is one. Gamma reflection gives $`G_0/G_1=\cot(\pi w/2)=\tan(\pi s/2)`$ in R's notation. The quotient $`\Gamma_{\mathbb C}(s)/\Gamma_{\mathbb R}(s)=\Gamma_{\mathbb R}(s+1)`$ follows by duplication.

**PROVED, R(2)–(3), (7)–(8).** For $`u=w-1/2\in(0,1/2)`$, the input multiplier $`m_w=|F|^{-u}(\mathbf1_++\cot(\pi w/2)\mathbf1_-)`$ lies in $`L^q`$ whenever $`u<1/q<2u`$, and the convolution kernel is in the conjugate space. Hölder and translation continuity give compactness on continuous even functions. Strict positivity gives the normalized positive eigenpair. In particular a positive input of positive mass on the positive locus gives positive output throughout the negative locus, so one cannot simply discard a signature in the two transformations. At zero, $`2s c(1-s)=1+O(s)`$. The input multiplier and convolution kernel are analytic near zero respectively in $`L^{3/2}`$ and $`L^3`$, since simple roots allow a margin in each integrability exponent even after logarithmic derivatives. Thus $`2s T_{1-s}m_{1-s}`$ tends analytically to the rank-one functional of mass $`I_+=\int_{F>0} F^{-1/2}d\theta`$. Spectral projection yields $`g_{1-s}=1+O(s)`$, $`\lambda(1-s)=I_+/(2s)+O(1)`$, and the negative part of $`f_{1-s}`$ has $`L^1`$ mass $`O(s)`$. Since $`G_0(1-s)=s/2+O(s^2)`$, $`\nu_\infty=\lambda/G_0\sim I_+/s^2`$.

For $`w<1/2`$ interchange input and output using $`m_w m_{1-w}=1`$ almost everywhere and the inverse multipliers. The reciprocal eigenvalue is $`\sim2w/I_+`$ at zero. Its angular output mass times $`1/(2w)`$ tends to one, yielding the stated delta mass by radial integration against a test function after subtracting the value at zero inside the unit disk. For the middle limit let $`d_0`$ be the distance to a root at the output, capped at one, and $`d`$ the corresponding distance function. Choose $`0<a<1/2`$ fixed. In $`d_0^a K_w(d^{-a})`$, the portion $`|t|\le d_0/2`$ is at most $`2^{-2u}d_0^u(1+O(u))+O(u)`$ by integrating $`|t|^{2u-1}`$ with coefficient $`2c(w)=u(1+O(u))`$ and the relative error $`O(|t|/d_0)`$ in the distance bound. Each remaining shell of width comparable to $`h`$ is $`O(u d_0^a h^{-a+u})`$, by integrability at the finitely many roots. Their sum is $`O(u)`$ for $`u<a/2`$. This proves R(8) and the upper bound at a maximizer of $`d^a g_w`$. Testing the constant one gives the matching lower bound $`1-O(u)`$ since $`m_w\ge1-O(u)`$ and the constant multiplier tends to one with error $`O(u)`$. Inversion gives the other side.

**PROVED with a coordinate clarification, R §5.** In I's order of variables the affine polynomial is $`F(x,1)`$. R writes $`F(1,x)`$ in its chart and then gives the polynomial for the opposite order. Literally equating the two polynomials would be **WRONG**. On 37a1 the first is $`1+4x^3-4x`$ and the second $`x^4+4x-4x^3`$. Interchanging the homogeneous coordinates has absolute determinant one and fixes the period. Use $`x=X/Z`$ with I's quartic. The full circle has two copies of the projective direction and hence $`I_+=2\int_{F(x,1)>0}dx/\sqrt{F(x,1)}=\Omega_E`$, including both sheets and all real components. For $`F\mapsto cF(Dv)`$ the angular change of variables has derivative $`|\det D|/\|Dv\|^2`$. This gives $`c^{-1/2}|\det D|^{-1}`$ on the mass. Changing variables in the homogeneous Fourier integral gives $`|\det D|^{-1}`$ and frequency $`D\xi/\det D`$, hence $`c^{1/2-w}|\det D|^{1-2w}`$ on $`\lambda`$.

**PROVED, I(9)–(10), regularized sense.** At good $`p`$, (B) agrees with $`L_p(E,1+s)^{-1}(1-p^{-1-2s})^2`$ within a summable error. The product $`V(s)=\prod_p \nu_p(s)L_p(E,1+s)/(1-p^{-1-2s})^2`$ thus tends to $`V(0)=\zeta(2)^2\prod c_p`$, since (A) gives $`c_p/(1-p^{-2})^2`$ at every prime. Ordinary continuation and the Taylor expansion with analytic rank $`\rho`$ give
```math
\mathcal V_f(s)=\frac{V(s)}{L(E,1+s)\zeta(1+2s)^2}
 \sim \frac{4\zeta(2)^2\prod c_p}{C_E}\,s^{2-\rho}.
```
Here $`C_E`$ refers to the coefficient at $`\rho`$. Combining with the real calculation proves I(10). This regularization alone gives no convergence assertion for an unsmoothed central prime product.

## 4. The selector on all rational directions

**PROVED, S(2)–(4).** On a unit disk at large good odd $`p`$, $`W_\chi=(1+\chi z)/(1+\chi z')`$. Subtract the disk average from the eigen-equation. The mean term disappears, and the remaining conditional means see only this disk and have coefficient sum $`\beta R`$. The sup norm of the remainder is at most $`W_\chi\beta R/\nu<1`$ times itself. Thus $`g=g_{p,s}`$ is constant there and
```math
g=\frac{(1-\beta R)\nu}{\nu-\beta R W_\chi}
   =1+\chi(p^{s-1}-p^{-1-s})+O(p^{-3/2+2\epsilon}).             \tag{D}
```
Indeed $`W_\chi-1=\chi(z-z')/(1+\chi z')`$, $`\nu=1+O(p^{-1/2})`$, and $`\beta R z=(1-z^2)z'/(1-(z')^2)`$. The replacements cost $`O(Rp^{-1/2}+R^2)`$. For all directions including the root disks the norm bound of §2 and $`\beta\ll\min(1,s\log p)`$ give
```math
\|\log g\|_\infty+\|g-1\|_\infty
 \ll\min(1,s\log p)\,p^{-1+4s}.
```
All constants here are uniform at sufficiently large good primes. At each fixed exceptional prime uniform convergence to one follows from §1. This includes 2.

**PROVED, S(5), with the full normalizing product.** Set $`m_{p,s}=(1-p^{-1-s})/(1-p^{s-1})`$, $`M_s=\prod_{p\le X_s}m_{p,s}`$, $`X_s=\exp(s^{-8})`$. Let $`\chi_v`$ be the primitive character of the squareclass of $`F(v)\ne0`$, trivial on all positive integers for the squareclass one. For $`\delta\in\{0,1,-1\}`$ put
```math
L_{p,s}(\delta)=\log\frac{1-\delta p^{-1-s}}{1-\delta p^{s-1}} .
```
By (D), on the large good unit disks the difference $`\log g-L_{p,s}(\chi_v(p))`$ is dominated by a summable $`O(p^{-3/2+2\epsilon})`$ and tends uniformly to zero for each fixed prime. Taking suprema over the unit disks before summing proves that the combined error is $`o(1)`$ even with moving $`v`$. At any fixed exceptional prime all three model logarithms tend to zero. We need no squareclass formula from the odd-prime reduction at 2.

For $`h(v)\le s^{-2}`$, after clearing fixed denominators by a square, write $`D=|F(v)|`$ for the resulting nonzero integer. We have $`\log D\le4s^{-2}+O_F(1)`$, and $`q={\rm cond}(\chi_v)\le4D`$, including negative original values and arbitrary square factors. A literal bound without the coefficient constant need not hold. At $`p\mid D`$ the primitive character may still be $`1`$ or $`-1`$. Use the all-direction bound and $`|L_{p,s}(\delta)|\ll \min(1,s\log p)p^{-1+s}`$, including when $`\delta=0`$. Through $`s^{-4}`$ the combined cost is $`O(s\log^2(1/s))`$ by summing over integers and using $`s^{-16s}=O(1)`$. The remaining $`O_F(1+s^{-2})`$ prime divisors cost $`O_F((1+s^{-2})s^{4-16s})=o(1)`$. Consequently
```math
\log G_s(v)=
 \sum_{p\le X_s}\{L_{p,s}(\chi_v(p))-L_{p,s}(1)\}+o(1) .        \tag{E}
```
In particular the normalizer removes the *entire* trivial-character logarithm. There is no undetermined convergent Euler constant. The same proof applies to T's fixed quartics with the specified exceptional-place eigenfunctions.

**PROVED, S(1), elementary and uniform.** For a nonprincipal real primitive character and $`\sigma=1+1/\log X`$, the Euler product gives $`L(\sigma,\chi)>0`$. The first $`q`$ terms give $`O(\log(3q))`$ absolutely and periodic cancellation gives an $`O(1)`$ tail by summation by parts, since the partial sums starting at $`q`$ are at most $`q`$. Higher powers in $`\log L`$ are absolutely $`O(1)`$. For the conversion to a sharp prime sum the absolute error is bounded by
```math
\frac1{\log X}\sum_{p\le X}\frac{\log p}{p}
       +\sum_{p>X}p^{-1-1/\log X}\ll1.
```
Use Chebyshev and partial summation, with the tail bounded by a constant times $`1+\int_1^\infty e^{-u}du/u`$. Hence $`\sum_{p\le X}\chi(p)/p\le\log\log(3q)+O(1)`$. Only an upper bound was taken. A small $`L`$-value helps this inequality, so no ineffective lower bound or exclusion of an exceptional character occurs.

Let $`D_s'=\exp(s^{-2})`$. Mertens for ordinary primes, subtracting at most $`2\sum_{p\le D_s'}1/p`$ for the discarded range, gives
```math
\sum_{D_s'<p\le X_s}\frac{1-\chi(p)}p
 \ge\log\log X_s-\log\log(3q)-2\log\log D_s'-O(1)
 \ge (8-2-4)\log(1/s)-O_F(1).
```
This includes primes dividing $`q`$. Every summand $`L_{p,s}(1)-L_{p,s}(\delta)`$ expands as $`\sum_{j\ge1}(1-\delta^j)((z')^j-(z/p)^j)/j`$ with nonnegative terms. The first term on the indicated interval is at least $`(1-\chi(p))(e^{1/s}-e^{-1/s})/p`$. Equation (E) now gives the requested $`\exp(-e^{1/s}/2)`$ upper bound for all sufficiently small $`s`$. Fixed nonsquare times a varying square is covered with a fixed nonprincipal character. For squares (E) gives $`1+o(1)`$ after exponentiation. The proof uses no elliptic RH, Dirichlet GRH, rank equality or finiteness of Sha.

**PROVED, S(7), different operation.** For fixed $`v`$ the bracketed correction product converges absolutely by (D), and tends to one by dominated convergence away from finitely many exceptional factors. The nonprincipal quotient tends to one by Dirichlet nonvanishing at one. The trivial quotient $`\zeta(1-s)/\zeta(1+s)`$ tends to $`-1`$ by the simple pole. This gives the sign in (7). Using this continued ratio in place of the finite positive selector would change the sum.

## 5. Two constants, one missing identity

**PROVED, S(6) for $`r>0`$.** There are $`O(e^{2s^{-2}})`$ primitive projective directions in the box. The nonsquare contribution is $`o(1)`$ even before the height weight. Each remaining direction gives both points over that $`x`$, with equal height, so the factor 2 counts precisely the two lifts. The excluded points are $`E(\mathbb Q)[2]`$, including $`O`$. In particular the split part of $`B`$ is exactly
```math
\sum_{\substack{P\in E(\mathbb Q)\setminus E[2]\\ h_x(P)\le s^{-2}}}
 e^{-\pi s h_x(P)}G_s(x(P)).
```
Use $`H(P)=\lim 4^{-i}h_x(2^iP)`$, so $`h_x=H+O_E(1)`$, and the exponential changes by $`1+O_E(s)`$. The omitted Gaussian tail at $`H>s^{-2}-O_E(1)`$ is $`O_E(s^{-r/2}e^{-\pi/(2s)})`$ by splitting the exponent in half. Let $`\Gamma`$ denote the free Mordell–Weil lattice in the height metric. It has covolume $`\sqrt{R_E}`$ and each free vector has $`d`$ lifts. Euclidean Poisson gives
```math
\Theta_E(s)=\sum_{P\in E(\mathbb Q)}e^{-\pi sH(P)}
 =\frac{d\,s^{-r/2}}{\sqrt{R_E}}\sum_{u\in\Gamma^*}e^{-\pi\|u\|^2/s}.
```
Thus $`B(s)\sim\Theta_E(s)\sim d\,s^{-r/2}/\sqrt{R_E}`$. The $`\pi`$ in the weight is needed for this normalization. The finite branch omission is $`O(1)`$. In rank zero it would matter and $`B(s)\to d-\#E(\mathbb Q)[2]`$, so the positive-rank condition is essential. A nontrivial locally soluble quartic torsor has no rational lift, hence no split directions, and its sum tends to zero.

**CONDITIONAL, S(8) for the actual common cutoff.** Assume the normalized prime estimate
```math
\sum_{p\le x}a_p\log p/\sqrt p\ll_E\sqrt x\log^2(2x).
```
It follows from elliptic RH, Theorem 1.1 of [rh-sym PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf), by the classical truncated explicit formula for the normalized logarithmic derivative. To specify this use, sum the normalized von Mangoldt coefficients through a half-integer $`x`$ with Perron height $`T\in[x,x+1]`$ separated from zero ordinates by $`\gg_E1/\log(2x)`$, chosen by the classical unit-interval zero count. The coefficients are bounded by $`2\Lambda(n)`$. Truncation on $`1+1/\log x`$ costs $`O(\log^2(2x))`$ by splitting at distance $`x/2`$ and summing the near harmonic bound. Shift to $`\Re u=1/4`$ for $`-L'/L(E,1/2+u)`$. The local partial fractions from Hadamard and Stirling give $`O_E(\log^2(2x))`$ on the horizontals and $`O_E(\log(2+|\Im u|))`$ on the vertical by RH. Indeed subtract the logarithmic derivative at $`2+i\Im u`$, so zeros beyond distance one in ordinate cost a convergent inverse-square sum over unit intervals. The residues have total absolute bound $`O_E(\sqrt x\log^2(2x))`$ by the same zero count. The prime powers of exponent at least two cost $`O(\sqrt x\log^2(2x))`$ trivially. This route uses more than just a leading term of a weighted prime asymptotic.

Partial summation with $`u^{-1/2-s}/\log u`$ then bounds the tail of the first logarithmic prime powers by
$`O_E(X^{-s}(1+\log X)(1+s^{-2}))`$. This gives locally uniform convergence for $`\Re s>0`$ (on compact sets with the corresponding complex factor), hence equality of the ordered Euler product with $`L(E,1+s)`$ by continuation from absolute convergence. Higher powers and the zeta tail cost $`O(X^{-2s}/s)`$ by Hasse and summing over integers. At $`X=X_s`$, $`X^{-s}=e^{-s^{-7}}`$. The tail of $`V(s)`$ is uniformly negligible by (B). We get
```math
A(s)=\frac{\nu_\infty(s)}{4\zeta(2)^2}
 \frac{V(s)}{L(E,1+s)\zeta(1+2s)^2}(1+o(1))
 \sim b s^{-\rho}/C_E .                                        \tag{F}
```
Rank equality, Theorem 1.1 of [bsd-rank PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf), sets $`\rho=r`$. The $`4s^2`$ from the reciprocal squared zeta pole cancels the $`4`$ and the $`s^{-2}`$ at infinity. All factors $`c_p`$ and the full period survive. The sharp central-cutoff constants $`e^\gamma,\sqrt2`$ do not arise. The shift $`s>0`$ is retained until the prime tail is negligible, including the squares. In particular the pole expansion has $`\zeta(1+2s)=(2s)^{-1}+\gamma+O(s)`$ and its constant term causes only a relative $`O(s)`$ change.

**CONDITIONAL equivalence, S(9), outcome (b).** Without rank equality the ratio is asymptotic to $`C_E d^2s^{\rho-r}/(bR_E)`$ in the analytic notation above. With it,
```math
\lim_{s\downarrow0}\frac{B(s)^2}{A(s)}
   =\frac{C_Ed^2}{\Omega_E R_E\prod c_p}=M_E.                   \tag{G}
```
Assume finiteness, Theorem 1.1 of [sha-finite PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf), to set $`h=\#\mathrm{Ш}(E/\mathbb Q)`$. The exact missing estimate is that for each $`\epsilon>0`$ there is $`s_0(E,\epsilon)>0`$ such that for every $`0<s<s_0`$ with the full cutoffs of S,
```math
|B(s)^2-hA(s)|\le\epsilon A(s).           \tag{H}
```
Because $`A(s)>0`$, (G) makes (H) equivalent in both directions to $`M_E=h`$. There is no residual factor, and there is no missing prime range in (F). The hypotheses determine the limit in terms of $`C_E`$. They have not supplied its arithmetic value in this argument.

## 6. The compact Poisson question

**PROVED, the correct fixed-test formula.** Set $`G=\prod_v E(\mathbb Q_v)`$ with probability Haar and $`K=\overline{E(\mathbb Q)}`$. Use the *continuous eigenfunction* at every projective direction, including the roots, and define
```math
f_s((P_v)_v)=\prod_{p\le X_s}g_{p,s}(x(P_p))/m_{p,s}.
```
The real test here is one, as in S. In particular the exponential of the rational logarithmic $`x`$-height is a separate weight on the diagonal. It is not a continuous function on this compact group. For example multiples of a nontorsion point can approach $`O`$ simultaneously in every fixed finite set of neighborhoods, with unbounded height.

For a fixed continuous test $`f`$ with absolutely summable Fourier coefficients on $`G`$, the normalized height average tends to $`\int_K f`$. This follows by testing characters and translating a growing height ellipsoid by one fixed point on which a nontrivial restriction is nontrivial. The relative boundary error tends to zero, with a finite torsion sum. Uniform approximation works for continuous functions as well. Thus, with $`\widehat f(\psi)=\int_G f\overline\psi`$,
```math
\lim_{T\to\infty}\frac{\sum_{H(P)\le T} f(P)}{\#\{H(P)\le T\}}
      =\int_K f=\sum_{\psi\in K^\perp}\widehat f(\psi)
      =\frac1h\sum_{\xi\in H^1(\mathbb Q,E)}
                          \prod_v\widehat f_v(\xi_v) .           \tag{I}
```
The last expression is for a decomposable test, **CONDITIONAL** on finiteness of Sha for the Cassels–Poitou–Tate identification and on using probability normalizations. Local Tate duality uses the component group at infinity. With $`r>0`$, an annihilating character of the full group kills the real identity circle. Indeed its finite part has finite order, and a multiple of a nontorsion real point killing that part and the real component generates a dense subgroup of the circle. The finite torsion levels of Poitou–Tate, or the Cassels dual exact sequence under finiteness, identify the remaining annihilator with the image of localization, each fiber of size $`h`$. See also §§2 and 6 of [`torsor-duality.md`](torsor-duality.md). For the purely finite-place test no real character argument is needed. The factor $`1/h`$ just removes the repetition, for every test.

**PROVED, absolute summability for this test.** Here are details to avoid relying on pointwise Fourier inversion for arbitrary continuous functions. Fix $`p,s`$, $`0<s\le1/32`$. In projective variables
```math
\Delta_j g=(\beta R^j/\nu)\Delta_j(W_s g),\qquad
                    \Delta_j=P_j-P_{j-1}.
```
At fixed $`p`$, $`\|P_j W_s\|_\infty\ll_p p^{j/2}`$ and $`\|P_j W_s\|_2^2\ll_p j+1`$ by annuli around the finitely many simple local roots, with the same estimates at zero. For the latter bound, on distance shells of depth $`i<j`$ the squared bound $`O_p(p^i)`$ costs $`O_p(1)`$ after integration, and the remaining disks have mass $`O_p(p^{-j})`$. Boundedness of $`g`$ and (A) imply
```math
\|(\Delta_j g)\circ x\|_{L^2(E(\mathbb Q_p))}
       \ll_{p,s} R^j p^{j/4}\sqrt{j+1}.
```
Indeed in this integral against $`W_0`$ one can replace $`W_0`$ by $`P_j W_0`$. The pullback factors through a group quotient of size $`O_p(p^j)`$. In local analytic charts, translation by the formal group of depth $`j+C_p`$ moves the projective coordinate by at most $`p^{-j}`$, by local Lipschitz continuity of the map $`(P,Q)\mapsto x(P+Q)`$ near $`E(\mathbb Q_p)\times\{O\}`$, compactness and finitely many charts, also at $`O`$. The depth subgroup has that index bound by the one-dimensional formal parameter. Cauchy–Schwarz and Parseval on the quotient now bound the sum of absolute Fourier coefficients of this increment by $`O_{p,s}(\sqrt{j+1}\,p^{(-1/4+2s)j})`$. Sum over $`j`$, then take the finite product over the primes. This licenses (I) for each fixed $`f_s`$. It gives no uniform Fourier norm as $`s`$ shrinks.

**PROVED, the zero coefficient tends to one.** At each prime,
```math
\widehat{(g_{p,s}\circ x)/m_{p,s}}(0)
  =\frac{\langle W_0g_{p,s}\rangle}{\nu_p(0)m_{p,s}},
 \qquad \nu_p(s)=\langle W_sg_{p,s}\rangle .                    \tag{J}
```
On the complement of root disks in the support of $`W_0`$, all reductions have the split sign, so (D) makes $`g/m_{p,s}=1+O(p^{-3/2+2\epsilon})`$. The root disks have elliptic Haar probability $`O(1/p)`$ by the exact mean in §2 at $`s=0`$. Their pointwise error is $`O(p^{-1+4\epsilon})`$. Thus the sum of the local $`L^1`$ errors tends to zero by dominated convergence and the fixed-place limit. Expanding the product and using independence for **ambient** Haar gives
```math
\|f_s-1\|_{L^1(G)}\to0,\qquad \widehat f_s(0)\to1.
```
For $`r>0`$, (F) instead gives $`A(s)\asymp s^{-r}`$ under the named inputs. Even the unnormalized product of the $`g`$'s would have mean $`\sim M_s`$, which grows faster than any power by the first term of its logarithm on $`X_s/2<p\le X_s`$. In (J) the eigenvalue integral samples nonsplit fibers with positive weight. These have no preimage on $`E(\mathbb Q_p)`$. The normalized real eigenfunction, if inserted, tends uniformly to one and cannot supply $`\nu_\infty(s)`$. This rules out the proposed identification of the eigenvalues with the local zero coefficients of the **same** test.

**PROVED, an additional bound on the closure.** For $`r>0`$,
```math
\int_K|\log f_s|\,dP=o(1).                \tag{K}
```
Fix a rational nontorsion point $`P_0`$ and put $`m_p'={\rm ord}(\bar P_0)`$ at good primes. Haar on $`K`$ pushes to uniform measure on the image of rational reduction. The chance of a root disk is at most $`4/m_p'`$ for odd good $`p`$, since reduction then lands in $`E[2]`$. It suffices by the preceding unit and root estimates for logarithms to show $`\sum_p p^{-1+4\epsilon}/m_p'<\infty`$. Now
```math
\sum_{m_p'\le Z}\log p\ll_{E,P_0} Z^3
```
because every such prime divides the denominator of some $`x(nP_0)`$, $`1\le n\le Z`$, and its total log denominator is bounded by the sum of $`O_{E,P_0}(n^2)`$ heights. On $`D<p\le2D`$ use this with $`Z=D^{1/5}`$, bounding the small-order part by $`O(D^{-1+4\epsilon+3/5})`$ and the rest by $`O(D^{4\epsilon-1/5})`$. Both exponents are negative. Dyadic summation and fixed-place convergence prove (K) with no independence assumption. In particular $`f_s\to1`$ in probability on $`K`$. **OPEN here:** uniform integrability on $`K`$ is not a consequence of (K). This proof makes no assertion that $`\int_K f_s\to1`$.

### The branch values at simultaneous height and prime cutoffs

**PROVED, a spike at every rational branch point.** Although the definition of $`B`$ excludes $`F=0`$, the compact continuous test has forced values there. For $`T_2\in E(\mathbb Q)[2]`$, in particular $`O`$,
```math
\boxed{\displaystyle
        \log f_s(T_2)\sim \frac{X_s^{2s}}{2s\log X_s}
                  =\tfrac12 s^7\exp(2s^{-7}).}                 \tag{L}
```
To prove this use $`g=1+(m_p^W)^{-1}N_s W_s+O(p^{-2+8\epsilon})`$ from §2. At the root the exact conditional means give
```math
\begin{split}
 N_s W_s(x(T_2))
 &=\beta\left((1-R)\sum_{j\ge1}R^j R^{-\lfloor j/2\rfloor}T
                                  -R m_p^W\right)\\
 &=\beta R(2T-m_p^W).
 \end{split}
```
Indeed the series without $`T`$ is $`2R/(1-R)`$. Since $`T=1+O(1/p)`$, $`m_p^W=1+O(p^{-1/2})`$, and $`\log m_{p,s}=(1-z^2)z'+O((z')^2)`$,
```math
\log(g_{p,s}(x(T_2))/m_{p,s})
       =(1-z^2)(1-z)p^{-1+2s}+O(p^{-3/2+2\epsilon}).
```
The errors sum to $`O_E(1)`$ including fixed exceptions. For $`p\le\sqrt{X_s}`$ the main terms sum to at most $`O(X_s^s/s)`$ even over integers. On the rest $`z\to0`$ uniformly. The prime number theorem and partial summation give the equivalent $`\int_{\sqrt{X_s}}^{X_s} u^{-1+2s}du/\log u`$. To see uniformity, use $`\pi(u)=\operatorname{li}(u)+o(u/\log u)`$ uniformly in this range and the decreasing weight, with endpoint errors bounded by the same relative error times the integral plus the negligible lower endpoint. Substitution $`v=2s\log u`$ reduces the integral to $`\int_{s\log X_s}^{2s\log X_s} e^v dv/v\sim X_s^{2s}/(2s\log X_s)`$. This proves (L).

Consequently the **unchanged** $`f_s`$, averaged over $`H(P)\le s^{-2}`$ or against the normalized Gaussian of parameter $`s`$, has average tending to infinity faster than every power, by the $`O`$ term alone. In fact the two denominators are respectively $`O(s^{-r})`$ and $`O(s^{-r/2})`$. This refutes using the same continuous test without a correction at the simultaneous cutoffs. Setting just the point values to zero changes no ambient Fourier coefficients, and cannot be implemented by Fourier inversion of a continuous function. For fixed $`s`$ omitting finitely many points from the height average in (I) costs nothing in the limit as $`T\to\infty`$. That argument is not uniform in $`s`$.

**PROVED, exact size off the branch to leading order.** There is also a useful global envelope, for all rational nonbranch directions with no height cutoff,
```math
\log G_s(v)\le o(1)+o(s)\,h(v).                 \tag{M}
```
On the unit disks use (D) and $`L_{p,s}(\chi)\le L_{p,s}(1)`$. The summed error is $`o(1)`$ uniformly. At primes dividing the nonzero value of $`F`$, sum the all-direction/log-normalizer bound as in §4 through $`s^{-4}`$. Above it use $`O_F(1+h(v))`$ prime divisors, each costing $`O(s^{4-16s})`$. This proves (M). Thus the full Gaussian sum, **after explicit subtraction**, satisfies
```math
\sum_{P\in E(\mathbb Q)} e^{-\pi s H(P)} f_s(P)
               -\sum_{T_2\in E(\mathbb Q)[2]} f_s(T_2)
                     =B(s)+o(s^{-r/2}).                          \tag{N}
```
Indeed (M) absorbs the tails beyond $`h_x>s^{-2}`$ by Gaussian decay, and on the box the height change is a factor $`1+O(s)`$. Nonsquares in $`B`$ give $`o(1)`$. The left side divided by $`\Theta_E(s)`$ tends to one. This uses no analytic input.

If a continuous cutoff is desired, fix one large good odd prime $`p_0`$ and remove the projective disks agreeing with a rational branch direction modulo $`p_0^j`$, with $`j\log p_0>s^{-2}+O_E(1)`$ and $`j`$ chosen to tend to infinity. For each branch the nonzero cross determinant with a primitive direction in the box has absolute value $`\le C_E e^{s^{-2}}`$, so choose the additive constant larger than $`\log C_E`$. The modified test is continuous and agrees exactly on all retained rational points of the box. It kills the branch terms and has the same leading Gaussian after (M). Its zero coefficient still tends to one by (J) and the vanishing local mass of the removed disks. This is a modification of the test, with an explicitly stated height dependence.

### The actual unnormalized formula and the cutoff issue

**PROVED.** Write $`D=E(\mathbb Q)_{\rm tors}`$, choose a lift of $`\Gamma`$ to $`E(\mathbb Q)`$, and for $`\psi\in\widehat G`$ trivial on $`D`$ let $`\xi_\psi\bmod\Gamma^*`$ record its phase on $`\Gamma`$, so $`\psi(P)=\exp(2\pi i\langle \xi_\psi,P\rangle)`$ there. Fourier inversion of $`f_s`$, summation over $`D`$, then Gaussian Poisson on $`\Gamma`$ give the exact identity
```math
\sum_{P\in E(\mathbb Q)} e^{-\pi sH(P)}f_s(P)
 =\frac{d\,s^{-r/2}}{\sqrt{R_E}}
   \sum_{\substack{\psi\in\widehat G\\\psi|_D=1}}\widehat f_s(\psi)
           \sum_{\ell\in\Gamma^*}e^{-\pi\|\ell-\xi_\psi\|^2/s}.   \tag{O}
```
The inner sum is bounded uniformly in its shift for each $`s>0`$, so the absolute summability proved above suffices. For the exact $`B`$ at finite $`s`$, add the nonsquare remainder and use the Fourier transform on the free lattice of the finite weight $`e^{-\pi s h_x(P)}\mathbf1_{h_x\le s^{-2},\,P\notin E[2]}`$ before summing. If this weight differs on torsion translates, keep the finite torsion sum explicitly. Equation (N) gives the simpler asymptotic version with the full branch subtraction. For a fixed test and a separate Gaussian parameter tending to zero, only $`\xi_\psi=0\bmod\Gamma^*`$ survives after normalizing by the lattice mass. These are precisely the characters in (I). There is no such projection identity for a finite Gaussian width. The annihilating characters are exactly the zero-*phase* part of (O), distinct from the single ambient zero coefficient in (J).

**WRONG as a proposed deduction from a matching of cutoffs.** The original $`B`$ uses primitive directions even over nonsplit fibers and an explicit branch exclusion. It can be recovered to leading order from the subtracted diagonal test in (N). The original $`A`$ uses a different measure, includes nonsplit input even locally, and does not occur as the Haar zero coefficient in (O). The unchanged simultaneous average even has the divergence (L). If one uses the modified test or subtracts the branch terms, the simultaneous normalized answer is $`1+o(1)`$, by (N), regardless of the arithmetic normalization in (G). Passing to a fixed-test limit first instead gives (I), in which the order of the kernel of localization cancels exactly. One must not infer a bound on the complete moving annihilator sum just from its zero coefficient. No proposed equality of that sum to a separately defined scalar as an accidental numerical limit is needed here.

In particular no unique matching is forced even by the two separate asymptotics. Replace $`X_s`$ by $`\exp(s^{-a})`$ for any fixed $`a>6`$, leaving $`h\le s^{-2}`$. The character lower bound in §4 now has $`a-2-4>0`$ in place of $`8-2-4`$. The estimates on the omitted prime tail in (F) continue to hold. One can even change $`s^{-2}`$ to $`c s^{-2}`$ with any fixed $`c>0`$ without affecting either constant. On the other hand changing only the Gaussian to $`e^{-\pi u s h_x}`$ for fixed $`u>0`$ multiplies the leading ratio by $`u^{-r}`$ and leaves $`f_s`$, (I), and all the principal eigenvalues untouched. This gives an explicit test of what the compact identity can know. A normalization theorem for the *absolute* Gaussian mass would indeed suffice, but (H) specifies its content. Choosing a height cutoff as a function of the prime cutoff supplies no such theorem.

## 7. The triple orbit and the fake data

**PROVED, T(1)–(6), with the specified regularization for (3).** A degree-two line bundle on a locally soluble genus-one curve gives a flat double cover. Over $`\mathbb Q`$ the trace splitting and Euler characteristic give $`\mathcal O\oplus\mathcal O(-2)`$, so the multiplication on the second summand is the quartic. Its scale can be fixed by a rational square to make $`dx/y`$ the chosen rational invariant differential. The scalar $`U_v(a,s)`$ uses the squareclass gamma or discriminant quotient of T(1). Under $`a\mapsto c^2a`$ it scales by $`|c|_v^{2s-1}`$.

Sharp three-transitivity gives one element of $`{\rm PGL}_2`$ per ordered distinct triple. The product of the three fractional-linear Jacobians cancels the change in the product of the three differences, proving the stated Haar normalization. Write $`gu_i=\lambda_i v_i`$ for the three reference columns. Multiplying the three determinant identities gives $`\prod_i\lambda_i^2= \pm\det(g)^3/\prod_{i<j}[v_i,v_j]`$. The product of the three rescalings of the arguments of $`U`$ is therefore $`\prod_{i<j}[v_i,v_j]^{-2}`$. This proves T(4). On passing to primitive or unit columns the affine norm powers cancel, leaving the determinant exponent $`-2s`$ and the three measures $`d\lambda_p=(1+p^{-1})d\mu_p`$ or angular length modulo sign. This is T(5). No permutation factor occurs.

On the weighted $`L^2(U_vd\lambda_v)`$, the determinant kernel is symmetric. Its squared norm is finite by Hölder with exponents $`3/2,3`$ on the product since the weights are $`O_{v,s}(|F|_v^{-1/2})`$, and the determinant singularity $`|[v,u]|_v^{-12s}`$ is integrable for $`12s<1`$. Bounded truncations converge in Hilbert–Schmidt norm, so taking the trace of the cube gives the integral by monotone convergence and continuity of the trace of three Hilbert–Schmidt factors. In projective probability the kernel of $`D_s`$ is $`d_s|[v,u]|_p^{-2s}`$, since the coincidence increments with masses $`p^{1-j}/(p+1)`$ give exactly (C) after compression, with
```math
d_s=1-\beta R=(1+p^{-1})(1-R)/(1-(z')^2).
```
At finite places $`W_s=\beta U_p`$ by the discriminant-index identity, yielding the scalar $`\beta^2 a_p^*`$ on T's $`T_p`$. At infinity $`U_\infty=m_w/G_0(w)`$ and $`2c(w)=\Gamma_{\mathbb R}(2s)/\Gamma_{\mathbb R}(1-2s)=a_\infty^*`$ by duplication and reflection. These are exactly T(6). At exceptional finite places of a rational quartic, use $`W_s=\beta U_p`$ as definition. On split fibers the limit is $`2|F|_p^{-1/2}/(1+p^{-1})`$, giving (A) by a local identification with $`E`$. At almost all primes the smooth locally soluble double cover has the same point count as its Jacobian. The nonzero eigenvalues can be computed on continuous functions since the kernel rows vary continuously in the weighted $`L^2`$ norm by the same Hölder argument and translation in local charts.

**PROVED, T(7) and T(3).** Conjugate to a fixed measure by moving square roots of the weights to both sides of the kernel. At a fixed place dominated convergence in the squared kernel integral gives a rank-one limit, after multiplying the real operator by $`s^2`$. At good primes subtract the rank-one kernel $`d_s`$ in the $`W_s d\mu_p`$ model. The squared Hilbert–Schmidt error is
```math
\ll\sum_{j\ge1}p^{4\epsilon j}
          \frac{p^{1-j}}{p+1}\langle(P_j W_s)^2\rangle
       \ll p^{-1+4\epsilon}.
```
This follows by summing over coincidence depths and conditional independence on each disk. The squared singular values after the first sum to at most that error by best rank-one approximation. Hence the absolute cubes after the first sum to $`O(p^{-3/2+6\epsilon})`$, summable. This proves the trace-ratio product tends to one. The stated scalar regularizations are
$`\prod^{\rm reg}\beta=\zeta(2-2s)/\zeta(2s)`$ and $`a_\infty^*\prod^{\rm reg}a_p^*=1`$ by the completed zeta functional equation. Substitution gives T(3) since $`(\zeta(0)/\zeta(2))^2=1/(4\zeta(2)^2)`$. This proves a regularized product statement only, with analytic rank, without an adelic unfolding.

**PROVED, T(8) and the split triple count.** For rational $`a\ne0`$, all powers of $`|a|_v`$ cancel by the product formula, the finite discriminants contribute $`D_a^{s-1/2}`$, and the remaining factors give exactly the completed quadratic Dirichlet quotient, equal to one by the functional equation with sign one. This includes $`\zeta`$ for the trivial character. Thus rational nonbranch triples all have weight one under that pointwise continuation. Their unrestricted sum diverges. For split triples the single weighted sum is $`\Theta_E(s)+O(1)`$, since there are two points per split direction away from branches. Equal-direction pairs have weight sum $`O(s^{-r/2})`$ by the same bound at $`2s`$. With a free third direction this is $`O(s^{-r})=o(s^{-3r/2})`$. Hence $`s^{3r/2}Q(s)\to d^3/R_E^{3/2}`$. **CONDITIONAL** on rank equality and finiteness, the last comparison of T §5 is again equivalent to (H) by taking a positive cube root. Its value is **OPEN**.

**PROVED, fake-datum test with a distinction.** I applied the test of §5 of [`lattice-audit.md`](lattice-audit.md).

* Enlarge the formal kernel of localization by a finite group $`F_0`$, with zero new local images. All I, R, S and T calculations before the BSD comparisons are unchanged, including the actual primitive-direction $`B`$. In (I) the multiplicity of every summand and the denominator are both multiplied by $`\#F_0`$. One can take $`F_0=(\mathbb Z/n)^2`$ even if one wants an alternating perfect pairing on that extra group. This is a statement about the formal identities and does not realize a new Galois cohomology group for the same elliptic curve.
* For a subgroup $`M'`$ of index $`i`$ in $`E(\mathbb Q)`$, let $`d'`$ be its torsion order and $`j`$ the index of its image in the free group. Then $`i=jd/d'`$, $`R'=j^2R_E`$, $`d'^2/R'=d^2/(i^2 R_E)`$. The local operators, $`A`$, the primitive-direction selector, and T's rational triple integrands are unchanged. **WRONG** would be to retain S(6) for the same $`B`$ with this smaller right side. For instance $`2E(\mathbb Q)`$ on 37a1 misses the generator and has index two. Its lattice count has half the leading mass, while the rational directions still include both lifts of every split nonbranch fiber. A modified sum restricted to $`M'`$ has the reduced mass, and a correspondingly restricted ordered triple has the cube of that reduction. The closure and its finite images can also change, so the original annihilator need not work for the new group.

Thus the rational fibers do detect the full point group. The new invisible kernel test alone suffices to show why the displayed formal dualities do not determine its size. The single additional statement needed for this route is (H), or an independent global mass formula implying it and tying the true localization kernel to the absolute height measure.

## 8. Finite-$`s`$ drift and numerical tests of the normalization

**PROVED for the selector, CONDITIONAL for the analytic side.** There is a detectable first correction in rank one. Write $`d_2=\#E(\mathbb Q)[2]`$. In the original ranges,
```math
\begin{split}
 B(s)&=\frac{d\,s^{-r/2}}{\sqrt{R_E}}\big(1+O_E(s\log(1/s))\big)-d_2,\\
 A(s)&=\frac{b s^{-r}}{C_E}(1+O_E(s)),\\
 \frac{B(s)^2}{A(s)}&=M_E\left(1-\frac{2d_2\sqrt{R_E}}d\,\sqrt s
                               +O_E(s\log(1/s))\right)\qquad(r=1).
 \end{split}                                                     \tag{P}
```
These estimates use the same inputs as (F)–(G), without assuming a Sha value.

To check the rates, the errors in (D) for the log relative to $`L_{p,s}(\chi)`$ can be bounded by $`O(s\log p\,p^{-3/2+2\epsilon})`$. Indeed $`g-1=\beta R(W_\chi-1)/(\nu-\beta R W_\chi)`$, so all the errors in this expansion carry $`\beta\ll s\log p`$. The model logarithm after its linear term is bounded by $`O((1-z^2)(z')^2)`$ by $`1-z^{2j}\le j(1-z^2)`$. For prime divisors through $`s^{-4}`$ use $`\sum_{p\le U}\log p/p=O(\log U)`$ by Chebyshev instead of the integer bound. For fixed exceptional primes $`W_s-W_0`$ has $`L^1`$ norm $`O_p(s)`$ by the canceled split expression and the integrable majorant $`(1+v_p(F))|F|_p^{-1/2}`$ up to a fixed constant for integral $`F`$. The nonconstant operator part is $`O_p(s)`$ by §1. This proves the sharper error for the selector on split directions. The finite branch term is subtracted from $`\Theta_E`$ before the relative approximation and the dual lattice tail is exponentially small.

For $`V(s)`$ the exact good-prime mean from §2 is
```math
m_p^W=T-\frac{a_p(z-z')}{(p+1)(1-(z')^2)} .
```
In §2 the error in $`\nu-m_p^W-(1-z^2)/p`$ is $`O(s\log p\,p^{-3/2+2\epsilon})`$. Both the discarded depth terms and the first variance error carry $`\beta`$, the inverse-mean replacement costs $`O((1-z^2)p^{-3/2})`$, and the perturbation remainder carries $`\beta^2 p^{-2+8\epsilon}`$. Subtract $`D_p(s)=L_p(E,1+s)^{-1}(1-z^2/p)^2`$ from $`m_p^W+(1-z^2)/p`$. The result and its first derivative are $`O(p^{-3/2+2\epsilon})`$ and $`O(\log p\,p^{-3/2+2\epsilon})`$, respectively. This follows by expanding the two explicit expressions, whose terms $`1-a_p z/p-z^2/p`$ coincide, and differentiating $`z,z'`$ with factors $`\mp\log p`$. Dividing the difference by $`D_p(s)`$ preserves these bounds as $`D_p`$ is uniformly separated from zero at large primes. Summing proves $`V(s)/V(0)=1+O_E(s)`$. The remaining real factor and the pole and Taylor expansions in (F) have relative errors $`O_E(s)`$, and the finite cutoff errors are smaller. This proves (P). In particular the rank-one ratio must eventually lie **below its own limit**, even if a short numerical run approaches that limit from above.

### Numerical inputs and what was evaluated

**Numerical checks, HEURISTIC as approximations to S's full sums.** I used the generators and normalization data underlying §3 of [`numerics.md`](numerics.md), specifically [`numerics/gens.txt`](../numerics/gens.txt) and [`numerics/curves.json`](../numerics/curves.json). I did not independently certify the generator indices or the asserted orders of Sha. Both curves have recorded $`d=\prod c_p=1`$. I used the separate table entries for $`R_E,C_E,\Omega_E`$, with $`C_E`$ already divided by the factorial.

| Curve | $`r`$ | $`\Omega_E`$ | $`R_E`$ | $`C_E`$ | $`C_Ed^2/(bR_E)`$ |
|---|---:|---:|---:|---:|---:|
| 37a1 | 1 | 5.986917292464 | 0.051111408240 | 0.305999773834 | 1.000000000000 |
| 389a1 | 2 | 4.980425121710 | 0.152460177943 | 0.759316500288 | 1.000000000000 |

Even for $`s=1/32`$, $`\log X_s=2^{40}`$. A direct enumeration up to the specified prime cutoff is infeasible. A raw product through 30,000 would omit the very mechanism selecting squares. Instead I used the following accelerated calculations, with all nontrivial finite-$`s`$ factors retained up to the stated numerical truncations. I denote the approximations by $`B_{\rm num},A_{\rm num}`$. The nonsquare estimate at $`X_s`$ comes from the proof in §4.

* For $`B_{\rm num}`$ I used the split-point form in §5. Enumerate one representative per pair using the recorded generators $`(0,0)`$ and, for 389a1, also $`(1,0)`$. Compute $`x,y`$ by exact rational addition, use the naive $`h_x`$, and sum twice the weight for $`h_x\le9/s`$. The free search used $`H\le9/s_{\min}+5`$ with coordinate bounds from the inverse Gram diagonal. The height margin was numerical. The largest observed $`|H-h_x|`$ was 0.461 or less on 37a1 and 0.687 or less on 389a1. There were 212 and 9,266 pairs in the largest naive boxes. With $`x=a/c^2,\ y=b'/c^3`$, the square root of the primitive quartic value is $`|c(2b'+c^3)|`$. I first multiplied the factors $`g_+/m_{p,s}`$ for split units through 30,000, then used the actual $`g/g_+`$ at every prime in this range dividing that integer. I omitted the remaining correction tail, the Gaussian tail and all nonsquares. These omissions use (D), (E) and the Gaussian estimate as asymptotic guidance, without a certified error at these four $`s`$.
* The odd-prime numerical operators group (C) by the two unit signs, the simple-root shells and the unresolved root disks. The probabilities on the shells conditional on reduction to a simple root are $`(p-1)p^{-i}`$ at $`i=v_p(F)\ge1`$, equally divided between signs for even $`i`$. Use the exact root mean $`R^{-\lfloor J/2\rfloor}T`$ at $`i\ge J`$. For the one bad prime on each curve the double residue root has valuation exactly one on its disk, checked by substitution at the double root modulo $`p^2`$ and the derivative modulo $`p`$, so its value is $`\beta`$. There is no further subdivision there. I used $`J=\max(7,\lceil44/\log p\rceil)`$ in the finer run. The conditional-mean matrices on the grouped atoms reproduce the full odd-prime depth-two and depth-three eigenvalues in §2.
* At 2 the affine chart has mass $`2/3`$ and $`F(x,1)\equiv1\bmod8`$ on both curves. Write $`t=Z/X`$ even on the other chart, of mass $`1/3`$. Here $`F(1,t)=t^4+4t(1+A t-(A+1)t^2)`$ and $`v_2(F)=i+2`$ for $`i=v_2(t)\ge1`$. For odd $`i`$ use ramification of discriminant exponent three and $`k=\lfloor i/2\rfloor`$. For even $`i`$ the odd part is uniform modulo 8 since the map from $`t/2^i`$ is a permutation on odd units at each depth (it is the identity plus a multiple of 2 with integral polynomial coefficients). Use the ramified, split and unramified probabilities $`1/2,1/4,1/4`$, with indices $`k=i/2,i/2+1,i/2+1`$. The shell is seen at depth $`i+1`$, the ramified distinction at $`i+2`$, and the two remaining signs at $`i+3`$. I retained these subdivisions below $`J`$ and averaged $`i\ge J`$ geometrically using the ratio $`1/(4R)`$ every two levels.
* For $`A_{\rm num}`$ use the right side of (F) before Taylor expansion. For the finite corrections compute
```math
\frac{V(s)}{V(0)}\ \simeq\
 \prod_{p\le30000}
       \frac{\nu_p(s)L_p(E,1+s)(1-p^{-2})^2}
            {(1-p^{-1-2s})^2}.
```
  Here all $`c_p=1`$. I counted the traces by reduction and used $`1-a_p z/p`$ at the multiplicative prime. With $`q_E=\sqrt N/(2\pi)`$, Fricke splitting gives the following two sums for $`L(E,1+s)`$, written using the upper incomplete gamma function:
```math
\frac{1}{\Gamma(1+s)}\sum_{n\ge1} a_n
 \left[n^{-1-s}\Gamma(1+s,n/q_E)
   +(-1)^r q_E^{-2s}n^{-1+s}\Gamma(1-s,n/q_E)\right].
```
  They follow by splitting the Mellin integral at the Fricke fixed point and substituting the reciprocal variable on the lower interval. I used 200 coefficients by the Hecke recursion and compared $`L(E,1+s)/(C_Es^r)`$ to direct quadrature of the split Mellin integral. The direct quadrature flagged roundoff at its requested tolerance. The two evaluations of that normalized quantity agreed to $`2.2\cdot10^{-11}`$ absolute on the first three scales. I used the incomplete-gamma evaluation for the table.
* For $`\nu_\infty`$ I used R(5) on modes $`|n|\le1024`$. The matrix for the real eigenvalue is the Toeplitz matrix of Fourier coefficients of $`m_w`$ on one period, multiplied on both sides by the square roots of the positive mode multipliers, then divided by $`G_0(w)`$. I integrated between the four real roots on that period using the change $`\theta=\theta_0+(\theta_1-\theta_0)u^4/(u^4+(1-u)^4)`$, composite 24-node Gauss–Legendre quadrature, at least 20 panels and at least $`1.6\cdot1024(\theta_1-\theta_0)`$ panels per interval. I used the factored quartic near its endpoints, FFT matrix products, 16 normalized iterations and the Rayleigh quotient.

| Curve | $`1/s`$ | $`B_{\rm num}`$ | $`A_{\rm num}`$ | $`B_{\rm num}^2/A_{\rm num}`$ |
|---|---:|---:|---:|---:|
| 37a1 | 32 | 21.93234 | 392.2750 | 1.22625 |
| 37a1 | 64 | 32.86003 | 988.2948 | 1.09257 |
| 37a1 | 128 | 47.94273 | 2,223.2314 | 1.03386 |
| 37a1 | 256 | 68.98423 | 4,718.3253 | 1.00858 |
| 389a1 | 32 | 74.00463 | 4,274.3113 | 1.28130 |
| 389a1 | 64 | 155.74026 | 21,353.3238 | 1.13589 |
| 389a1 | 128 | 319.53813 | 95,715.4335 | 1.06675 |
| 389a1 | 256 | 647.29843 | 405,581.4759 | 1.03307 |

**HEURISTIC interpretation.** The ratios move toward the tabulated $`M_E=1`$ in these runs. At fixed finer settings replacing the prime cutoff 30,000 by 20,000 changed the ratios by at most $`8.5\cdot10^{-6}`$, and using 5,000 changed them by at most $`2.1\cdot10^{-5}`$. At 20,000 on the first three scales, changing the local depths from $`\max(5,\lceil32/\log p\rceil)`$ to those above, the angular cutoff from 512 to 1024, the height cutoff from $`11/s`$ to $`9/s`$, and the Mellin evaluation as described changed them by at most $`1.6\cdot10^{-5}`$. The digits are for reproducibility of the approximations. These sensitivity checks give no certified truncation bound and no proof of either Sha order. In particular, extrapolating a monotone approach from above on 37a1 would conflict with (P).

**Additional numerical checks.** On 37a1 I then went to smaller $`s`$, keeping the second run's depth and $`9/s`$ height rules, with 20,000 as the prime bound and 512 as the angular mode bound. The search had 600 pairs in the largest box.

| $`1/s`$ | $`B_{\rm num}`$ | $`A_{\rm num}`$ | $`B_{\rm num}^2/A_{\rm num}`$ |
|---:|---:|---:|---:|
| 512 | 98.52558 | 9,722.2118 | 0.99847 |
| 1,024 | 140.14527 | 19,737.1090 | 0.99512 |
| 2,048 | 198.89054 | 39,770.5463 | 0.99464 |

The estimated ratio crossed below one, consistent with (P). **HEURISTIC** for the location of the crossing. In a separate 2-adic test I enumerated all 1,536 projective residues at depth ten, using actual discriminant squareclasses except for one unresolved depth-eight root disk where I used its conditional mean. At $`s=1/32`$ the resulting principal eigenvalue on both curves was 1.104591803674, within $`1.3\cdot10^{-14}`$ of the grouped calculation with the same tail. At the two bad primes the double roots were $`5\bmod37`$ and $`299\bmod389`$, with $`F(x,1)/p\bmod p`$ equal to 13 and 369 respectively.

## 9. Verdicts and next step

| Statement | Verdict | Check |
|---|---|---|
| I(1)–(2) | PROVED | Counts of all ideals, unit scalar sum and angular radial shells |
| I(3)–(4) | PROVED | Compactness, positive eigenpair and elliptic Haar pushforward (A) |
| I(5)–(8) | PROVED | Root conditional mean and depth-one variance |
| I(9)–(10) | PROVED | Stated regularization and analytic rank, with ordinary ordered product conditional as in (F) |
| R(1)–(8) and scaling | PROVED | Full-circle measure, including the real gamma division |
| Identical affine polynomials in reversed charts | WRONG if read literally | The swap in R §5 is harmless after a coordinate permutation |
| S(1)–(5) | PROVED | Character upper bound uniform in conductor, no RH input |
| S(6) | PROVED | Positive algebraic rank, both lifts, branch exclusion |
| S(7) | PROVED | Only for the prescribed continued quotient |
| S(8) | CONDITIONAL | Elliptic prime estimate and rank equality |
| S(9) | OPEN | Equivalent to strong BSD by (G)–(H) under the three named inputs |
| T(1)–(8) | PROVED | The specified regularized products, with no ordinary unfolding implied |
| T §5 comparison | OPEN | Same missing mass identity after cubing |
| Fixed-test normalized compact Poisson (I) | CONDITIONAL for the cohomological form | Finiteness of Sha, fixed-test limit, modified real group or positive rank |
| Same continuous test supplies both $`B`$ and $`A`$ by matching cutoffs | WRONG | (J), (L), (N) and (O) separate the measures, branches and phases |

**OPEN.** The next useful test of a proposed global identity is whether it changes when the localization kernel is enlarged with zero new local images. A candidate passing this test must compute an absolute mass, for instance by comparing the branch-subtracted expression (O) to a sum using actual global torsor data with independently fixed multiplicities. Replacing each local character in (I) by all its lifts cannot do this. The exact target remains (H).
