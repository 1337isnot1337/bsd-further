# A real-frequency distribution for rational elliptic curves of rank two

Working note. This proves a limit formula under elliptic RH, finiteness of the Tate–Shafarevich group and rank equality. It does not independently evaluate the limiting intensity arithmetically. The construction counts all integer levels, with a real variable coming from Bloch's extension. It does not use a sharp cutoff on primes.

## 1. Objects being counted

Let $`E/\mathbb Q`$ have conductor $`N`$, algebraic and analytic rank two, $`M=E(\mathbb Q)`$, torsion order $`d`$, regulator $`R`$, total real period $`\Omega`$ and finite Tate–Shafarevich group of order $`h`$. Write
```math
C=L''(E,1)/2,\qquad b=\Omega\prod_{p\mid N}c_p,\qquad
\delta=\frac{Cd^2}{bRh}.
```
Choose a basis modulo torsion and let $`H`$ be the positive height matrix in the convention of [`adelic.md`](adelic.md). Write $`\lambda(P)=Hk`$ for a point with free coordinates $`k\in\mathbb Z^2`$. Thus $`\det H=R`$ and $`\lambda`$ is the vector of real log norms of a rational lift to Bloch's extension, choosing the sign of the polarization accordingly. Use $`e(x)=\exp(2\pi i x)`$.

Take all integers $`n`$ divisible by $`\operatorname{rad} N`$. For $`p^j\parallel n`$ put
```math
B_{p,j}=E(\mathbb Q_p)/E_j(\mathbb Q_p),\qquad
B_n=\prod_{p^j\parallel n} B_{p,j},
```
where $`E_j`$ is the kernel of reduction to the Néron model modulo $`p^j`$. Write $`\rho_n:M\to B_n`$. Take the finite group $`J_n`$ of torsors in $`H^1(\mathbb Q,E)`$ which are locally zero outside the primes of $`n`$, including at infinity, and whose local classes annihilate $`E_j`$ at $`p^j\parallel n`$. Local Tate duality and the finite argument in section 1 of [`volume.md`](volume.md) give
```math
0\longrightarrow\mathrm{Sha}(E)\longrightarrow J_n
\stackrel{\mathrm{loc}}\longrightarrow
\operatorname{Ann}_{B_n^\vee}(\rho_n M)\longrightarrow 0 .
```
The proof there only requires finite local quotients, so it works with these higher reductions and at bad primes. We use multiplicative characters with values in the unit circle.

Use real frequencies $`y\in\mathbb R^2`$ satisfying $`y\cdot\lambda(\ker\rho_n)\subseteq\mathbb Z`$. For each such $`y`$, extend the character $`\rho_n(P)\mapsto e(-y\cdot\lambda(P))`$ from $`\rho_n M`$ to any character $`\chi_y`$ of $`B_n`$. Such an extension exists by divisibility of the circle. Count pairs $`(y,\xi)`$ with $`\xi\in J_n`$ and
```math
(\chi_y\operatorname{loc}\xi)_p\ne 1
\quad\text{for each good }p\parallel n.
```
Only good primes occurring to exponent exactly one carry this condition. Denote the sum of $`\Phi(y)`$ over these pairs by $`A_n(\Phi)`$. The choice of extension merely translates $`J_n`$. These pairs represent finite characters compensated by the real log-norm character so their product is trivial on rational points. The frequency lattice is discrete for each $`n`$.

## 2. Statement

Choose $`0<\beta<1`$ and a smooth bump $`\varphi`$ supported in $`(1,2)`$ of integral one with
$`\|\varphi^{(j)}\|_\infty\le A^{j+1}(j!)^{1/\beta}`$ for every $`j`$. Such compactly supported Gevrey functions exist since $`1/\beta>1`$. Put $`\kappa=-\varphi'`$. For a Schwartz function $`\Phi`$ on $`\mathbb R^2`$ with compactly supported Fourier transform and $`0\le\alpha<\beta/2`$, write
```math
\Phi_T(y)=T^{2\alpha}\Phi(T^\alpha(y-y_0)).
```
Then uniformly in $`y_0\in\mathbb R^2`$, for some $`c>0`$ depending on the fixed data,
```math
\boxed{\displaystyle
-\frac{2\Omega}{T^2}\sum_{\operatorname{rad}N\mid n}
\frac{A_n(\Phi_T)}{n}
\left[\kappa\!\left(\frac{\log n}{T}\right)
+\frac1T\kappa'\!\left(\frac{\log n}{T}\right)\right]
=\frac d\delta\int_{\mathbb R^2}\Phi(y)\,dy+O(e^{-cT^\beta}).}
```
The sum uses $`e^T<n<e^{2T}`$. In particular one can probe any fixed power scale $`T^{-\alpha}`$ with $`\alpha<1/2`$. The time weights have both signs. The convergence applies to the indicated test functions. For tests of integral one the missing arithmetic assertion is that the answer tends to the integer $`d`$.

## 3. Poisson summation in the real frequencies

Let $`\mathcal X_n`$ be the characters of $`B_n`$ nontrivial at each good $`p\parallel n`$, and put
```math
a_n(P)=\sum_{\chi\in\mathcal X_n}\chi(\rho_n P).
```
These are integer-valued and unchanged by $`P\mapsto-P`$. The exact sequence gives $`h`$ lifts for each compatible character. Such a character must be trivial on the rational torsion. Conversely for a character with this property, writing its values on the free basis as $`e(\theta_i)`$, the permitted real frequencies are $`H^{-1}(\mathbb Z^2-\theta)`$. Insert the projector $`d^{-1}\sum_{\tau\in M_{\rm tors}}\chi(\rho_n\tau)`$ and apply Poisson summation with $`\widehat\Phi(w)=\int\Phi(y)e(-w\cdot y)\,dy`$. This gives
```math
A_n(\Phi_T)=\frac{hR}{d}
\sum_{P\in M}\widehat{\Phi_T}(\lambda(P))\,a_n(P).
```
In particular both the real Jacobian $`R`$ and the factor $`1/d`$ are determined by the frequency count. The sign of the Fourier variable is immaterial by symmetry.

## 4. The local arithmetic

Write $`a_p`$ for the usual elliptic coefficient at every prime. The order of $`B_{p,j}`$ is $`N_p p^{j-1}`$ at good primes with $`N_p=p+1-a_p`$, and $`c_p(p-a_p)p^{j-1}`$ at bad primes. This uses smooth reduction, the formal group filtration, and Lang's theorem on the identity component of the special fiber.

For the zero point, consider the Dirichlet series $`\mathcal D_0(s)=\sum_{\operatorname{rad}N\mid n}a_n(0)n^{-1-s}`$. Setting $`z=p^{-s}`$, the good factor is
```math
1+\frac{N_p-1}{p}z+\frac{N_p}{p}\frac{z^2}{1-z}
=\frac{1-a_p z/p+z^2/p}{1-z}.
```
The bad factor is $`c_p(1-a_p/p)z/(1-z)`$. Thus initially for $`\Re s>1`$,
```math
\mathcal D_0(s)=\frac{\zeta(s)}{L(E,1+s)}
\prod_{p\mid N}\frac{c_p(1-a_p/p)p^{-s}}{1-a_p p^{-1-s}} .
```
This is the reason for requiring the good first-power character to be nontrivial and requiring every bad prime in the level.

For $`P\ne0`$ let $`b_P`$ be the positive square root of the denominator of its $`x`$-coordinate in a global minimal integral equation. Then $`P\in E_j(\mathbb Q_p)`$ exactly when $`p^j\mid b_P`$, by the formal parameter at the origin. Character orthogonality gives the coefficient at $`p^j`$ before dividing by $`p^j`$ as
```math
|B_{p,j}|\mathbf1_{p^j\mid b_P}
-\mathbf1_{p\nmid N,\ j=1}.
```
The constant term of the local series is one for a good prime, zero for a bad prime. Therefore the factor is $`1-p^{-1-s}`$ outside $`Nb_P`$. For $`P\ne0`$ this yields
```math
\mathcal D_P(s)=\sum_{\operatorname{rad}N\mid n}\frac{a_n(P)}{n^{1+s}}
=\frac{F_P(s)}{\zeta(1+s)} .
```
Here $`F_P`$ is the product over $`p\mid Nb_P`$ of the local polynomials divided by $`1-p^{-1-s}`$. For $`0<\eta<1/2`$ and $`\Re s\ge-\eta`$,
```math
|F_P(s)|\le C_E^{1+\omega(b_P)}
\prod_{p^j\parallel b_P}(1+j)\, b_P^\eta
\ll_E \exp(C'_E(1+\|\lambda(P)\|^2)).
```
In the first bound $`b_P^\eta`$ is a single factor outside the product. For the second use the bounded difference between logarithmic $`x`$-height and the canonical height in the chosen convention, and equivalence of norms on the free lattice. If $`P`$ fails the condition at some bad prime, the local polynomial there vanishes identically.

## 5. Mellin calculation and error bounds

Put $`K(z)=\int\kappa(v)e^{zv}dv=z\int\varphi(v)e^{zv}dv`$. For $`T\ge1`$ the Mellin transform in the level variable of the bracketed test in section 2 is
```math
W_T(s)=T(1-s)K(Ts).
```
Integration by parts gives the factor $`1-s`$, which kills the pole of $`\zeta(s)`$ at one. Optimizing the number of integrations by parts in the Gevrey bound gives $`|K(z)|\ll\exp(-c_1|z|^\beta)`$ for $`\Re z\le1`$. For fixed $`T`$ there is also rapid decay on every fixed vertical strip.

For each $`P`$ use inverse Mellin integration of $`\mathcal D_P(s)W_T(s)`$ on $`\Re s=2`$ and shift to $`\Re s=1/T`$. In the zero-point case elliptic RH ensures no other singularities on the intervening strip. In the nonzero-point case absolute convergence for the reciprocal zeta function suffices. Choose $`\eta>0`$ small enough that for $`|\Re s|,|\Im s|\le2\eta`$ the only possible pole of any $`\mathcal D_P`$ is at $`s=0`$ for $`P=0`$. This is possible by the displayed factorizations, analyticity of $`1/\zeta(1+s)`$ at zero and the isolated central zero of $`L(E,1+s)`$. Deform the segment $`|\Im s|\le\eta`$ to $`\Re s=-\eta`$ with horizontal joins.

For clarity, the reciprocal elliptic factor on the outer portions satisfies
```math
|L(E,1+\sigma+i\tau)|^{-1}
\le (2+|\tau|)^{C_E\log(2T)}
\quad(1/T\le\sigma\le 2,\ |\tau|\ge\eta).
```
To see this, center discs in the $`s`$-plane at $`2+i\tau`$. On radius four the function $`L(E,1+s)`$ has polynomial growth by its functional equation and finite order, and the center value is bounded away from zero by absolute convergence. Jensen bounds the number of zeros inside radius $`7/2`$ by $`O_E(\log(2+|\tau|))`$. Divide out the zeros inside a radius between $`3`$ and $`7/2`$ avoiding boundary zeros, using Blaschke factors of that disc. On the boundary their moduli are one. Harnack applied to the log of a polynomial upper bound divided by the modulus of the zero-free quotient gives a polynomial lower bound on radius two. Each removed factor there has modulus $`\gg 1/T`$, since all zeros have real part at most zero in the shifted variable. This proves the estimate and also justifies the initial shift at large imaginary heights.

On $`\Re s=1/T`$, $`|\Im s|\ge\eta`$, the decay $`\exp(-c_1(T|\Im s|)^\beta)`$ absorbs the above growth and all polynomial factors. For $`P\ne0`$, $`|1/\zeta(1+s)|\le\zeta(1+1/T)\ll T`$ on this line. On the displaced segment and the joins the factors independent of $`P`$ are bounded and $`|s|\ge\eta`$. The total integral after deformation is therefore
```math
O\left(\exp\big(C'_E(1+\|\lambda(P)\|^2)-c_2T^\beta\big)\right)
```
with positive $`c_2`$. The support of $`\widehat{\Phi_T}`$ restricts $`\|\lambda(P)\|\ll_\Phi T^\alpha`$, and its absolute value is bounded by $`\|\Phi\|_1`$ uniformly in the center. There are $`O_{E,\Phi}(1+T^{2\alpha})`$ such points. Because $`2\alpha<\beta`$ all these errors sum to $`O(e^{-c_3T^\beta})`$.

Only the zero point produces a residue. Since $`\zeta(0)=-1/2`$ and $`K'(0)=1`$,
```math
\mathcal D_0(s)=-\frac{\prod_{p\mid N}c_p}{2Cs^2}+O_E(1/s),
\qquad W_T(s)=T^2s+O_T(s^2).
```
The residue is $`-T^2\prod c_p/(2C)`$. Multiplying by the Poisson factor $`hR/d`$, by $`-2\Omega/T^2`$, and by $`\widehat{\Phi_T}(0)=\int\Phi`$ proves the asserted identity.

## 6. Critical frequency scale and exponential accuracy

There is a finite version with exponential error at a narrower resolution. Fix $`0<\epsilon<1`$ and suppose the support of $`\widehat\Phi`$ lies in
```math
\left\{w\in\mathbb R^2:
\tfrac12w^{\mathsf t}H^{-1}w\le1-\epsilon\right\}.
```
Use $`\Phi_T(y)=T\Phi(\sqrt T(y-y_0))`$ and put
```math
G_T(x)=\frac{1}{\sqrt{4\pi aT}}\exp\left(-\frac{(x-T)^2}{4aT}\right),
\qquad a=\frac1{64}.
```
Then for some $`c>0`$ uniformly in the center,
```math
\boxed{\displaystyle
2\Omega\!\!\sum_{\substack{e^{T/2}<n<e^{2T}\\\operatorname{rad}N\mid n}}
\frac{A_n(\Phi_T)}{n}(G_T'+G_T'')(\log n)
=\frac d\delta\int\Phi+O(e^{-cT}).}
```

Indeed use the Mellin test
```math
\widetilde W_T(s)=T^2s(1-s)\exp(Ts+aTs^2).
```
It is the bilateral Laplace transform in $`x`$ of $`-T^2(G_T'+G_T'')(x)`$, by integration by parts. Its residue calculation is identical to that in section 5. For a contributing nonzero $`P`$, the support hypothesis gives
```math
\log b_P\le \tfrac12\lambda(P)^{\mathsf t}H^{-1}\lambda(P)+O_E(1)
\le(1-\epsilon)T+O_E(1).
```
The first inequality uses the square denominator and the bounded height difference. Uniformly in such $`P`$, for $`\sigma\ge-\eta`$ we have
```math
|F_P(\sigma+i\tau)|\le
\exp\left(\max(0,-\sigma)\log b_P+o(T)\right)
```
by section 4 and the divisor bound, since $`C_E^{\omega(b_P)}\prod_{p^j\parallel b_P}(1+j)=\exp(o(T))`$.

Shrink $`\eta`$ so $`a\eta<\epsilon/2`$. On the left segment $`\sigma=-\eta`$ the combined exponential is at most $`\exp(-\eta\epsilon T/2+o(T))`$. On a horizontal join with $`-\eta\le\sigma\le0`$ the exponent is bounded above by
```math
T(\epsilon\sigma+a\sigma^2-a\eta^2)+o(T)\le -a\eta^2T+o(T).
```
On the rest of the joins and on the outer portions the Gaussian factor $`\exp(-aT\tau^2)`$ suffices. The polynomial and reciprocal factors from section 5 are harmless. There are $`O_E(T)`$ contributing points, giving exponential error after summation.

Finally, $`|A_n(\Phi_T)|/n\ll_{E,\Phi} T n^{1/10}`$ by the Poisson formula, since the number of characters is at most $`|B_n|\ll_E n^{1+1/10}`$. This controls both discarded tails. On $`x\le T/2`$ the Gaussian is $`\ll e^{-4T}`$ and there are at most $`e^{T/2}`$ integers. On $`x\ge2T`$ the bound $`-16(x-T)^2/T\le-8x`$ absorbs the growth and the derivatives, for example by summing in unit intervals of $`\log n`$. This proves the finite formula.

## 7. Exact conductors and an unweighted secondary term in rank two

There is a variant with no repeated level for each character, and a Gaussian weight of one sign. Take **all** positive integers $`n`$ and impose **exact conductor** at every $`p^j\parallel n`$. Thus $`\chi_y\operatorname{loc}\xi`$ factors through $`B_{p,j}`$ but does not factor through $`B_{p,j-1}`$, where $`B_{p,0}`$ is trivial. Denote this sum by $`A_n^{\rm prim}`$. The real-frequency compatibility and Poisson argument are unchanged.

With the test and Gaussian in section 6, define
```math
\mathcal N_T=\Omega
\sum_{e^{T/2}<n<e^{2T}}
\frac{A_n^{\rm prim}(\Phi_T)}{n} G_T(\log n).
```
When $`\Phi\ge0`$ this is a positive weighted count. Such tests with the stated Fourier support can be constructed by taking the absolute square of a function whose transform is supported in a sufficiently small ball. Then
```math
\boxed{\displaystyle
\mathcal N_T=\left(B_E\,e^{(1+a)T}-\frac d\delta\right)\int\Phi
+O(e^{-cT}),\qquad
B_E=\frac{\Omega h R}{d}\prod_p
\left(1+\frac{|B_{p,1}|-1}{p^2}
+\sum_{j\ge2}\frac{|B_{p,j}|-|B_{p,j-1}|}{p^{2j}}\right)(1-p^{-1}).}
```
The product is over the full local factors, each including $`1-p^{-1}`$. It converges absolutely. Thus for $`\int\Phi=1`$ the exact arithmetic expression
```math
\frac{\mathcal N_{T+1}-e^{1+a}\mathcal N_T}{e^{1+a}-1}
```
tends to $`d/\delta`$ with exponential accuracy, without requiring a separate evaluation of $`B_E`$.

**Proof.** The local character sum at level $`j\ge1`$ is now
```math
|B_{p,j}|\mathbf1_{P\in E_j(\mathbb Q_p)}
-|B_{p,j-1}|\mathbf1_{P\in E_{j-1}(\mathbb Q_p)}
```
where $`E_0(\mathbb Q_p)`$ in this display means the entire local point group. For $`P\ne0`$ the Dirichlet series is therefore
```math
\mathcal D_P^{\rm prim}(s)=
\frac{1}{\zeta(1+s)}
\prod_{p\mid b_P}\left(1+\sum_{j=1}^{v_p(b_P)}
\frac{|B_{p,j}|}{p^{j(1+s)}}\right).
```
It satisfies the same bounds as in sections 4–6. For $`P=0`$, set $`z=p^{-s}`$ and $`m_p=|B_{p,1}|`$. The local series is
```math
(1-z/p)\left(1+\frac{m_p}{p}\frac{z}{1-z}\right)
=\frac{(1-z/p)(1+(m_p/p-1)z)}{1-z}.
```
At a good prime its numerator is $`1-a_p z/p+(a_p-1)z^2/p^2`$. Let $`Q_p(z)=L_p(E,1+s)^{-1}`$ as a polynomial in $`z`$. Then
```math
\mathcal D_0^{\rm prim}(s)=
\frac{\zeta(s)U(s)}{L(E,1+s)\zeta(1+2s)},\qquad
U(s)=\prod_p\frac{(1-z/p)(1+(m_p/p-1)z)}
{(1-z^2/p)Q_p(z)}.
```
At good primes the numerator minus the denominator is
```math
\frac{(a_p-1)z^2-a_p z^3+z^4}{p^2}.
```
Thus $`U`$ is holomorphic and bounded on $`\Re s\ge-\eta`$ for $`0<\eta<1/6`$, by Hasse and absolute convergence. At $`s=0`$ the ratio at each prime is $`(m_p/p)/Q_p(1)`$, exactly one at good primes and $`c_p`$ at bad primes. Hence $`U(0)=\prod_{p\mid N}c_p`$. The pole at $`s=1`$ has residue $`U(1)/(L(E,2)\zeta(3))`$, the product in $`B_E`$. The pole at zero is simple with residue $`-\prod_{p\mid N}c_p/C`$, since $`1/\zeta(1+2s)=2s+O(s^2)`$.

Use the contour of section 6 with transform $`\exp(Ts+aTs^2)`$, shrinking $`\eta`$ to avoid any poles of $`1/\zeta(1+2s)`$ on the small rectangle. On the outer portions of the line $`\Re s=1/T`$ this reciprocal is bounded by $`\zeta(1+2/T)\ll T`$. The two residues just computed give the leading and constant terms, while the same contour bounds and level truncation give the claimed error. In particular the negative constant is a secondary term in a positive weighted count. Its conjectural magnitude is the rational torsion order.

## Scope

The same proof in rank $`r\ge1`$ uses $`\kappa=(-1)^{r-1}\varphi^{(r-1)}`$, the factor $`-2\Omega/T^r`$, and tests $`T^{r\alpha}\Phi(T^\alpha(y-y_0))`$ on $`\mathbb R^r`$. Then $`K`$ vanishes to order $`r-1`$ at zero with leading coefficient one. The central pole of order $`r`$ again produces intensity $`d/\delta`$.

The arithmetic definition of the distribution involves actual relaxed torsor groups. Its relation to $`h`$ is built into their global localization kernels. The analytic calculation evaluates the distribution using the elliptic leading term. An independent arithmetic proof that its intensity is $`d`$ would still be required for strong BSD.

The paper hypotheses are from the pinned checkout in [OpenAI Math](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771). The relevant statements are the rank equality near lines 273–282 of [bsd-rank / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex), the finiteness theorem near lines 176–181 of [sha-finite / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex), and elliptic RH near lines 202–208 of [rh-sym / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex).
