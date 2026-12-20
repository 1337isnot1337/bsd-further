# A rank-one prime measure on norm-one characters

This calculation uses the prime-twist estimate of [`prime-mean.md`](prime-mean.md) and the low-rank formula. It gives a linear reconstruction of the complex leading coefficients of all fixed quadratic twists of a curve from **one** family of rank-one arithmetic weights on quadratic characters of prime conductor. The test is a rapidly convergent series in squarefree character values. It also has a formula using a symmetric-square factor and two adjacent Dirichlet $`L`$-functions. Rankin–Selberg unfolding identifies the total arithmetic mass with a multiple of the complementary real period. The last comparison with the original curve's regulator and Sha remains open.

The analytic input for the prime averages is the Dedekind ERH assumption in the prime-mean note, together with classical modularity, the symmetric-square and Rankin–Selberg results there, and Sato–Tate or CM prime equidistribution. No hypothesis on zeros of elliptic $`L`$-functions is used. For the arithmetic interpretation take rank equality, finiteness of Sha and the rank-zero and rank-one exact formulas as in [`twists.md`](twists.md). The conclusions are conditional on these inputs.

## 1. Characters and arithmetic weights

Let $`A/\mathbb Q`$ have conductor $`N_A`$, root number $`w_A`$, coefficients $`a_n`$ in the normalization centered at one, and full real and anti-invariant periods $`\Omega_A^+,\Omega_A^-`$ for its minimal differential. Put
```math
\sigma=-w_A,\qquad P_A=\prod_p c_p(A),\qquad
              b_\sigma=P_A\Omega_A^\sigma .
```
Fix $`H`$ divisible by $`24N_A`$. Consider primes $`q\equiv\sigma\bmod H`$. One may restrict further to a nonempty union $`\mathcal P`$ of Frobenius classes in a fixed finite Galois field containing $`\mathbb Q(\mu_H)`$ and unramified outside $`H`$, all with this same restriction on $`\mu_H`$. Write $`\delta>0`$ for their natural prime density. Let
```math
D_q=\sigma q,\qquad \chi_q(n)=\left(\frac{D_q}{n}\right)
                        =\left(\frac n q\right).
```
Indeed $`D_q\equiv1\bmod H`$ is a fundamental discriminant and quadratic reciprocity gives the last equality, with the usual factor at two. The conductor is $`q`$, the parity is $`\sigma`$, and every prime dividing $`H`$ is split.

These are genuine toric restrictions of global characters of Bloch's extension of **any** fixed positive-rank curve $`E`$, in particular of $`E=A`$ when $`A`$ has positive rank. To see this in the notation of [`adelic.md`](adelic.md), divide $`G(\mathbb A)`$ by the rational torus and split off $`\mathbb R^r`$ by the positive real torus and the map $`\lambda`$. The complementary compact group $`K`$ contains the norm-one idele classes $`U=(\widehat{\mathbb Z}^{\,\times})^r`$. Positive real normalization of the ideles incorporates the archimedean sign when $`\chi_q`$ is odd. Let $`\Delta\subset K`$ be the image of the rational torsion. It projects injectively to $`E(\mathbb A)`$, so $`\Delta\cap U=0`$. The character $`\chi_q`$ on the first factor of $`U`$, trivial on the other factors, extends trivially across $`\Delta`$ and then to $`K`$ by compact abelian duality. If $`(B e_j,k_j)`$ are the remaining rational generators, choose a real frequency $`s\in\mathbb R^r`$ with
```math
e^{2\pi i\,s\cdot B e_j}
                                     =\overline{\theta(k_j)}
```
for the chosen extension $`\theta`$, using the invertible height matrix $`B`$. This gives a character of the full compact quotient. Only the norm-one toric restriction is used below. No multiplicity or measure on its possible extensions is assumed.

For a curve $`C`$, use $`h_C=\#\mathrm{Ш}(C)`$, $`d_C=\# C(\mathbb Q)_{\rm tors}`$, and $`R_C`$ for the full regulator. Let $`A_q=A^{(D_q)}`$ and define
```math
U(q)=\mathbf1_{\operatorname{rank} A_q(\mathbb Q)=1}
            \frac{h_{A_q}R_{A_q}}{d_{A_q}^2\sqrt q}
                                      \#A(\mathbb F_q)[2] .
```
The root number of $`A_q`$ is $`w_A\chi_q(-N_A)=-1`$. The local calculation of §§1,5 of the twist note therefore gives
```math
L'(A_q,1)=b_\sigma U(q).                   \tag{1}
```
At the bad primes the twists are locally isomorphic, at $`q`$ the component number is $`\#A(\mathbb F_q)[2]`$, and the period is $`\Omega_A^\sigma/\sqrt q`$. Higher odd analytic ranks have zero first derivative. Thus the only nonzero weights are lower-rank arithmetic quantities.

Fix $`0\le\Phi\in C_c^\infty((1,2))`$ of integral one. For a function $`F`$ of $`q`$ set
```math
\mathcal A_X(F)=\frac1{2\delta X\log X}
             \sum_{q\in\mathcal P}(\log q)\Phi(q/X) U(q)F(q),
         \qquad
          \mathbb E_X F=\frac{\mathcal A_X(F)}{\mathcal A_X(1)}.
```
The denominator is positive for large $`X`$ by the calculation below.

## 2. Independent local signs in the arithmetic limit

For a curve $`C`$ with good reduction outside $`H`$ put
```math
K_{C,H}(z)=\prod_{p\mid H} L_p(C,1+z)
            \prod_{p\nmid H}\sum_{k\ge0}
                       \frac{a_{p^{2k}}(C)}{p^{2k(1+z)}} .
```
At zero use the symmetric-square continuation of the product. For every $`0<\beta<1-8/(3\pi)`$, uniformly over squarefree $`d\le\sqrt X,\ (d,H)=1`$,
```math
\boxed{\displaystyle
  b_\sigma\,\mathcal A_X(\chi_q(d))=
          K_{A,H}(0)\prod_{p\mid d}\frac{a_p}{p+1}
                      +O((\log X)^{-\beta}).}                      \tag{2}
```
Implied constants here may depend on all the fixed data, including the finite field and Frobenius classes. In particular, under $`\mathbb E_X`$ the signs $`\chi_q(p)`$ for any fixed finite set of primes outside $`H`$ tend jointly to **independent** signs of means $`a_p/(p+1)`$. Their marginal probabilities at $`\epsilon=\pm1`$ are
```math
\frac{p+1+\epsilon a_p}{2(p+1)}
       =\frac{(p+1-\epsilon a_p)^{-1}}
               {(p+1-a_p)^{-1}+(p+1+a_p)^{-1}} .                   \tag{3}
```
These are proportional to reciprocal local point counts of the two unramified twists. The law is unchanged by the allowed fixed Frobenius restriction.

Here are details of the extension of §1 of the prime-mean note. Write $`\lambda(n)=a_n/\sqrt n`$ and $`f_0(n)=|\lambda(n)|`$. We first have
```math
\sum_{n\le x} f_0(n)\ll_{A,\beta}x(\log(2x))^{-\beta}.
                                                                    \tag{4}
```
Indeed the mean of $`f_0(p)`$ on primes is $`\kappa=8/(3\pi)`$ in the non-CM case and $`2/\pi`$ in the CM case, by integrating the corresponding laws of $`a_p/(2\sqrt p)`$. Partial summation and $`f_0(p^k)\le k+1`$ give
```math
\sum_{m\le x}\frac{f_0(m)}m
               \le\prod_{p\le x}\sum_{j\ge0}\frac{f_0(p^j)}{p^j}
               \ll(\log x)^{\kappa+o(1)} .
```
To gain the extra logarithm expand $`\log n`$ by the exact prime powers dividing $`n`$. Multiplicativity and positivity give
```math
\sum_{n\le x} f_0(n)\log n
          \le \sum_{m\le x} f_0(m)
              \sum_{p^k\le x/m} k(\log p) f_0(p^k)
          \ll x\sum_{m\le x}\frac{f_0(m)}m ,
```
by the Chebyshev bound for $`k=1`$ and the elementary bound for higher powers. Divide by $`\tfrac12\log x`$ above $`\sqrt x`$ and bound the part below it by the divisor function. This proves (4).

Use the odd approximate functional equation of the prime-mean note for $`A_q`$ with $`Q_A=\sqrt{N_A}/(2\pi)`$. The kernel is the Mellin inverse of $`e^{z^2}\Gamma(1+z)/z^2`$, and the coefficients are $`2\lambda(n)\chi_q(n)/\sqrt n`$ at argument $`n/(Q_A q)`$. The sign choice and conductor $`N_A q^2`$ justify the same formula for either parity of $`\chi_q`$.

On inserting $`\chi_q(d)`$, the prime sum is off diagonal when the squarefree part of $`nd`$ outside $`H`$ is nontrivial. The corresponding quadratic field in the prime variable is ramified at some odd prime outside $`H`$, so it is disjoint from the fixed field. Its compositum has bounded degree and log discriminant $`O(1+\log(nd))`$. Thus (3) in the prime-mean note, using the stated Dedekind ERH input, has the same bound with $`\log(2nX)`$ replaced by $`\log(2ndX)`$. This uses only a fixed class at the cyclotomic part, which may equally be $`-1`$. By (4) the resulting total error before division by $`X\log X`$ is
```math
\ll\sqrt X\sum_{n\ge1}\frac{f_0(n)}{\sqrt n}
       \log(2ndX)(1+\log^+(X/n))\min(1,(X/n)^3)
                      \ll X(\log X)^{1-\beta}.
```
For the last bound use dyadic intervals about $`X`$, applying (4) above $`\sqrt X`$ where the logarithmic saving is uniform. The smaller terms are $`O(X^{3/4}(\log X)^3)`$ by the divisor bound.

On the diagonal the factor at $`p\mid d`$ selects the odd powers in the Dirichlet series instead of the even powers. As $`q>d`$, a missing term with $`q\mid n`$ must have $`q^2\mid n`$ and is negligible by rapid decay. The Mellin series is precisely
```math
K_{A,H}(z)\prod_{p\mid d}
                   \frac{a_p p^{-1-z}}{1+p^{-1-2z}} .               \tag{5}
```
This follows by taking the odd and even parts of $`1/(1-a_p x+p x^2)`$ at $`x=p^{-1-z}`$. On $`\Re z\ge-1/8`$ the extra product is bounded uniformly in $`d`$, since each large-prime factor is at most $`O(p^{-3/8})`$ there. Its derivative at zero is uniformly bounded by Cauchy's estimate. As in the prime-mean note the symmetric-square expression for $`K_{A,H}`$ permits a shift to $`\Re z=-1/8`$. The double pole at zero gives (5) at zero times $`\log q`$ plus $`O(1)`$, before the outside factor two. The smooth prime number theorem in the fixed class set proves (2), with $`K_{A,H}(0)>0`$ by Rankin–Selberg. Taking finite Fourier inversion on the signs proves (3).

## 3. Rankin–Selberg normalization of the mass

Write $`\psi(N_A)=[{\rm SL}_2(\mathbb Z):\Gamma_0(N_A)]`$ and
```math
D_p(s)=\sum_{j\ge0}|\lambda(p^j)|^2 p^{-js},\qquad
   F_{A,H}=\prod_{p\mid H}
                  \frac{L_p(A,1)}{(1-1/p)D_p(1)} .
```
The local Hecke series gives $`(1-p^{-1})D_p(1)=K_p(0)`$ for a good $`p`$, where $`K_p`$ denotes the even-power factor in §2. Consequently
```math
K_{A,H}(0)=F_{A,H}\operatorname{Res}_{s=1}
                       \sum_{n\ge1}|\lambda(n)|^2 n^{-s} .
```
More explicitly the good factor equality at general $`z`$ is $`(1-p^{-1-2z})D_p(1+2z)=K_p(z)`$. The residue displayed here is in the variable $`s`$, since one divides by $`\zeta(s)`$ before putting $`s=1+2z`$.

For a modular parametrization $`\varphi:X_0(N_A)\to A`$ with $`\varphi^*\omega_A=c_\varphi\,2\pi i f(z)\,dz`$ put $`c_\infty=\#\pi_0(A(\mathbb R))`$. We get
```math
\boxed{\displaystyle
    K_{A,H}(0)=\kappa_{A,H}\,\Omega_A^+\Omega_A^-,
    \qquad
    \kappa_{A,H}=\frac{6\deg\varphi}{\pi c_\infty c_\varphi^2\psi(N_A)}
                              F_{A,H}.}                             \tag{6}
```
Indeed the usual Eisenstein series at infinity with width one and leading term $`y^s`$ has residue $`3/(\pi\psi(N_A))`$. Unfolding against $`y^2|f(z)|^2`$ gives
```math
\frac{\Gamma(s+1)}{(4\pi)^{s+1}}
                        \sum_{n\ge1}|\lambda(n)|^2 n^{-s}.
```
Thus the Rankin–Selberg residue is $`48\pi\|f\|^2/\psi(N_A)`$, with unnormalized Petersson integral. Pullback of $`(i/2)\omega_A\wedge\overline{\omega_A}`$ gives $`4\pi^2 c_\varphi^2\|f\|^2=\deg\varphi\,\operatorname{Area}(\Lambda_A)`$. For a rectangular period lattice the area is $`\Omega_A^+\Omega_A^-/4`$, since each real or anti-invariant group has two components. In the other case the lattice spanned by the two primitive axial periods has index two and both groups are connected, giving $`\Omega_A^+\Omega_A^-/2`$. This proves (6). In particular
```math
\lim_{X\to\infty}\mathcal A_X(1)
                          =\kappa_{A,H}\Omega_A^{-\sigma}/P_A .    \tag{7}
```
Here the superscript $`-\sigma`$ means the opposite real structure. This is an arithmetic mean of actual rank-one weights giving the complementary period.

## 4. A linear test for the leading coefficient

Fix any target $`C=A^{(\Delta)}`$ in the quadratic twist family, including $`C=A`$, with all exceptional primes and primes dividing $`\Delta`$ included in $`H`$. Define multiplicative coefficients $`b_n(C,q)`$ using the coefficients of $`C`$ at primes dividing $`H`$, and at other primes use
```math
\sum_{k\ge0}b_{p^k}(C,q)x^k
   =\frac{1+(p+1)\chi_\Delta(p)\chi_q(p)x+px^2}
           {(1-\alpha_p^2 x^2)(1-\beta_p^2 x^2)},                 \tag{8}
```
where $`\alpha_p,\beta_p`$ are the roots of $`T^2-a_pT+p`$. Only $`a_p^2`$ is needed in the denominator. The even coefficients are $`a_{p^{2k}}`$, and the odd coefficient at exponent $`2k+1`$ is $`(p+1)\chi_\Delta(p)\chi_q(p)\sum_{j=0}^k\alpha_p^{2j}\beta_p^{2k-2j}`$. Thus $`|b_n|\le\tau(n)n`$. In the limiting mean, (2) replaces $`(p+1)\chi_\Delta(p)\chi_q(p)`$ by $`a_p(C)`$ simultaneously at distinct primes. The numerator then cancels one of the two factors $`1\pm a_p(C)x+px^2`$ of the denominator. Hence
```math
\mathbb E_X b_n(C,q)=a_n(C)+
                 O(\tau(n)n(\log X)^{-\beta})\qquad(n\le\sqrt X).
```
Indeed each coefficient uses a single squarefree character value with argument at most $`n`$.

In particular set $`Q_C=\sqrt{N_C}/(2\pi)`$, $`r_C=\operatorname{ord}_{s=1}L(C,s)`$ and
```math
W_k(y)=\frac1{k!}\int_y^\infty e^{-v}\log^k(v/y)\,dv,\qquad
   \mathcal F_C(q)=2\sum_{n\ge1}\frac{b_n(C,q)}n W_{r_C}(n/Q_C).
```
The tail decays exponentially uniformly in $`q`$. The completed functional equation calculation in [`symbols.md`](symbols.md) gives
```math
\boxed{\displaystyle \mathbb E_X\mathcal F_C(q)=
            L^{(r_C)}(C,1)/r_C!+O((\log X)^{-\beta}).}             \tag{9}
```
Indeed replacing $`b_n`$ by $`a_n(C)`$ gives the completed Mellin integral on $`\Re z=2`$ with factor $`2\Gamma(1+z)Q_C^z/z^{r_C+1}`$, whose shift to $`-2`$ gives the claimed coefficient. For the full test, the series inserted in this same integral equals
```math
\sum_n b_n(C,q)n^{-1-z}=
 \prod_{p\mid H} L_p(C,1+z)
 \frac{L^H(\operatorname{Sym}^2 f_A,1+2z)}{\zeta^H(1+2z)}
 (1+q^{-1-2z})
 \frac{L^{Hq}(\xi,z)L^{Hq}(\xi,1+z)}
 {\zeta^{Hq}(2z)\zeta^{Hq}(2+2z)}
```
with $`\xi=\chi_\Delta\chi_q`$, unitary symmetric square and superscripts omitting the indicated primes. This follows by factoring the numerator in (8) as $`(1+\xi(p)p^{-z})(1+\xi(p)p^{-1-z})`$ outside $`Hq`$, retaining the separate factor at $`q`$.

For $`A=C=E`$ let $`M_X=\mathcal A_X(1)`$ and $`B_X=\mathcal A_X(\mathcal F_E)`$. Equations (2), (6), (7) and (9) yield
```math
\frac{C_E}{\Omega_E^+P_E}=
       \begin{cases}
          \displaystyle\frac{\kappa_{E,H}}{P_E^2}\frac{B_X}{M_X^2}
                              +O((\log X)^{-\beta}),& w_E=+1,\\
          \displaystyle\frac{B_X}{K_{E,H}(0)}
                              +O((\log X)^{-\beta}),& w_E=-1.
       \end{cases}
```
The first line uses the complementary period in (7), and the second uses (1) with the positive real period. In the normalization of [`periods.md`](periods.md) (6), the remaining arithmetic target for these limits is $`h_E\operatorname{vol}(G_E(\mathbb Q)\backslash G_E(\mathbb A))/(d_E\Omega_E^+P_E)=h_E R_E/d_E^2`$. The reconstruction does not independently evaluate either limit in terms of that target.
