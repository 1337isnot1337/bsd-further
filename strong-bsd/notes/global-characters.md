# The normalized leading term from global characters of the Poincaré extension

Calculation. This gives two evaluations of one alternating average. One uses twists by restrictions of genuine adelic characters. The other uses only central values of even Dirichlet twists of prime conductor. The limit is the **quotient** $`C_E/(\Omega_E R_E)`$, with the inverse regulator coming from the global character equations. It remains to identify this limit with the arithmetic factor. No location of noncentral zeros is used.

## 1. A set of global characters near zero real parameters

Use the rank hypothesis, period and full height conventions of [`character-holonomy.md`](character-holonomy.md), in particular $`B=(B(P_i,P_j))`$, $`R_E=\det B`$, $`C_E=L^{(r)}(E,1)/r!`$, $`r\ge1`$. Let $`G`$ be the simultaneous extension of $`E`$ by $`r`$ tori attached to the free basis $`P_i`$, as in [`adelic.md`](adelic.md). Write $`\pi:G\to E`$. Put
```math
\ell(x)=\left(\sum_v\ell_{i,v}(x_i)\right)_{i=1}^r ,
          \qquad x\in G(\mathbb A),
```
with the local log norms restricting to $`\log|\cdot|_v`$. Thus on rational lifts of $`P_j`$ the column is $`-B_{\cdot j}`$, and it is zero on lifts of torsion. On the torus this convention is the ordinary idelic logarithm.

For a large good prime $`q`$ write $`H_q=E(\mathbb F_q)/\operatorname{red}_q E(\mathbb Q)_{\rm tors}`$. Given $`\eta\in\widehat H_q`$ and $`s\in\mathbb R^r`$ a row vector, set
```math
\Psi_{\eta,s}(x)=\eta(\operatorname{red}_q\pi(x_q))
                                  \exp(i s\ell(x)),\qquad i^2=-1.
```
Reduction is defined on the whole local base by properness. This is a continuous character, and
```math
\Psi_{\eta,s}\text{ is trivial on }G(\mathbb Q)
         \quad\Longleftrightarrow\quad
     \eta(\overline P_j)=\exp(i(sB)_j)\quad (1\le j\le r).         \tag{1}
```
Indeed it suffices to check free generators, torsion, and the rational torus. In particular the restriction to the $`j`$-th idelic torus of such a global character is $`|\cdot|^{i s_j}`$.

Take the scales
```math
L=\tfrac14\log\log q,\qquad t=L^{-1/(8r)},\qquad \delta=t^2.
```
For each $`a=1,\ldots,r`$ take **any** global character in this family subject to
```math
\|s_a\|_\infty\le\sqrt t,\qquad
    |\arg\eta_a(\overline P_j)-t\mathbf1_{j=a}|\le\delta
                                           \quad(1\le j\le r).   \tag{2}
```
Use principal arguments. Write $`S`$ for the matrix with rows $`s_a`$. Then
```math
S=tB^{-1}+O_E(t^2),\qquad
              \det S=t^r(R_E^{-1}+O_E(t)).                        \tag{3}
```
The small real parameter in (2) precludes a $`2\pi`$ ambiguity in (1) for fixed $`E`$ as $`q\to\infty`$. Conversely every allowed angular tuple has a unique small solution since $`B`$ is invertible.

Such characters exist for every sufficiently large good $`q`$. Indeed the Fourier coefficients of the uniform law of $`(\eta(\overline P_j))_j`$ vanish at all nonzero integral frequencies $`e`$ with $`\|e\|_\infty\le D=\lfloor(\log q)^{1/4}\rfloor`$. Otherwise $`\sum e_jP_j`$ reduces to a rational torsion point, and subtracting that point gives a nonzero rational point of logarithmic $`x`$-height $`O_E(1+D^2)`$ reducing to the origin. Its denominator would be divisible by $`q`$, a contradiction. Test each box against the periodization of a fixed nonnegative smooth bump of positive integral supported in the open unit cube centered at zero, rescaled to width $`\delta`$ and translated to the center in (2). Its constant Fourier coefficient is $`\gg_r\delta^r`$, while the sum of absolute values beyond $`D`$ is $`O_{r,M}((D\delta)^{-M})`$ for any fixed $`M`$. This proves existence. The same calculation with smooth inner and outer approximations gives relative frequency $`(1+o(1))(\delta/\pi)^r`$ for each box.

## 2. An alternating sum using the actual torus restrictions

For a subset $`A\subseteq\{1,\ldots,r\}`$ and a permutation $`\sigma\in\mathfrak S_r`$ set
```math
z_{\sigma,A}=\sum_{a\in A} S_{a,\sigma(a)},\qquad
  \mathfrak A f=\sum_\sigma \operatorname{sgn}(\sigma)
                  \sum_A(-1)^{r-|A|}f(z_{\sigma,A}).
```
The idele character of parameter $`z_{\sigma,A}`$ is precisely the product of the restrictions of $`\Psi_{\eta_a,s_a}`$ to torus number $`\sigma(a)`$ for $`a\in A`$. At a prime uniformizer its value is $`p^{-i z_{\sigma,A}}`$. For every constant $`w`$ the ordinary monomial identity is
```math
\mathfrak A[(w+z)^k]=0\quad(0\le k<r),\qquad
      \mathfrak A[(w+z)^r]=r!\det S.                              \tag{4}
```
Only terms involving all $`r`$ rows can survive the inclusion and exclusion. In degree $`r`$ each occurs once in a product with multinomial coefficient $`r!`$.

Retain $`Y=e^L`$, $`H=\lceil Y^2\rceil`$, the Fejér kernel $`F_H`$, and $`g`$ with $`\widehat g`$ supported in $`[-1/2,1/2]`$ from §2 of the character note. For $`\theta\in\mathbb R`$, use the probability law
```math
d\nu_\theta(\chi)=
       \prod_{p\le Y}F_H(\chi(p);p^{i\theta})\, d\nu_{\rm even}(\chi),
```
where $`\nu_{\rm even}`$ is uniform on even characters modulo $`q`$. The normalization holds separately for every $`\theta`$, by rational orthogonality as there. Define
```math
\begin{split}
   f_q(z)&=\int_{\mathbb R}g(u)
        \int\frac{L(E,\bar\chi,1+i(z+u/L))}{\Omega_E}
                                         \,d\nu_0(\chi)\,du,\\
   h_q(z)&=\int_{\mathbb R}g(u)
        \int\frac{L(E,\bar\chi,1)}{\Omega_E}
                                   \,d\nu_{z+u/L}(\chi)\,du .
 \end{split}                                                       \tag{5}
```
Here $`h_q(z)`$ is a function, distinct from the point count denoted $`h_q`$ in the other notes. For the trivial character use the $`L`$-function with the $`q`$-factor removed. Uniformly in all real $`z`$,
```math
f_q(z),\ h_q(z)
           =\frac1{\Omega_E}\int_{\mathbb R} g(u)
                         L(E,1+i(z+u/L))\,du+O_{E,g}(e^{-L}).      \tag{6}
```
For $`h_q(z)`$ this is (4) of the character note with no output monomial and with $`t`$ there replaced by $`z`$. Its proof uses only modulus-one phases until the Taylor estimate. In particular only central Dirichlet values occur, and the trivial value vanishes.

For $`f_q(z)`$, move the $`u`$ line down by $`iL`$, where the Dirichlet series converges absolutely. This is valid for each fixed $`q,z`$ by the entire continuation and polynomial vertical bounds of the twists, and rapid decay of $`g`$ on each fixed horizontal strip. Moving back term by term inserts $`\widehat g(\log n/L)`$. The result has only $`n\le e^{L/2}`$. Now $`\int\bar\chi(n)d\nu_0`$ is exactly $`\prod_{p\mid n}(1-v_p(n)/(H+1))`$, since (as in §2 of the character note) the only small rational congruence is equality. Replacing this factor by one costs at most
```math
O_E\left(\frac{L}{H+1}\sum_{n\le e^{L/2}}
                     \mathrm d(n)n^{-1/2}\right)=O_E(e^{-L}).
```
The reverse smoothing identity gives (6). In particular the shift in the first line of (5) and the shift in the prime phases in the second line give the same answer to this accuracy.

## 3. The quotient and its normalization

Uniformly over the choices (2),
```math
\boxed{\displaystyle
       \frac{\mathfrak A f_q}{r!(it)^r},\
       \frac{\mathfrak A h_q}{r!(it)^r}
               =\frac{C_E}{\Omega_E R_E}+O_{E,g}(t).}              \tag{7}
```
To verify this, Taylor expand the right side of (6) at the central point. For $`|u|\le Lt`$ the error after degree $`r`$ is $`O_{E,r}(t^{r+1})`$ since $`|z_{\sigma,A}|\ll_E t`$. On the complement rapid decay and polynomial vertical growth bound the tail, including the Taylor polynomial, by arbitrarily high powers of $`t`$. By (4) the degree $`r`$ term contributes $`C_E i^r r!\det S/\Omega_E`$, with the same result for every $`u`$. Apply (3). In fact this proof of (7) only uses the lower-order vanishing for the convention concerning the trivial character in $`h_q(z)`$.

The factor $`r!`$ in (7) is essential. One occurs in $`C_E=L^{(r)}(E,1)/r!`$ by Taylor expansion and another in the finite difference of $`z^r`$. For instance in rank two the difference on the quadratic monomial is exactly $`2(S_{11}S_{22}-S_{12}S_{21})`$.

For the $`f_q`$ expression the same proof gives the more explicit finite sum
```math
\mathfrak A f_q=\frac1{\Omega_E}
      \sum_{n\le e^{L/2}}\frac{a_n}n\,\widehat g(\log n/L)
       \prod_{p\mid n}\left(1-\frac{v_p(n)}{H+1}\right)
                   \det\left(n^{-iS_{aj}}-1\right)_{a,j=1}^r .     \tag{8}
```
Indeed the inner alternating sum for $`n^{-iz}`$ is just the determinant by row expansion. The entries before subtracting 1 are values of the global characters on finite ideles in the indicated tori. This calculation avoids an absolute estimate for the unsmoothed sum at the center.

With Sha finite, strong BSD would follow from proving that the second average of (7) tends to $`\#\mathrm{Ш}(E)\prod_p c_p(E)/d^2`$, $`d=\#E(\mathbb Q)_{\rm tors}`$. The angular congruences force the inverse real height matrix, so it would be circular to use its determinant and strong BSD to identify this limit. In particular the real parameters are part of the global character condition even in the central-value version.
