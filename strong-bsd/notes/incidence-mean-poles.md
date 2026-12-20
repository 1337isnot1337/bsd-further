# Which zeros survive the rational incidence means?

Use [`incidence-boundary.md`](incidence-boundary.md) (B), [`incidence-diagonal.md`](incidence-diagonal.md) (D) and [`incidence-rational-mean.md`](incidence-rational-mean.md) (R). Fix a rational pair of projective directions in $`\mathscr U(\mathbb Q)`$ of R. Thus it is off the curve and both fiber discriminants are nonzero. Write $`\lambda=1/p,\ q=t^2`$, and let $`L_p(q)`$ be $`L(q)`$ in (D2). With $`z,w`$ on the unit circles, put
```math
\begin{split}
   d_h(z,w)&=(1-\lambda z^2)^h(1-\lambda w^2)^h,\qquad h=0,1,\\
   B_{p,h}(q)&=\frac1{L_p(q)}[z^0 w^0]\,d_h(z,w) f^*(z,w),\\
   A_{p,h}(q)&=\frac1{L_p(q)}[z^0 w^0]\,d_h(z,w) H^*(z,w).
 \end{split}                                                       \tag{1}
```
Here $`f^*`$ is the angular mean and $`H^*`$ is evaluated at the fixed rational pair. In particular $`B_{p,0}=\Phi_p=c_p/L_p`$ is the scalar of B. The two numerators $`A_{p,h}`$ use the pencil normalization and remove only the explicit nonzero factor $`L_p`$. They involve no division by a constant-term mean.

**Conclusions.** Each of the four residual Euler products with factors in (1) has the whole imaginary axis as a natural boundary in $`u`$, where $`q=p^{-2u}`$. The assertion remains true with $`C_p`$ of D in place of $`L_p`$. The local zeros near the root in B split into four distinct simple zeros at every sufficiently large prime. In particular the unnormalized rational numerators are nonzero at the local zero of $`c_p`$ in this calculation. They have their own nearby zeros.

For the quotients the choice of normalization matters. Division of either $`A_{p,h}`$ by $`B_{p,0}`$ gives a genuine pole at the latter zero. The independent angular mean used in (R1) is $`A_{p,1}/B_{p,1}`$. Its extra mean normalization cancels the pole at $`B_{p,0}=0`$, but gives a different pole at $`B_{p,1}=0`$. Section 4 explains the scope of these assertions for infinite meromorphic quotients.

## 1. The four entries at the moving scale

Use
```math
q=e^{-\lambda/s},\quad t=e^{-\lambda/(2s)},\quad
 X=z+z^{-1},\quad Y=w+w^{-1},\quad H=X^2+Y^2+XY-4.
```
On compact subsets of $`\Re s>0`$, uniformly on the spectral circles, the four entries of (D3) satisfy
```math
\frac{1}{L_p(q)}
        \left(f^*,\frac{a^*}{\lambda},\frac{b^*}{\lambda},
                       \frac{c^*}{\lambda}\right)
      \ \longrightarrow\
         e^{sH}\left(1,z^{-1}Y,w^{-1}X,z^{-1}w^{-1}\right).        \tag{2}
```
This is uniform for all traces in the Hasse range. For the first entry use (B2) and the tail bound (B3) before taking constant terms. For the other entries use (3) of [`incidence-lifted-form.md`](incidence-lifted-form.md). With $`U(z)=z^{-1}-\lambda z`$ and $`\widetilde P_j`$ the polynomial of D with $`\lambda q`$ in place of $`\lambda`$, one has for $`n\ge1`$
```math
\begin{split}
  -H_n(z)/\beta_n
    &=\frac{(1-\lambda)U(z)\widetilde P_{n-1}(z)}{1+\lambda q^n},\\
  \frac{H_n(z)H_n(w)}{\beta_n^2-1}
    &=\frac{(1-\lambda)^2 U(z)U(w)
                     \widetilde P_{n-1}(z)\widetilde P_{n-1}(w)}
            {(1-q^n)(1-\lambda^2 q^n)}.
 \end{split}                                                       \tag{3}
```
The first identity follows directly from the Laurent coefficients and holds for complex parameters. The second follows from the first and the formula for $`\beta_n^2-1`$ in D.

For fixed $`n`$ the products in (D2) give
$`\lambda^{-n}D_n\to n!/s^n,\ \lambda^n P_n(z)\to s^n X^n/n!`$.
The corresponding polynomial limit holds for the tilded version as well. Inserting (3), the $`n`$-th terms for the three scaled entries before multiplication by $`1/(\mathcal D(z)\mathcal D(w))`$ converge to
```math
\frac{(sXY)^{n-1}}{(n-1)!}
                   (z^{-1}Y,w^{-1}X,z^{-1}w^{-1}),
```
using $`\omega\to1`$. For either line of (3), the $`n`$-th term of (D3) after division by $`\lambda L_p`$ is bounded on these compact sets by
```math
C\frac{(A\lambda)^{n-1}}{|(q;q)_{n-1}|}.
```
Indeed $`|D_n/(q;q)_n|\le C A_0^n`$, and both $`(q;q)_n P_n`$ and its tilded version cost at most $`(2(1+\lambda))^n`$ by the Gaussian binomial argument in B. For the last line of (3) the $`1-q^n`$ accounts for the change of degree in the denominator. Now $`\mathcal D(z)^{-1}\to e^{s(X^2-2)}`$, and (B3) gives summable domination. This proves (2).

## 2. First differences and separation

Write $`\langle\cdot\rangle=[z^0 w^0]`$ and put
```math
\Phi(s)=\langle e^{sH}\rangle,\qquad
         I(s)=\langle (X^2-2)e^{sH}\rangle,\qquad
         J(s)=\langle XY e^{sH}\rangle .
```
At all sufficiently large primes, the fixed directions are ordinary in §2 of R. Set
```math
k_p=\chi_1(p)+\chi_2(p)-1\in\{-3,-1,1\}
```
using the discriminant characters there. At $`q=e^{-\lambda/s}`$,
```math
\begin{split}
       B_{p,1}-B_{p,0}&=-\lambda I(s)+o(\lambda),\\
       A_{p,h}-B_{p,h}&=\tfrac14\lambda k_p J(s)+o(\lambda).
 \end{split}                                                       \tag{4}
```
The first equality follows from $`d_1-d_0=-\lambda(z^2+w^2)+\lambda^2 z^2w^2`$ by inversion and exchange symmetry. For the second, at ordinary primes the angular formula (F5) of [`incidence-four.md`](incidence-four.md) reads
```math
H^*-f^*=-\omega c^*
       +(\gamma R_1-\omega)(a^*-c^*)
       +(\gamma R_2-\omega)(b^*-c^*),
 \qquad R_i=1+\chi_i(p),\quad\gamma=1/(1+\lambda).
```
Use (2), noting that $`\langle z^{-1}Y e^{sH}\rangle=J/2`$ and
$`\langle z^{-1}w^{-1}e^{sH}\rangle=J/4`$ by inversion symmetry. The errors in (4) are locally uniform.

Let $`s_*`$ be the simple zero of $`\Phi`$ in
```math
|s-s_c|<10^{-4},\qquad s_c=0.24218+0.49880i
```
certified in B. On that entire closed disk the following quantities are nonzero,
```math
J(s)/4,\qquad -I(s)+k J(s)/4
                            \quad(k=-3,-1,0,1,3).                 \tag{5}
```
For an exact check put $`T_n`$ equal to the central trinomial coefficient from (B1), and $`d_n=T_{n+1}-T_n`$. The variables $`U=1+zw+(zw)^{-1}`$, $`V=1+z/w+w/z`$ satisfy $`H=UV-1,\ XY=U+V-2`$. They separate under constant terms, with $`\langle U^n\rangle=\langle V^n\rangle=T_n`$. By symmetry this gives
```math
e^s J(s)/4=\sum_{n\ge0}\frac{T_n d_n}{2}\frac{s^n}{n!},
   \qquad
   e^s(-I(s)+kJ(s)/4)
          =\sum_{n\ge0}\frac{d_n(kT_n-d_n)}{2}\frac{s^n}{n!}.     \tag{6}
```
The companion [`incidence-mean-poles-check.py`](../checks/incidence-mean-poles-check.py) evaluates the degree-24 Taylor polynomials of these six functions and the degree-24 Taylor polynomials of their derivatives at $`s_c`$ in rational arithmetic. Each value has modulus greater than $`3/20`$, and each derivative has modulus below 50. The exponential series coefficients before $`1/n!`$ are bounded by $`5\cdot9^n`$ since $`T_n\le3^n,\ |d_n|\le2\cdot3^n`$. The degree-24 tails of the values and derivatives on $`|s|\le0.56`$ are below $`10^{-5}`$ by a geometric bound, and the second derivatives are at most $`405e^{9\cdot0.56}<405\cdot160`$. Thus the error from the center partial values throughout the disk is below
```math
10^{-5}+51\cdot10^{-4}
                     +\tfrac12(405\cdot160)10^{-8}<1/100.
```
This proves (5).

All four functions in (1), composed with the scale $`q=e^{-\lambda/s}`$, converge locally uniformly to $`\Phi`$. Rouché's theorem therefore gives one simple zero of each in the disk for all large $`p`$. Denote the $`B_{p,0}`$ zero by $`s_p`$. Then
```math
\begin{split}
 s(B_{p,h})&=s_p+\lambda\frac{h I(s_*)}{\Phi'(s_*)}+o(\lambda),\\
 s(A_{p,h})&=s_p+\lambda
            \frac{h I(s_*)-k_p J(s_*)/4}{\Phi'(s_*)}+o(\lambda).
 \end{split}                                                       \tag{7}
```
Indeed all four zeros tend to $`s_*`$, and the divided difference of $`B_{p,0}`$ at $`s_p`$ and any of them tends to $`\Phi'(s_*)`$ by local uniform convergence of the derivatives. Apply (4). By (5) the four displacements are pairwise distinct for all sufficiently large $`p`$. The scalar zero thus persists in neither numerator in (1).

## 3. Holomorphic residual products

Each local function $`Z_p`$ among the four of (1) is holomorphic in $`|q|<1`$, with $`Z_p(0)=1`$. For the fixed rational pair this uses finite incidence valuation. At each prime the angular functions in (F5) are absolutely convergent on the spectral circles even up to $`|t|=1`$ by (R10), and the four scalar entries are holomorphic in $`t`$ in the disk by (D3). The sign change of $`t`$ is absorbed by $`z\mapsto-z`$ in the constant term. At zero the two radial geometric series have double constant term one with or without radial clearing.

On a fixed disk $`|q|\le\tau<1`$, for all sufficiently large primes,
```math
Z_p(q)=1+O_\tau(\lambda^2 |q|).          \tag{8}
```
For $`B_{p,h}`$, the $`n=0`$ term has this estimate by the two reciprocal products in (D2). Each nonconstant contribution to the one-variable constant term requires at least one positive and one negative spectral power, and therefore a factor $`\lambda^2 q`$. Odd degrees give zero. At even degrees $`n\ge2`$ use $`D_n=O_\tau(1)`$, $`P_n(z)=O_\tau(n+1)`$ on the circle and the factor $`(\lambda t)^n`$. For the rational pair use the ordinary-prime identity in §2. The three additional entries start at $`n=1`$, have the same parity restriction on the constant term and satisfy the same estimates by (3). This proves (8).

The products $`\prod_{p\notin S} Z_p(p^{-2u})`$ converge normally to holomorphic functions on $`\Re u>0`$, and are nonzero for sufficiently large positive $`u`$. Replacing $`L_p`$ in (1) by $`C_p`$ multiplies by the product of (D11), holomorphic and nonzero on the same half-plane by its $`O_\tau(\lambda^{3/2}|q|)`$ logarithm bound. The zeros from (7) cannot cancel inside any of these holomorphic products. More explicitly, at a prime with root $`\sigma_p=s(Z_p)`$, all points
```math
u_{p,j}=\frac{1}{2p\log p\,\sigma_p}
                               +\frac{\pi i j}{\log p},
                               \qquad j\in\mathbb Z                 \tag{9}
```
are zeros. On every fixed nonempty bounded open interval of imaginary parts, the number per sufficiently large prime is bounded below by a positive constant times $`\log p`$, and their real parts are comparable to $`1/(p\log p)`$. The sum of their real parts counted with multiplicity diverges by $`\sum 1/p=\infty`$. At any coincidence the local orders add, since (8) makes the tail nonzero on compact subdisks of the half-plane. The zeros accumulate at every point of the imaginary axis. Nonzero meromorphic functions cannot have such an accumulation in their domain, giving the asserted natural boundaries.

## 4. Quotients

For every fixed sufficiently large prime the local displacements in (7) imply that $`A_{p,0}/B_{p,0}`$ and $`A_{p,1}/B_{p,0}`$ have simple poles at the $`B_{p,0}`$ zeros in (9). At these points $`A_{p,1}/B_{p,1}`$ is regular and nonzero, and it has a simple pole at the $`B_{p,1}`$ zeros instead.

In each corresponding quotient of the two Euler products, every fixed sufficiently large prime contributes genuine poles at all but finitely many translates in its indicated progression (9). To see this fix the positive real part of that progression. Only finitely many primes can have numerator zeros on the line by (8). For any such prime $`\ell\ne p`$ the numerator has only finitely many zeros on the compact circle of radius $`\ell^{-2\Re u}`$ in its local argument. Each such zero can match at most one translate, since $`\log\ell/\log p`$ is irrational by unique factorization. There is no cancellation at $`p`$ by (7).

This last argument takes the prime fixed. It gives no bound on how many translates with bounded imaginary parts can be cancelled as $`p`$ varies. The full natural-boundary assertion in §3 concerns the holomorphic residual products separately. It does not establish a natural boundary for their meromorphic quotients, nor does it rule out cancellation by factors outside those products in an arithmetic residue.
