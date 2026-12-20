# Independent and synchronized spectral means at the incidence boundary

Use the good odd primes, the angular coordinates of [`incidence-four.md`](incidence-four.md) (F) and the diagonal series of [`incidence-diagonal.md`](incidence-diagonal.md) (D). Retain the scalar polynomial $`F(x)=1-\lambda a_p x+\lambda x^2`$ of D where $`\lambda=1/p`$. Write
```math
t=p^{-u},\qquad q=t^2,\qquad r=-\log q,\qquad u>0 .
```
On $`|z|=|w|=1`$ use $`A=z^2,\ B=w^2,\ C=t/(zw)`$. Write $`H^*(z,w)`$ for the angular weight with pencil normalization, $`f^*(z,w)`$ for its double angular mean and $`c_p(q)`$ for the tie scalar. Clear the two radial factors and divide by the tie scalar as follows,
```math
K_p(z,w)=\frac{(1-\lambda z^2)(1-\lambda w^2)}{c_p(q)}H^*(z,w),
  \qquad k_p(z,w)=\mathbb E_{\rm ang} K_p(z,w).
```
The letters $`K_p,k_p`$ in this note always denote these normalized weights. Integrals over unit circles use probability Haar measure.

**Results.** For a finite set $`S`$ containing 2 and the bad primes put
```math
\kappa=\prod_{p\in S}(1-p^{-1}),\qquad
    k_u(v,w)=\prod_{p\notin S} k_p(p^{iv},p^{-iw}) .
```
Use the mean over $`[-T,T]`$ as $`T\to\infty`$ in each free variable. Then
```math
\boxed{\displaystyle
    M(u)=\operatorname{mean}_{v,w} k_u(v,w)
       \ \sim\ \frac{e^{-2\gamma_{\rm E}}}{\kappa^2\log^2(1/u)}
                                  \qquad(u\downarrow0),}           \tag{1}
```
where $`\gamma_{\rm E}`$ is Euler's constant. In contrast, $`\operatorname{mean}_v k_u(v,v)`$ grows faster than every inverse power of $`u`$. These conclusions concern all primes in the product.

At any fixed finite set of good primes, normalized Fourier probes of the independent mean converge to the condition of equal valuation parity in the two spectral variables. The corresponding angular density is explicit. At large primes it gives incidence probability $`2/p+O(p^{-3/2})`$, leading to an infinite product probability singular with respect to the original product of projective probability measures.

## 1. Local means

Define the symmetric Laurent function and the positive coefficients
```math
\mathcal W(z)=\prod_{j\ge1}
       \frac{(1-\lambda q^j)^2}
            {(1-\lambda q^j z^2)(1-\lambda q^j z^{-2})},
 \qquad A_n=(\lambda t)^n D_n,
```
where $`D_n,P_n`$ are from (D2). Put
```math
e_n(k)=[z^k]P_n(z)\mathcal W(z),\qquad
   b_n=[z^0]\frac{P_n(z)\mathcal W(z)}{1-\lambda z^2}
                        =\sum_{j\ge0}\lambda^j e_n(2j).
```
The last equality uses symmetry. The odd $`n`$ give zero in $`b_n`$. Equations (D3)–(D4) give
```math
\begin{split}
   k_p(z,w)&=
     \frac{\sum_{n\ge0} A_n P_n(z)\mathcal W(z) P_n(w)\mathcal W(w)}
          {\sum_{n\ge0} A_n b_n^2},\\
   m_p(q)&=\int k_p(z,w)\,dz\,dw
           =\frac{\sum_{n\ge0}A_n e_n(0)^2}{\sum_{n\ge0}A_n b_n^2},\\
   \ell_p(q)&=\int k_p(z,\bar z)\,dz
           =\frac{\sum_{n\ge0}A_n \sum_{k\in\mathbb Z} e_n(k)^2}
                  {\sum_{n\ge0}A_n b_n^2}.                         \tag{2}
 \end{split}
```
Here and below $`dz,dw`$ inside circle means denote the indicated Haar measures.

These kernels have nonnegative Laurent coefficients. At fixed $`u>0`$, the sum of absolute coefficients of $`k_p-1`$ is $`O(\lambda t)`$ for all sufficiently large primes. Indeed take $`q\le1/2`$, where (D2) gives $`D_n=O(1)`$ and $`P_n(1)=O(n+1)`$ uniformly. The coefficients of $`\mathcal W`$ sum to one, and its constant coefficient differs from one by $`O(\lambda q)`$ since the contribution from selecting all initial terms is $`(\lambda q;q)_\infty^2`$. Thus $`b_0=1+O(\lambda q)`$, and $`b_n\le P_n(1)`$ by nonnegativity and the coefficient bound for $`1/(1-\lambda z^2)`$. This proves the estimate. In particular the product for $`k_u`$ converges in absolute Fourier norm. Averaging selects the coefficient of frequency zero. By unique factorization,
```math
M(u)=\prod_{p\notin S}m_p(p^{-2u}),\qquad
        \operatorname{mean}_v k_u(v,v)=\prod_{p\notin S}\ell_p(p^{-2u}).
                                                                    \tag{3}
```

## 2. The central coefficients

For $`q\ge\lambda`$, the coefficients of $`P_n`$ are symmetric and unimodal on their parity class. Indeed $`h_j/h_{j-1}=(1-\lambda q^{j-1})/(1-q^j)`$ in (D2) is decreasing in $`j`$ in the weak sense. The coefficients of each factor of $`\mathcal W`$ on the even indices are positive multiples of a two-sided geometric progression. Convolution preserves symmetry and unimodality on the appropriate lattice, by writing each symmetric unimodal array as a positive sum of indicators of centered intervals and convolving pairs of intervals. Thus $`e_{2m}(0)`$ is the largest coefficient for that row. In particular
```math
(1-\lambda)^2\le m_p(q)\le1 .                 \tag{4}
```

A useful uniform improvement uses
```math
\sigma=\frac{\lambda q}{1-q}.
```
The logarithm series for $`\mathcal W`$ has the expansion
```math
\log\mathcal W(z)=\sum_{h\ge1}\frac{\lambda^h q^h}{h(1-q^h)}
                            (z^{2h}+z^{-2h}-2).
```
The exponential of the sum over $`h\ge2`$ has nonnegative Laurent coefficients. The coefficients $`d_j`$ at $`z^{2j}`$ of the exponential for $`h=1`$ satisfy
```math
d_{j-1}+d_{j+1}\ \ge\ (2-1/\sigma)d_j.          \tag{5}
```
To verify this take $`j\ge0`$ by symmetry and use
$`e^{2\sigma}d_j=\sum_{k\ge0}\sigma^{2k+j}/(k!(k+j)!)`$.
Give $`k`$ the probability proportional to this summand and write $`\mu`$ for its mean. The left side of (5) divided by $`d_j`$ is $`(2\mu+j)/\sigma`$ by differentiating $`e^{2\sigma}d_j`$. Also
```math
\mathbb E[k(k+j)]=\sigma^2,\qquad
 \mathbb E[k(k-1)]=\sigma^2\mathbb E\frac{k}{k+j+1}
         \le \sigma^2\mu\,\mathbb E\frac1{k+j+1}=\mu^2 .
```
These identities are index shifts. The inequality is the nonpositive covariance of an increasing and a decreasing function. It follows that $`\sigma^2\le\mu^2+(j+1)\mu`$, giving $`2\mu+j\ge2\sigma-1`$.

Convolve (5) with the other factors and the polynomial. For an even row let $`a_j=e_{2m}(2j)`$. Then
$`a_{j+1}-2a_j+a_{j-1}\ge-a_j/\sigma\ge-a_0/\sigma`$.
Symmetry and summation of first differences give
```math
a_0\left(1-\frac{j^2}{2\sigma}\right)
                             \le a_j\le a_0 .                       \tag{6}
```
Consequently
```math
\frac{a_0}{1-\lambda}
       \left(1-\frac{\lambda(1+\lambda)}
                         {2(1-\lambda)^2\sigma}\right)
                \le b_{2m}\le\frac{a_0}{1-\lambda}.
```
Since $`\lambda/\sigma=(1-q)/q`$, this yields, uniformly in all good odd primes as $`q\uparrow1`$,
```math
m_p(q)=(1-\lambda)^2(1+O(1-q)).                   \tag{7}
```

For the synchronized mean, Cauchy–Schwarz in the sum defining $`b_n`$ gives $`\ell_p\ge1-\lambda^2`$ for every $`q`$. For $`q\ge\lambda`$ and $`\sigma\ge1`$, summing the squares in (6) for $`|j|\le\sqrt\sigma`$ gives $`\ell_p\gg\sqrt\sigma`$ by (4). Any fixed prime outside $`S`$ therefore contributes at least a constant times $`u^{-1/2}`$ for small $`u`$. The product of the bounds $`1-\lambda^2`$ is positive. Taking arbitrarily many fixed primes in (3) proves the claimed superpolynomial growth.

## 3. The prime product for the independent mean

Let $`u\downarrow0`$, put $`L=\log(1/u)`$, and split at $`X=1/(uL^2)`$ and $`Y=1/u`$. Here $`q=p^{-2u}\ge\lambda`$. At $`p\le X`$, apply (7). The logarithmic errors sum to $`O(uX\log X)=o(1)`$, even using all integers in the sum. On $`X<p\le Y`$, (4) and Mertens' product formula show that the product tends to one since $`\log X/\log Y\to1`$.

For $`p>Y`$, $`\delta=\lambda/(1-q)`$ is uniformly $`O(1/L)`$. Indeed $`1/(1-e^{-r})\le1+1/r`$. We claim $`1-m_p(q)=O(\lambda\delta)`$. To see this, $`e_0(0)\ge(\lambda q;q)_\infty^2\ge1-2\sigma`$, so
$`0\le b_0-e_0(0)\le 2\lambda\sigma`$ by the coefficient sum of $`\mathcal W`$. For positive even rows we have $`b_n-e_n(0)\le \lambda b_n`$ by unimodality. By the bound for $`P_n(1)`$ and $`D_n`$ in §5 of D,
```math
\sum_{n\ge2} A_n b_n^2
      \le\sum_{n\ge2}\frac{(4K\lambda t)^n}{(q;q)_n}
      \le\sum_{n\ge2}(4K\delta)^n=O(\delta^2)
```
for sufficiently small $`u`$. Since the denominator in (2) is bounded below, the claim follows. The tail logarithmic error is therefore bounded by a constant times
```math
\sum_{m>Y}\frac1{m^2}\left(1+\frac1{u\log Y}\right)
                                  =o(1).
```
Finally, Mertens' product formula gives
$`\prod_{p\le X,\ p\notin S}(1-p^{-1})^2 \sim e^{-2\gamma_{\rm E}}/(\kappa^2 L^2)`$, proving (1).
In particular removing an additional good prime $`p`$ multiplies the leading constant by $`(1-1/p)^{-2}`$.

## 4. The fixed-prime Fourier law

For fixed $`p`$, as $`q\uparrow1`$, the following limit holds for all fixed integers $`a,b`$,
```math
[z^a w^b]\frac{k_p(z,w)}{m_p(q)}
                   \ \longrightarrow\ {\bf1}_{a\equiv b\bmod 2}.  \tag{8}
```
The right hand side is the average of the two evaluations at $`(1,1)`$ and $`(-1,-1)`$ on the corresponding monomial. The claim here is convergence on trigonometric polynomials. We prove the angular version at the same time.

Take $`x_*>0`$ to be the unique maximizer in (D14)–(D16) and write
```math
X_*=e^{-x_*/2},\qquad
 U_*=\sqrt{(1-X_*^2)(1-\lambda^2 X_*^2)},\qquad
 \beta_*=\frac{X_*^{-1}+\lambda X_*}{1+\lambda},
```
```math
g_*=\frac{(1-X_*)(1-\lambda X_*)}{U_*},\qquad
       v_*=\frac{U_*}{1+\lambda X_*^2}.
```
With $`\kappa_p=\omega-2/(1+\lambda)`$ as in F, the full angular limit is
```math
\boxed{\begin{split}
   [z^a w^b]\frac{K_p(z,w)}{m_p(q)}
       &\ \longrightarrow\ {\bf1}_{a\equiv b\bmod2}\,\mathcal P_p,\\
   \mathcal P_p
       &=1+\frac{g_*^2}{\omega}
         \left(W_1-\omega+
          \frac{U_v(1,1)+U_w(1,1)-2\kappa_p}{\beta_*}\right).
 \end{split}}                                                       \tag{9}
```
This is convergence in angular $`L^2`$ for the projective probability measures. The angular functions $`W_C,U_v(B,C),U_w(A,C)`$ are those in (F1)–(F4). Their endpoint evaluations in (9) exist in $`L^2`$ by the convergence of the projections in (F4).

### Localization of the polynomial degree

Write $`B_p=\sum_{n\ge0}A_n e_n(0)^2`$. The exponential estimates of §6 of D give
```math
r\log B_p\longrightarrow \max_{x\ge0}G(x),          \tag{10}
```
where $`G`$ is from (D14). Indeed $`B_p=m_p(q)(\lambda q;q)_\infty^4 S_p`$, with $`S_p=c_p/L(q)`$ from D. Use (7) and $`r\log(\lambda q;q)_\infty\to-\operatorname{Li}_2(\lambda)`$ to cancel the extra $`4\operatorname{Li}_2(\lambda)`$ in (D15). For $`rn`$ in a bounded interval, including odd degrees,
```math
r\log(A_n P_n(1)^2)=G(rn)+o(1)
```
uniformly, by the same Riemann sums and the bound of $`P_n(1)`$ between its largest coefficient and $`n+1`$ times that coefficient. The geometric tail estimate of (D15) applies with $`P_n(1)`$ in place of $`J_n`$. Consequently the sum of $`A_n P_n(1)^2/B_p`$ over $`|rn-x_*|\ge\epsilon`$ tends to zero exponentially for each $`\epsilon>0`$. A fixed polynomial loss in $`n,1/r`$ is harmless.

For the other components of (D3) put
```math
G_n(z)=-H_n(z)/\sqrt{\beta_n^2-1},\qquad
       v_n=\sqrt{\beta_n^2-1}/\beta_n,\qquad
       l_n(k)=[z^k]G_n(z)\mathcal W(z) \quad(n\ge1).
```
The polynomial $`G_n(z)`$ is distinct from the function $`G(x)`$ in (10). In (3) of [`incidence-lifted-form.md`](incidence-lifted-form.md) it is expressed as
```math
G_n(z)=
      \frac{1-\lambda}{\sqrt{(1-q^n)(1-\lambda^2q^n)}}
                 (z^{-1}-\lambda z)\widetilde P_{n-1}(z) ,
```
where $`\widetilde P`$ uses $`\lambda q`$ in place of $`\lambda`$. That identity holds at every good odd prime. For $`q\ge\lambda`$, $`h_j`$ increases with $`j`$ and $`\widetilde h_j\le h_j/(1-\lambda)`$. The absolute coefficients of both shifts $`z^{\pm1}\widetilde P_{n-1}`$ are thus bounded coefficientwise by $`(1-\lambda)^{-2}P_n`$. It follows that
```math
|l_n(k)|\le O_p((1-q^n)^{-1/2})\, e_n(k) .                   \tag{11}
```
In particular the same localization applies to products of any two of these coefficients or $`e_n(k)`$.

### Pairing consecutive degrees

Let $`n=2m,\ rn\to x_*`$ and define $`R_*=(1-\lambda X_*)/(1-X_*)`$. For fixed $`k\equiv j\bmod2`$, $`j=0,1`$, one has
```math
\frac{e_{n+j}(k)}{e_n(0)}\ \longrightarrow R_*^j,\qquad
 \frac{l_{n+j}(k)}{e_n(0)}\ \longrightarrow g_* R_*^j .            \tag{12}
```
To prove this, put $`w_d=[z^{2d}]\mathcal W(z)`$. The reference sum is
```math
e_n(0)=\sum_{i=0}^n h_i h_{n-i} w_{i-m}
                         \ge h_m^2 w_0 .
```
Here $`w_d\le w_0`$ by unimodality. Only indices with $`ri\to x_*/2`$ contribute to the limiting ratios. More precisely, for any fixed positive distance from $`x_*/2`$ the complementary terms are exponentially small relative to $`h_m^2 w_0`$. Indeed $`r\log h_i=H(ri)+o(1)`$ uniformly on bounded intervals, with $`H`$ of §6 in D strictly concave by its integrand. This assertion holds also after fixed shifts of the two indices, including the finitely many unmatched endpoint terms. Aligning the $`w`$ subscripts in the sum for $`e_{n+j}(k)`$ shifts $`i,n-i`$ by fixed integers of sum $`j`$. Each one-step increase in a central index has limiting ratio $`R_*`$. This proves the first limit, by first restricting to a fixed small neighborhood of $`x_*/2`$ and then shrinking it. For $`l_{n+j}`$ the shifts have sum $`j-1`$ and each $`\widetilde h_i/h_i`$ contributes $`(1-\lambda X_*)/(1-\lambda)`$ in the limit. The additional multiplier relative to the first limit is therefore
```math
\frac{(1-\lambda)^2}{U_*}
          \left(\frac{1-\lambda X_*}{1-\lambda}\right)^2
                                   R_*^{-1}=g_* .
```

By (D2) and the critical point equation preceding (D16),
```math
\frac{A_{n+1}}{A_n}R_*^2\longrightarrow
      \lambda\frac{(1-X_*^2)F(X_*^2)}
                     {(1-\lambda^2 X_*^2)F(\lambda X_*^2)} R_*^2
                    =1.                                           \tag{13}
```
Thus for two even indices the term $`A_n e_n(0)^2`$ supplies the reference mass, while for two odd indices the $`n+1`$ term has the same limiting ratio by (12)–(13). Mixed parity gives zero exactly. Summing the ratios against the even reference masses divided by $`B_p`$ proves (8). This passage follows also by contradiction from the sequential limits (12)–(13) near the unique maximizer, with the exponentially small complement from (10).

### Angular projections

For the first coordinate of (D3) the limiting multiple for matching parity is one. Multiplying the other coordinates by the same clearing and dividing factors as in (9) gives limiting multiples $`g_* v_*/\omega,\ g_* v_*/\omega,\ g_*^2/\omega`$ by (11)–(13). The ratio $`v_*/g_*=1+1/\beta_*`$ is immediate. For a fixed depth projection the other factors in (F4) are polynomials in $`A,B,C`$. Each monomial $`A^i B^j C^k=t^k z^{2i-k}w^{2j-k}`$ shifts the two Fourier indices by integers of the same parity. It therefore contributes its value at $`A=B=C=1`$ to the limiting multiple. Substitution into (F5) gives (9) on all fixed projections.

For convergence in angular norm, the coefficients from the four scalar entries after the stated clearing and normalization are uniformly bounded in both Fourier indices as $`q\uparrow1`$. Near the maximizer use (11) and the largest coefficients $`e_{2m}(0),e_{2m+1}(1)`$ in the two parities, bounded in the required sum by (12)–(13). Outside a neighborhood use (10). By (F3)–(F4) a projection at $`M=\max(r_1,r_2)>0`$ then has angular norm at most
```math
O_p\big((1+M)\lambda^{M-1}p^{M/2}\big)
```
using the absolute coefficient sum of the projection polynomial and the bound for $`\|J_{r_1r_2}\|_2`$ in §5 of F. This estimate is summable over all depth pairs. The limit in (9) follows.

For instance one may replace finitely many factors of $`k_u(v,w)`$ by the corresponding $`K_p(p^{iv},p^{-iw})`$ tested on fixed angular functions. At these primes a Fourier probe with integer exponents $`a_p',b_p'`$ selects a local coefficient by multiplying by $`p^{-ia_p'v+ib_p'w}`$ before averaging. The normalized independent mean, divided by $`M(u)`$, then tends to the product of the corresponding angular integrals in (9) times the equal-parity indicators. The extraction holds by unique factorization as in (3), using absolute Fourier convergence for the finitely many angular factors by (F4) and (D3). For the angular constant and rational frequencies supported outside $`S`$, the limiting indicator says exactly that the quotient of the two positive rationals is a square.

### Numerical checks

The companion file [`incidence-mean-check.py`](../checks/incidence-mean-check.py) uses floating point sums to check the local omitted-prime multiplier $`1/m_p`$, the odd probe $`[zw]k_p/m_p`$, and the two scalar components after multiplication by $`\omega`$ with limits $`v_*g_*,g_*^2`$. At $`r=0.004`$ it gave the following omitted-prime multipliers. The two degree cutoffs $`7/r,9/r`$ agreed to absolute error below $`10^{-9}`$ for each of the four computed quantities. The checks are diagnostics for the asymptotic proof.

| $`p`$ | $`n_p`$ | $`1/m_p`$ at $`r=0.004`$ | Limit $`(1-1/p)^{-2}`$ |
|---:|---:|---:|---:|
| 3 | 1 | 2.2422455 | 2.2500000 |
| 3 | 7 | 2.2438802 | 2.2500000 |
| 5 | 8 | 1.5593212 | 1.5625000 |
| 13 | 11 | 1.1716218 | 1.1736111 |

## 5. The limiting angular law

Write $`D=v_p(F_{\rm curve}(v,w))`$ for the valuation of the actual incidence equation on primitive representatives, and $`I_p=\mathbf1_{D\ge1}`$. The reference measure is projective probability in each variable. The angular mean of $`\mathcal P_p`$ is one by (F4). For all sufficiently large $`p`$, $`\mathcal P_p`$ is nonnegative almost everywhere.

For the sign, (F1) and the lattice count (8) in [`incidence-recursion.md`](incidence-recursion.md) give
```math
W_1=(p-1)D,\qquad
           U_v(1,1),U_w(1,1)\ge-\gamma((1-\lambda)(D+1)+2).
```
In fact $`(1-\lambda)G_Q(1,1)\ge D+1`$ from the terms with second index zero in that lattice count. Evaluation is legitimate almost everywhere. When $`D`$ is finite, $`N_{k,l}`$ in that formula vanishes for $`k>l+D`$ by the required congruence to the given direction. The bound $`N_{k,l}\le 2p^{\lfloor k/2\rfloor}`$ for $`k>0`$ from the primitive quadratic root estimate gives convergence at $`1,1`$. Taking real arguments increasing to one identifies these pointwise values with the $`L^2`$ limits from (F4).

The critical equation also gives
```math
g_*^2=\lambda
     \left(\frac{1-\lambda X_*}{1+\lambda X_*}\right)^2
                    \frac{F(X_*^2)}{F(\lambda X_*^2)}
              =\lambda(1+O(\sqrt\lambda)).
```
Since $`\omega=1+O(\sqrt\lambda)`$, $`\beta_*\ge1`$ and $`\kappa_p`$ is bounded, (9) gives $`\mathcal P_p\ge1-O(\lambda)`$ for large $`p`$. Indeed the coefficient of $`D`$ in the lower bound for the parenthesis is at least $`p-3`$.

The probability of incidence under this density is
```math
\begin{split}
   \mathbb E[I_p\mathcal P_p]
   &=\lambda\omega+g_*^2(1-\lambda\omega)
       +\frac{\lambda g_*^2}{\omega\beta_*}
                        \big(\|J_{10}\|_2^2+\|J_{01}\|_2^2\big)\\
   &=\frac2p+O(p^{-3/2}).                                          \tag{14}
 \end{split}
```
Indeed $`\mathbb E I_p=\lambda\omega,\ I_p W_1=W_1`$. In $`U_v-\kappa_p`$ only the $`(1,0)`$ projection can pair with $`I_p`$, and that projection is $`J_{10}`$, while the corresponding projection of $`I_p`$ is $`\lambda J_{10}`$. The other map gives the transpose. Both norms are bounded because the residue field fiber has at most two roots. This proves (14).

Consider the probability product over the sufficiently large good primes of the densities $`\mathcal P_p`$ against the reference probability measures. Its finite marginals are the constant Fourier probes in (9). It is singular with respect to the reference product. Indeed up to $`y`$ the count $`\sum_{p\le y} I_p`$ has mean $`\log\log y+O(1)`$ under reference probability and $`2\log\log y+O(1)`$ under the new product, by Mertens' formula. In either case the variance is $`O(\log\log y)`$ by independence. Along $`y_j=\exp(\exp(j^2))`$, Chebyshev's inequality and summability give almost sure limits one and two respectively for the count divided by $`j^2`$. The corresponding full-measure sets are disjoint.

The results identify independent spectral averages and fixed Fourier probes. The infinite product measure describes their limiting finite marginals. No interchange with a sum over rational directions or continuation to arithmetic residues follows. In particular the angular probabilities at a fixed incidence prime depend on the local curve, whereas the leading constant in (1) depends on the omitted set alone. An independent relation to the global torsor volume in [`incidence-tower.md`](incidence-tower.md) is still required.
