# A positive diagonal expansion for the incidence weight

Use a smooth bidegree $`(2,2)`$ model with finite projections at a good odd prime $`p`$. The two projections may have rational ramification. Write
```math
\lambda=p^{-1},\quad \gamma=(1+\lambda)^{-1},\quad
 a_p=p+1-n_p,\quad \omega=\lambda n_p\gamma^2,\qquad
 F(s)=1-\lambda a_p s+\lambda s^2 .
```
Here $`n_p`$ is the local point count, and $`F`$ in this note denotes the displayed scalar polynomial. By the Hasse bound it is a product $`(1-\rho s)(1-\bar\rho s)`$ with $`|\rho|=\sqrt\lambda`$.

We use the angular reduction (5)–(7) and the weak residue normalization (12) of [`incidence-four.md`](incidence-four.md), denoted by (F5)–(F7) and (F12). Put
```math
A=z^2,\quad B=w^2,\quad C=t/(zw),\quad q=t^2=ABC^2,
                        \qquad 0<|t|<1.
```
Let $`c_p(q)`$ denote the scalar from the zero-mean tie normalization to the simultaneous pencil normalization, as in (F15).

**Results.** The first entry of the pencil-normalized four-vector has a diagonal expansion in continuous $`q`$-ultraspherical polynomials. Its tie scalar is strictly positive for every real $`0<q<1`$. This includes the prime in [`incidence-zero.md`](incidence-zero.md), whose certified zeros are nonreal. All four entries are obtained by convergent series without inverting an infinite matrix or dividing by $`c_p`$.

For the comparison product $`C_p`$ of [`incidence-verification.md`](incidence-verification.md), the residual Euler product satisfies
```math
\lim_{u\downarrow0}2u\log\prod_{p\notin S}
                  \frac{c_p(p^{-2u})}{C_p(p^{-2u})}
             =\sum_{p\notin S}\frac{\mathcal A_p}{\log p}
               \quad\text{with}\quad 0<\mathcal A_p\ll p^{-1}.      \tag{1}
```
Here $`S`$ contains $`2`$ and the bad primes. The sum converges, and §6 gives its terms by elementary integrals and a cubic. This is a leading logarithmic asymptotic for a common normalization. Its relation to the missing global comparison is addressed in §7.

## 1. The formula

Write $`(s;q)_n=\prod_{j=0}^{n-1}(1-sq^j)`$ with the usual infinite version, and use a list for a product over its entries. Define
```math
\begin{split}
  h_j&=\frac{(\lambda;q)_j}{(q;q)_j},\qquad
  P_n(z)=\sum_{j=0}^n h_j h_{n-j}z^{n-2j},\\
  \mathcal D(z)&=(\lambda z^2,\lambda q/z^2;q)_\infty,\\
  Q_n(z)&=P_n(z/t),\qquad s_n=t^n,\qquad
  \beta_n=\frac{s_n^{-1}+\lambda s_n}{1+\lambda},\qquad
  H_n=Q_n-\beta_n P_n,\\
  D_n&=\frac{(q;q)_n}{(\lambda^2;q)_n}
      \frac{1-\lambda^2 q^{2n}}{1-\lambda^2}
      \prod_{j=0}^{n-1}\frac{F(q^j)}{F(\lambda q^{j+1})},\\
  L(q)&=\prod_{j\ge1}
       \frac{(1-\lambda^2 q^j)(1-q^j) F(\lambda q^j)}
            {(1-\lambda q^j)^2(1+q^j)(1+\lambda q^j)F(q^j)} .
 \end{split}                                                        \tag{2}
```
All denominators depending on $`q`$ alone are nonzero throughout the disk, and $`D_0=L(0)=1`$.

Use the following vector coefficients, with the first entry indexing the double angular mean,
```math
\begin{split}
 G_0&=(1,0,0,0)^{\mathsf T},\\
 G_n(z,w)&=\begin{pmatrix}
      P_n(z)P_n(w)\\
      -H_n(z)P_n(w)/(\omega\beta_n)\\
      -P_n(z)H_n(w)/(\omega\beta_n)\\
      H_n(z)H_n(w)/(\omega(\beta_n^2-1))
               \end{pmatrix}\quad(n\ge1).
 \end{split}
```
Then the pencil-normalized vector is
```math
\boxed{\displaystyle
       Y^*(z,w)=\frac{L(q)}{\mathcal D(z)\mathcal D(w)}
                      \sum_{n\ge0}(\lambda t)^n D_n G_n(z,w).}     \tag{3}
```
In particular
```math
\boxed{\displaystyle
  c_p(q)=L(q)\sum_{m\ge0}(\lambda^2 q)^m D_{2m} J_{2m}^2,\qquad
  J_n=[z^0]\frac{P_n(z)}{\mathcal D(z)}\quad (|z|=1).}              \tag{4}
```
Indeed the zero Laurent coefficient in both variables selects the ties, and $`J_n=0`$ at odd $`n`$. For real positive $`q`$, every factor in $`L(q)`$ and $`D_n`$ is positive. Every $`J_n`$ is real, and $`J_0\ge1`$ by the geometric series. Hence (4) gives $`c_p(q)>0`$. In fact the first entry in (3) has nonnegative spectral Laurent coefficients for $`t>0`$, since $`h_j>0`$ and both reciprocal products have nonnegative coefficients.

For convergence let $`M(z)=\max(|z|,|z|^{-1})`$. On compact subdisks of $`|t|<1`$, $`h_j,D_n`$ are uniformly bounded. This follows by convergence of the infinite products after separating the $`j=0`$ factors. Now $`P_n(z)`$ costs $`O((n+1)M(z)^n)`$, and $`Q_n(z)`$ costs at most an additional $`|t|^{-n}`$. The factors $`1/\beta_n`$ and $`1/(\beta_n^2-1)`$ respectively absorb one and two such losses for $`n\ge1`$, since
```math
\beta_n^2-1=\frac{(1-q^n)(1-\lambda^2 q^n)}
                              {(1+\lambda)^2 q^n}.
```
Consequently the numerator series converges normally wherever
```math
\lambda |t| M(z)M(w)<1.                     \tag{5}
```
The spectral torus is inside (5), with no zeros of either $`\mathcal D`$. The same holds near zero after setting $`t=Czw`$ in the three original variables. More precisely, in each entry $`s_n H_n`$ is a Laurent polynomial with coefficients regular in $`q`$, and the spectral exponents have parity $`n`$ between $`-n`$ and $`n`$. Multiplication by $`t^n`$ converts these terms to nonnegative powers of $`A,B,C`$. The reciprocal factors $`\mathcal D`$ also have regular expansions since $`q/z^2=BC^2`$ and $`q/w^2=AC^2`$. This proves regularity at the origin with leading vector $`(1,0,0,0)^{\mathsf T}`$.

## 2. The two end equations

The first end reflects $`z`$ to $`1/z`$. We have
```math
\frac{\mathcal D(z)}{\mathcal D(1/z)}
               =\frac{1-\lambda z^2}{1-\lambda/z^2}.
```
The first and third entries in (3) have the required multiplier by $`P_n(z)=P_n(1/z)`$. The other entries use
```math
\begin{split}
 (z^2-\lambda)P_n(z/t)+(\lambda z^2-1)P_n(tz)
        &=(s_n^{-1}+\lambda s_n)(z^2-1)P_n(z),\\
 (z^2-\lambda)H_n(z)&=(1-\lambda z^2)H_n(1/z).                    \tag{6}
 \end{split}
```
For the first identity compare the coefficient of $`z^{n+2-2j}`$. For $`1\le j\le n`$ it reduces to
```math
h_jh_{n-j}(1-q^j)(1-\lambda q^{n-j})
       =h_{j-1}h_{n-j+1}(1-\lambda q^{j-1})(1-q^{n+1-j}),
```
and the two endpoint coefficients agree immediately. The second identity follows by subtracting the $`\beta_n P_n`$ terms. Thus the other two entries have multiplier $`z^{-2}`$. Reflecting $`w`$ gives the transposed statement.

## 3. The divisor equation

Write $`\mathfrak d(z,w)=(t/w,t/z)`$. It exchanges the functions $`P_n,Q_n`$ between variables and preserves the product $`\mathcal D(z)\mathcal D(w)`$. We prove the equation first near $`|z|=|w|=\sqrt{|t|}`$, so both original and reflected series converge by (5).

Rescale the first coordinate of each $`G_n`$ by one and the other three by $`\omega`$, writing the result as $`Z_n`$. The change $`Z_n-Z_n\circ\mathfrak d`$ is the same in all four entries, namely
```math
P_n(z)P_n(w)-Q_n(z)Q_n(w).
```
For $`n\ge1`$ this follows by expanding $`H_n`$ and noting that $`P_n(z)Q_n(w),Q_n(z)P_n(w)`$ are invariant separately. It holds also for $`n=0`$.

In these coordinates the projection of (F7) averages the four entries with weights
```math
(e,b,b,d),\qquad e=\lambda\omega\gamma,\quad
  \nu=2\lambda\gamma^2,\quad b=\nu-e,\quad d=1-2\nu+e.
```
Indeed these are the products of the corresponding entries of $`u,v`$ there divided by $`1+\lambda`$. The projection outputs the weighted mean in every entry. Let $`K_n`$ be this mean for $`Z_n`$. All differences of entries already satisfy the divisor rule. The weighted mean must have multiplier $`(C-\lambda)/(1-\lambda C)`$. With
```math
T_n=K_n+\lambda K_n\circ\mathfrak d,\qquad
               a_n=(\lambda t)^n D_n ,
```
it therefore suffices to show
```math
zw\sum_{n\ge0}a_n T_n(z,w)
                 =t\sum_{n\ge0}a_n T_n(\mathfrak d(z,w)).          \tag{7}
```

### Multiplication by the spectral variable

Let $`V_n=(P_n,Q_n)^{\mathsf T}`$ and introduce
```math
\begin{split}
  U_n&=Q_n-s_nP_n,\qquad W_n=P_n-\lambda s_nQ_n,\qquad
                           W_{-1}=0,\\
  A_n&=(1,s_n^{-1})^{\mathsf T},\qquad
  B_n=(1,\lambda s_n)^{\mathsf T},\qquad
  d_n=1-\lambda s_n^2 .
 \end{split}
```
Then
```math
zV_n(z)=
       \frac{s_{n+1} A_n U_{n+1}(z)+ B_n W_{n-1}(z)}{d_n}.         \tag{8}
```
To verify this, put $`x=q^j,\ y=q^{n+1},\ h=\lambda/q`$ and compare coefficients of $`z^{n+1-2j}`$ divided by $`h_jh_{n+1-j}`$. The coefficient on the left is
$`(x-y)(1,s_n^{-1}x)^{\mathsf T}/(x-hy)`$. Subtracting the first term on the right gives
```math
\frac{(x-y)(1-x)}{(x-hy)(1-hy)}
                             (1,\lambda s_n)^{\mathsf T}.
```
This is the second term, using the ratios of consecutive $`h_j`$. The endpoint $`j=n+1`$ has zero on both sides and can be taken directly. The calculation at any exceptional coincidence of parameters follows by continuity.

### A two by two calculation

For $`n\ge1`$, write $`\tau=d/(\beta_n^2-1),\ \sigma=b/\beta_n+\beta_n\tau`$. Expanding the weighted mean yields
```math
\begin{split}
   T_n(z,w)&=V_n(z)^{\mathsf T}M_n V_n(w),\\
   M_n&=\begin{pmatrix}
        1+(1+\lambda)\tau&-(1+\lambda)\sigma\\
        -(1+\lambda)\sigma&\lambda+(1+\lambda)\tau
         \end{pmatrix}.
 \end{split}
```
The mixed product $`A_n^{\mathsf T} M_n B_n`$ vanishes because it equals
$`1+\lambda^2-(1+\lambda)^2(d+b)`$. Write $`x=q^n`$. The two diagonal products are
```math
\begin{split}
    I_n&=A_n^{\mathsf T} M_n A_n
         =\frac{\lambda(1-\lambda x) F(x)}
                 {x(1-\lambda^2x)(1+\lambda x)},\\
    J'_n&=B_n^{\mathsf T} M_n B_n
         =\frac{(1-\lambda x)F(\lambda x)}
                 {(1-x)(1+\lambda x)}.                            \tag{9}
 \end{split}
```
For example, the first expression before simplifying is
```math
1+\lambda/x-\frac{(1-\lambda)(1+\lambda)^2 d}{1-\lambda^2 x}
              -\frac{2(1+\lambda)^2 b}{1+\lambda x}.
```
Insert $`(1+\lambda)^2 b=2\lambda-\lambda^2 n_p/(1+\lambda)`$ and
$`(1+\lambda)^2 d=(1-\lambda)^2+\lambda^2 n_p/(1+\lambda)`$. Replacing $`x`$ by $`1/(\lambda^2 x)`$ in $`I_n`$ gives the second product.

For any one-variable function $`g`$ write $`g^{\otimes2}=g(z)g(w)`$. Equation (8) now gives
```math
\begin{split}
  zw T_n&=d_n^{-2}\big(s_{n+1}^2 I_n U_{n+1}^{\otimes2}
                                  +J'_n W_{n-1}^{\otimes2}\big),\\
  T_n\circ\mathfrak d
        &=d_n^{-2}\big(s_n^2 I_n W_n^{\otimes2}
                                  +J'_n U_n^{\otimes2}\big).       \tag{10}
 \end{split}
```
For the second row use
$`(Q_n,P_n)^{\mathsf T}=(s_n A_n W_n+B_n U_n)/d_n`$. At $`n=0`$, $`T_0=(1+\lambda)e`$ is constant. Both rows remain true with $`I_0=(1+\lambda)e`$, precisely the first formula in (9) at $`x=1`$, and $`J'_0=0`$.

Finally the product in (2) gives
```math
\frac{a_n}{a_{n-1}}
      =\frac{s_n^2 I_{n-1} d_n^2}{t J'_n d_{n-1}^2}\quad(n\ge1).
```
It pairs the $`U_n^{\otimes2}`$ terms in (7). The same ratio pairs the $`W_{n-1}^{\otimes2}`$ terms since $`s_n^2=t^2 s_{n-1}^2`$. This proves (7). All terms of the split sums (10) converge absolutely on the balanced circles above and in a neighborhood. Indeed $`s_n^2 I_n,J'_n`$ are bounded for $`n\ge1`$, and both $`P_n,Q_n`$ there are bounded by a polynomial in $`n`$ times $`|t|^{-n/2}`$ on the circles. The remaining geometric ratio is $`\lambda`$.

## 4. Matching the weak residue

The equations just proved also hold coefficientwise for the regular formal series. For the ends compare at small $`t`$ on the spectral torus, clearing the radial factor on the depth-zero entries. At each $`C`$-degree only finitely many terms of the numerator enter, and only $`1-\lambda z^2,1-\lambda w^2`$ in the denominator can give infinite radial tails. For the divisor equation take $`A,B`$ small and $`|C|`$ near one. Both series converge there by (5), and one may compare the Laurent coefficients after clearing $`1-\lambda C`$.

Such a regular formal vector with leading entry one is unique up to multiplication by a scalar series in $`q`$. Indeed the coefficient algorithm in §3 of [`incidence-zero.md`](incidence-zero.md) applies with general $`\lambda,u,v`$. At a coefficient with $`k>i+j`$ use the cleared divisor equation to reduce $`k`$. Otherwise one of $`2i>k,2j>k`$ reduces a radial index, except at $`2i=2j=k`$. At that tie the end equations prescribe all but the first entry. Each positive tie of the first entry can be adjusted successively by multiplying by a scalar in $`q`$. No symmetry between the two coordinates is required for this uniqueness argument.

It remains to identify the scalar. Take $`z^2=\lambda\alpha,\ w^2=\lambda\beta`$, where $`|\alpha|,|\beta|<1`$ are nonzero. Approach $`C=p`$ with $`\lambda C`$ increasing to one, so $`q\to\alpha\beta`$. For $`|z|<1`$, uniformly in $`q`$ on compact subdisks,
```math
z^n P_n(z)\ \longrightarrow\
          h_\infty\sum_{j\ge0} h_j z^{2j}
             =h_\infty\frac{(\lambda z^2;q)_\infty}{(z^2;q)_\infty},
    \qquad h_\infty=\frac{(\lambda;q)_\infty}{(q;q)_\infty}.
```
The limit follows by dominated convergence. The last identity follows by multiplying the generating series in $`Z=z^2`$ by $`1-Z`$ and using the consecutive coefficient ratios to get $`1-\lambda Z`$ times its value at $`qZ`$. Also $`D_n\to D_\infty`$ uniformly there. The geometric ratio in the first component of (3) is now $`\lambda t/(zw)=\lambda C`$. The Abel limit, using the uniformity just proved, is
```math
\left.(1-\lambda C) f^*\right|_{C=p}
          =\frac{L(q) D_\infty h_\infty^2}
                       {(\lambda\alpha,\lambda\beta,\alpha,\beta;q)_\infty}.
```
From (2) and $`F(1)=\lambda n_p`$,
```math
L(q)D_\infty h_\infty^2
                       =\frac{\omega}{(-q,-\lambda q;q)_\infty}.
```
This is exactly the first entry of (F12). To compare with formal uniqueness, the quotient scalar of the two germs converges near zero, for instance by taking the ratio of their first entries at $`A=B=C=s`$, where $`q=s^4`$. Choose $`\alpha,\beta`$ sufficiently small to keep that scalar in its disk throughout the approach. Equality of the germs then extends along this path by analytic continuation. The common nonzero prescribed residue forces the scalar to be one for all sufficiently small $`q=\alpha\beta`$. This proves (3), and (4) follows on the entire disk by continuation.

The companion file [`incidence-diagonal-check.py`](../checks/incidence-diagonal-check.py) tests (4) through degree eight by exact rational arithmetic. It computes independent arrays from the triangular recurrence and the prescribed weak residue. For the diagonal calculation it uses the geometric product coefficients
```math
[z^0]\frac{z^{2e}}{\mathcal D(z)}
    =\sum_{k\ge0}\frac{\lambda^{2k+|e|}q^{k+\max(e,0)}}
                        {(q;q)_k(q;q)_{k+|e|}}.
```
All coefficients agreed for $`(p,n_p)=(3,1),(3,4),(3,7),(5,8),(7,9),(13,11)`$. These are checks of the formulas at point-count parameters.

## 5. A uniform bound for the residual product

From now on let $`0<q<1`$ and $`t=\sqrt q`$. Use
```math
C_p(q)=\prod_{j\ge1}\frac{1-q^j}
                {(1+q^j)(1-\lambda q^j)F(q^j)} .
```
The exact extra factor from $`L(q)`$ is
```math
\frac{L(q)}{C_p(q)}
     =\prod_{j\ge1}
      \frac{(1-\lambda^2 q^j)F(\lambda q^j)}{1-\lambda^2 q^{2j}}.  \tag{11}
```
Its logarithm has absolute value $`O(\lambda^{3/2}q/(1-q))`$ by the two roots in the factorization of $`F`$. We claim for all sufficiently large $`p`$
```math
\left|\log\frac{c_p(q)}{C_p(q)}\right|
            \ll\frac{\lambda\sqrt q}{1-q}
            \le\frac{\lambda}{-\log q},                          \tag{12}
```
with the same implied constant in the last bound.

Indeed write $`S_p=c_p/L`$, and observe $`S_p\ge1`$ from (4). With an absolute constant $`K`$, (2) gives $`D_n\le K^n(q;q)_n`$ for $`n\ge1`$. Bound each $`F(q^j)`$ above by $`(1+\sqrt\lambda)^2`$ and each $`F(\lambda q^{j+1})`$ below by $`(1-\lambda^{3/2})^2`$. The other denominators cost at most $`(1-\lambda^2)^{-n-1}`$. Also
```math
P_n(1)\le \frac{2^n}{(q;q)_n}.
```
In fact $`(q;q)_n/((q;q)_j(q;q)_{n-j})`$ is at most $`\binom n j`$ by the two-term recursion with coefficients one and $`q^{n-j}`$. Positivity gives $`J_n\le P_n(1)(\lambda;q)_\infty^{-2}`$, and for $`n=0`$ the sharper bound $`J_0\le(\lambda t;q)_\infty^{-2}`$ follows by bounding the diagonal sum by the full square. Thus
```math
S_p\le (\lambda t;q)_\infty^{-4}+
     (\lambda;q)_\infty^{-4}
           \left((4K\lambda t;q)_\infty^{-1}-1\right),            \tag{13}
```
using the geometric series identity
$`\sum_{n\ge0}x^n/(q;q)_n=1/(x;q)_\infty`$, proved by the generating series argument in §4. Take $`4K\lambda\le1/2`$.

For $`0\le x\le1/2`$, $`-\log(x;q)_\infty\le2x/(1-q)`$. For $`t\ge1/2`$, bound the first term of (13) by $`(\lambda;q)_\infty^{-4}`$ and combine the terms. For $`t<1/2`$ the right hand side is $`1+O(\lambda t)`$. These estimates and (11) give (12), since $`2\sinh((-\log q)/2)\ge-\log q`$.

## 6. The law at a fixed prime as $`q`$ tends to one

Write $`q=e^{-r}`$ and let $`r\downarrow0`$, with $`p`$ fixed. Define
```math
\begin{split}
   \operatorname{Li}_2(x)&=\sum_{j\ge1}\frac{x^j}{j^2},\\
   H(x)&=\int_0^x\log\frac{1-\lambda e^{-s}}{1-e^{-s}}\,ds,\\
   G(x)&=x\log\lambda+
       \int_0^x \log\frac{(1-e^{-s})F(e^{-s})}
                           {(1-\lambda^2 e^{-s})F(\lambda e^{-s})}\,ds
                  +4H(x/2).
 \end{split}
```
Then
```math
\boxed{\begin{split}
 \mathcal A_p
   &=\lim_{r\downarrow0} r\log\frac{c_p(e^{-r})}{C_p(e^{-r})}\\
   &=4\operatorname{Li}_2(\lambda)+\max_{x\ge0}G(x)
       +\int_0^\infty
           \log\frac{(1-\lambda^2e^{-s})F(\lambda e^{-s})}
                     {1-\lambda^2e^{-2s}}\,ds .
 \end{split}}                                                       \tag{14}
```
The last integral comes directly from (11) by Riemann summation. Its lower bound is
$`-\tfrac12\operatorname{Li}_2(\lambda^2)-2\operatorname{Li}_2(\lambda^{3/2})`$, since
$`F(\lambda e^{-s})\ge(1-\lambda^{3/2}e^{-s})^2`$.
Thus $`\mathcal A_p>0`$ by $`G(0)=0`$. The upper bound $`\mathcal A_p\ll1/p`$ follows from (12) at all large primes. For the remaining finite set of possible primes there are finitely many possible point counts.

Here are details of the limit for $`S_p`$. We have
```math
J_0=\sum_{k\ge0}\frac{\lambda^{2k} q^k}{(q;q)_k^2},
              \qquad r\log J_0\longrightarrow2\operatorname{Li}_2(\lambda).
```
The upper bound follows from $`J_0\le(\lambda t;q)_\infty^{-2}`$ by Riemann summation or the logarithm series. For a lower bound take the single term with $`rk\to y=-\log(1-\lambda)`$. Its scaled logarithm tends to
```math
2y\log\lambda-2\int_0^y\log(1-e^{-s})\,ds
                         =2\operatorname{Li}_2(\lambda).
```
The equality follows by differentiation in $`\lambda`$ and the limit at zero.

For $`q>\lambda`$, the ratios $`h_j/h_{j-1}`$ are decreasing and greater than one. Thus for $`n=2m`$,
```math
h_m^2 J_0\le J_n\le (n+1)h_m^2(\lambda;q)_\infty^{-2}.
```
The lower bound takes the middle term of $`P_n`$. In the upper bound the middle coefficient is the largest. If $`rn\to x<\infty`$ we obtain
```math
r\log J_n\to2H(x/2)+2\operatorname{Li}_2(\lambda),\qquad
      r\log\big((\lambda t)^n D_n J_n^2\big)
                      \to G(x)+4\operatorname{Li}_2(\lambda).       \tag{15}
```
Indeed $`r\log h_m\to H(x/2)`$, and (2) gives the other integral in $`G`$ by taking consecutive factors. All Riemann sums here converge uniformly for bounded $`rn`$. For the only endpoint singularity, $`\log(1-e^{-s})`$, bound the right endpoint sums of its negative near zero by the integral of that decreasing integrable function. All other integrands are continuous up to zero.

The tails satisfy, with a constant $`K_p`$ for the fixed prime,
```math
(\lambda t)^n D_n J_n^2\le
                   (n+1)^2\lambda^n\exp(K_p/r)
```
for small $`r`$. Indeed $`h_m\le h_\infty\le(q;q)_\infty^{-1}`$, and the logarithm of this last product is $`O(1/r)`$ by the same integral bound. The remaining product logarithms needed for an upper bound are $`O_p(1/r)`$ by geometric summation. The terms with $`rn>A`$ therefore have arbitrarily negative scaled logarithm in sum as $`A\to\infty`$. For $`rn\le A`$, the number of terms costs $`o(1)`$ on this scale. Taking a nearest even $`n`$ to a maximizer gives the reverse bound by (15). This proves (14).

For an explicit maximizer put $`X=e^{-x/2}`$. Then
```math
G'(x)=\log\left(
       \lambda\frac{(1+X)(1-\lambda X)}{(1-X)(1+\lambda X)}
                          \frac{F(X^2)}{F(\lambda X^2)}\right).
```
Its sign is the sign of
```math
-Y^3+(1+\lambda)Y^2+4\lambda Y-2\lambda(1+\lambda)-2\lambda^2a_p,
                      \qquad Y=X^{-1}+\lambda X.                   \tag{16}
```
Indeed subtract one inside the logarithm, clear the positive denominator, and divide the numerator by $`(1-\lambda)X^3`$. As $`x`$ increases from zero, $`Y`$ increases from $`1+\lambda`$ to infinity. The cubic takes value $`2\lambda^2 n_p>0`$ at the starting point and its derivative there is $`-(1-\lambda)^2`$. The derivative is strictly decreasing thereafter. Hence there is a unique maximizer with $`x>0`$.

## 7. The Euler product and the global comparison

Apply (12) with $`r=2u\log p`$. The scaled logarithms in (1) are bounded at large primes by a constant times $`1/(p\log p)`$. The sum of these bounds converges, for example by integrating $`\sum_p p^{-s}\le\log\zeta(s)`$ from one to infinity. The logarithmic singularity at one is integrable, and there is exponential decay at infinity. Dominated convergence and (14) prove (1).

More generally the residual product
```math
\mathcal R(u)=\prod_{p\notin S}
                        c_p(p^{-2u})/C_p(p^{-2u})
```
converges normally and is holomorphic on $`\Re u>0`$. To see this directly, take $`|q|\le\tau<1`$. The contribution (11) is $`1+O_\tau(\lambda^{3/2}|q|)`$. In (4), $`D_n=O_\tau(1)`$ by (2), $`|J_n|\ll_\tau n+1`$ by the product bounds, and $`J_0=1+O_\tau(\lambda^2|q|)`$ by its series. Hence $`S_p=1+O_\tau(\lambda^2|q|)`$. The choice $`\tau=2^{-2\min\Re u}`$ suffices on each compact set. Real positivity of (4) and (11) makes the product nonzero on $`u>0`$. For finite $`S`$, (1) implies that $`\mathcal R`$ cannot have meromorphic continuation across $`u=0`$ itself. A meromorphic germ there would have logarithmic modulus $`O(1+|\log u|)`$ on the positive ray. This argument concerns the product after removal of $`C_p`$.

The same invariant $`u=a+b+s-2`$ occurs at all three residues $`T,N,R`$ of [`affine-residues.md`](affine-residues.md). A common multiplier defined on the initial open set contributes the same factor to each residue before restriction. In $`T^2/(NR)`$ the two copies cancel the two in the denominator. Equality of the quotients continues meromorphically, as explained in §4 of [`incidence-zero.md`](incidence-zero.md). In particular the growth in (1) disappears exactly. This local normalization cannot by itself identify the global quotient with the inverse of the product of the real period, the Tamagawa numbers and the number of locally soluble torsor classes. That arithmetic evaluation remains open.
