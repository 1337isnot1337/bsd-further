# Products of positive operators as the reflection step tends to zero

Supplement to [`ideal-reflections.md`](ideal-reflections.md), [`joint-reflections.md`](joint-reflections.md) and [`real-quartic.md`](real-quartic.md). We evaluate a product moving along the real interval of ideal parameters near zero. Its initial vector is a specified positive eigenfunction. We have no proof identifying this initialization or the product with a continuation of the global section sum.

## 1. Parameters and normalizations

Put $`u=w+s-1>0`$. The order reflection takes $`1-s`$ to $`s`$ in the ideal parameter. The Fourier reflection then takes $`s`$ to $`1-s+2u=1-(s-2u)`$. At a finite prime the composition acts, up to a radial scalar, by
```math
K_{s,u}=D_{s-u}W_s,\qquad s\ge2u.                \tag{1}
```
We use the angular probability measure $`\langle\cdot\rangle`$, operators $`D_s`$ fixing constants, and multipliers $`W_s=H_s/H_{1-s}`$ of the local reflection note. The local series $`H_s`$ is normalized by removing both $`\zeta_p(s)`$ and $`\zeta_p(2s)`$. For $`z=p^{-s},z'=p^{s-1},R_s=z'/z,\beta_s=(1-z^2)/(1-(z')^2)`$,
```math
D_s=P_0+\beta_s\sum_{j\ge1}R_s^j(P_j-P_{j-1}),\qquad
   W_s=\beta_s R_s^{-k}\frac{1-\chi z'}{1-\chi z}.
```
Here $`p^k`$ is the local index, and $`\chi=1,-1,0`$ distinguishes split, inert and ramified. At the endpoint take the continuous limits in the operator sense. We state separately the effect of restoring the finite radial scalar.

At infinity use probability measure $`d\theta/(2\pi)`$ for means, with the Fourier operator itself still using ordinary arc length as in [`real-quartic.md`](real-quartic.md). For the normalized operators in (1) set
```math
D_s=2s T_{1-s},\qquad
  W_s=|F|^{s-1/2}\left(\mathbf1_{F>0}+
                                  \tan(\pi s/2)\mathbf1_{F<0}\right).
```
The quartic is the discriminant of the minimal Weierstrass equation. Here $`D_0=2\pi P_0`$, and the raw real operator is (1) divided by
```math
2(s-u)\gamma(s),\qquad
               \gamma(s)=\Gamma_{\mathbb R}(1-s)/\Gamma_{\mathbb R}(s).
```
This uses the inverse section multiplier before Fourier transformation. In fact $`1/G_j(1-s)`$ on the two signs gives respectively $`1/\gamma(s)`$ and $`\tan(\pi s/2)/\gamma(s)`$.

At each place denote by $`g_s,\nu_s`$ the positive eigenfunction and eigenvalue of $`K_{s,0}`$ with $`\langle g_s\rangle=1`$. Throughout, $`\nu_s`$ at infinity is for the **normalized** operator, so the raw stationary factor is $`\nu_\infty(s)=\nu_s/(2s\gamma(s))`$. Define the positive functions
```math
B_s=\langle W_s g_s^2\rangle,\qquad
       C_p(s)=\frac{(1-p^{-1})B_s}{(1-p^{-1-2s})\nu_s},\qquad
       C_\infty(s)=\frac{2\pi B_s}{\nu_s},\qquad
       C_f(s)=\prod_p C_p(s).
```
Each local $`C_v(0)=1`$, since $`g_0=1`$. Convergence with two derivatives for the product is proved below.

Fix $`A>0`$ sufficiently small depending on the curve. Let $`N\to\infty`$, $`u=A/(2N)`$, $`s_j=2ju`$ for $`0\le j\le N+1`$. At each place start with $`f_{N+1}=g_{s_{N+1}}`$. Recursively for $`j=N+1,\ldots,1`$ define
```math
m_j=\langle K_{s_j,u} f_j\rangle,\qquad
              f_{j-1}=K_{s_j,u}f_j/m_j .
```
Thus the input has mean one throughout. We include the preliminary step in defining $`f_N`$, and take products only over $`1\le j\le N`$.

## 2. Conclusions

Use $`\mathcal V_f(s)`$ from (9) of [`ideal-reflections.md`](ideal-reflections.md). At each $`1\le j\le N`$ define the regularized moving finite product by
```math
\mathcal M_{f,j}
  =\mathcal V_f(s_j)\frac{\zeta(1+2s_j)}{\zeta(1+2s_j+2u)}
     \prod_p\left[
       \frac{m_{p,j}}{\nu_{p,s_j}}
        \frac{1-p^{-1-2s_j}}{1-p^{-1-2s_j-2u}}\right].
                                                                    \tag{2}
```
The bracket product converges absolutely. This normalization extracts the same elliptic factor as for the stationary product. At infinity put $`\mathcal M_{\infty,j}=m_{\infty,j}/(2(s_j-u)\gamma(s_j))`$. Then
```math
\boxed{\begin{aligned}
   \prod_{j=1}^N\frac{\mathcal M_{f,j}}{\mathcal V_f(s_j)}
       &=\left(\frac{C_f(A)}{\pi u\,\zeta(1+2A)}\right)^{1/2}
                                               (1+O_{E,A}(u)),\\
   \prod_{j=1}^N\frac{\mathcal M_{\infty,j}}{\nu_\infty(s_j)}
       &=\left(\frac{\pi A C_\infty(A)}{2u}\right)^{1/2}
                                               (1+O_{E,A}(u)).
 \end{aligned}}                                                    \tag{3}
```
Here and below constants may depend on the fixed local models.

Let $`r`$ be the analytic rank and
```math
V(s)=\nu_\infty(s)\mathcal V_f(s),\qquad
  c=4\zeta(2)^2\,\Omega_E\prod_p c_p/C_E,
      \qquad C_E=L^{(r)}(E,1)/r! .
```
For the real logarithm below take $`C_E>0`$ and $`A`$ small enough that $`V(s)>0`$ on $`0<s\le A`$. Equivalently the formula for absolute values uses $`|C_E|,|V|`$ without a sign hypothesis. Combining the two products gives
```math
\boxed{\displaystyle
 \prod_{j=1}^N\mathcal M_{f,j}\mathcal M_{\infty,j}
   =\exp\left(\frac1{2u}\int_0^A\log V(s)\,ds\right)
      \frac{u^{r/2-1}}{\pi^{r/2}}
      \left(\frac{A C_f(A)C_\infty(A)V(A)}
                       {2\zeta(1+2A)c}\right)^{1/2}
                           (1+O_{E,A}(u)).}                        \tag{4}
```
This displays the half-rank exponent after accounting for both endpoint factors.

## 3. The transfer matrix at a good prime

At an odd good prime for the pencil these products can be performed by two-dimensional matrices. Write
```math
d_s=\frac{1-p^{-2s}}{1-p^{1-2s}},\qquad
     \mu_s=1-\frac{a_p p^{-s}}{p+1},\qquad
     e=\mu_s-\beta_{s-u}\mu_{1-s+2u}.
```
The affine identity of [`joint-reflections.md`](joint-reflections.md) is $`H_s=d_s+d_{1-s}W_s`$. The projective lifting identity gives
```math
D_{s-u} H_s=e+\beta_{s-u}H_{1-s+2u}.
```
Indeed its depth-$`j`$ term $`p^{-js}`$ acquires the multiplier $`\beta_{s-u}p^{j(2(s-u)-1)}`$, with the constant component restored by $`e`$. Since $`W_s H_{1-s}=H_s`$, (1) in the input and output bases $`(1,H_{1-s})`$, $`(1,H_{1-s+2u})`$ is
```math
\begin{pmatrix}
          (e-d_s)/d_{1-s}& e\\
          \beta_{s-u}/d_{1-s}&\beta_{s-u}
        \end{pmatrix},\qquad
             \det=\beta_{s-u}\beta_s R_s .
```
For a stationary operator near zero the mean-one positive eigenfunction belongs to this space. Indeed one can iterate normalized application starting at the constant function by the contraction below. In case of dependent spanning vectors the displayed matrix just records their images. The estimates use the continuous function norm and thus require no uniform conditioning of these bases.

The endpoint factor $`B_s`$ can also be computed in the same basis. For $`g_s=a+bH_{1-s}`$, with $`a+b\mu_{1-s}=1`$, it is
```math
B_s=a^2\frac{\mu_s-d_s}{d_{1-s}}+2ab\mu_s+
         b^2\left(\mu_s\mu_{1-s}+
                     \frac{1-(a_p/(p+1))^2}{p}\right).
```
To verify the last coefficient, let $`r_j`$ be the number of roots of the quadratic fiber equation modulo $`p^j`$ on a primitive direction and put $`r_0=\mu=n_p/(p+1)`$ for the differences. The martingale expansion is $`H_s=\mu_s+\sum_{j\ge1}p^{-js}(r_j-r_{j-1})`$. If $`h`$ denotes the number of branch directions modulo $`p`$, then
```math
\langle r_j^2\rangle
           =\frac{2n_p-h+(j-1)(p-1)h}{p+1}\qquad(j\ge1).
```
Indeed over a branch direction the discriminant value in a unit chart is uniform among multiples of $`p`$. For a uniform value modulo $`p^j`$ the second moment of the square-root count is $`1+j(1-p^{-1})`$, since the change to sum and difference turns equality of squares into $`xy=0\bmod p^j`$. For a uniform unit the moment is 2. Conditioning on a multiple of $`p`$ therefore gives $`1+(j-1)(p-1)`$. Away from the branches the root count is 0 or 2. This proves the formula and the expansions converge in $`L^2`$ at every fixed $`0<s<1/2`$. Orthogonality gives
```math
\langle H_s H_{1-s}\rangle-\mu_s\mu_{1-s}
          =\sum_{j\ge1}p^{-j}\langle(r_j-r_{j-1})^2\rangle
          =(2\mu-\mu^2)/p,
```
as the $`h`$-terms cancel. Since $`W_sH_{1-s}=H_s`$, this proves the displayed $`B_s`$ identity, with the endpoint obtained by continuity.

## 4. Contraction and the differential identity

We prove the results for $`0\le s\le A_0`$ and $`0\le u\le s/2`$ in (1), with $`A_0>0`$ small enough and $`A<A_0/2`$. Write
```math
\mathcal T_{s,u}(h)=K_{s,u}h/\langle K_{s,u}h\rangle .
```
On the mean-one ball $`\|h-1\|_\infty\le1/2`$ of real continuous functions this is a contraction with constant at most $`1/2`$ into the same ball, uniformly over all places. It is twice continuously differentiable there in the parameters and input, using one-sided derivatives at the boundaries. For fixed places this follows by decreasing $`A_0`$ since at zero the map is identically one. At infinity the $`L^{3/2}`$ and $`L^3`$ estimates of the real quartic note apply separately to both parameters. At each fixed prime the conditional means of $`W_s`$ and its first two derivatives are $`O_p((1+j)^2p^{j/2})`$ at depth $`j`$, by the geometric tail near a simple $`p`$-adic root. The series defining $`D_{s-u}W_s`$ then converges in operator norm with derivatives. The estimates for all large primes are given in §5.

The stationary fixed point is $`g_s`$, with two derivatives by the contraction, since the linearized inverse is a convergent geometric series. For a general starting index write $`f_s^{(0)}(u)=g_s`$, and define
```math
f_s^{(n)}(u)=\mathcal T_{s+2u,u}
                             \big(f_{s+2u}^{(n-1)}(u)\big).
```
These expressions are used for $`s+2nu\le A_0`$. Thus $`f_j=f_{s_j}^{(N+1-j)}(u)`$ and $`f_s^{(n)}(0)=g_s`$. The first and second derivatives in $`(s,u)`$ stay bounded for all $`n`$. To see this, first differentiate in $`s`$, which gives a bounded term plus a term with norm at most half the preceding $`s`$-derivative. The same recursion for the $`u`$-derivative has an additional bounded term from twice the already bounded $`s`$-derivative. At second order use in turn $`\partial_s^2,\partial_u\partial_s,\partial_u^2`$. Each new derivative receives a factor at most $`1/2`$ from its predecessor of the same type. These estimates apply on the indicated triangles and extend to their boundaries.

At fixed $`s>0`$ let $`v_s^{(n)}=\partial_u f_s^{(n)}(0)`$. These converge geometrically to $`v_s`$, since their recursion is affine with linear part the input derivative of $`\mathcal T_{s,0}`$ at $`g_s`$. Put
```math
m_s^{(n)}(u)=\langle K_{s,u}f_s^{(n)}(u)\rangle,\qquad
       m'_s=\lim_{n\to\infty}\partial_u m_s^{(n)}(0).
```
Differentiate the defining identity
```math
m_s^{(n)}(u) f_{s-2u}^{(n+1)}(u)
                        =D_{s-u}\big(W_s f_s^{(n)}(u)\big)
```
at $`u=0`$ and let $`n\to\infty`$. With a prime on $`D_s,g_s,\nu_s,W_s`$ denoting differentiation in $`s`$, this gives
```math
m'_s g_s+\nu_s(v_s-2g_s')
                    =K_{s,0}v_s-D'_s(W_sg_s).
```
Pair with $`W_sg_s`$. The terms involving $`v_s`$ cancel by symmetry of $`D_s`$. Differentiating the stationary eigenvalue equation in $`s`$ and using the same pairing gives the second identity below.
```math
\begin{aligned}
     m'_s B_s -2\nu_s\langle W_sg_sg_s'\rangle
             &=-\langle W_sg_s D_s'(W_sg_s)\rangle,\\
     \nu_s' B_s
             &=\langle W_sg_s D_s'(W_sg_s)\rangle
                              +\nu_s\langle W_s'g_s^2\rangle .
 \end{aligned}
```
These pairings use integrable weights. Symmetry follows by finite conditional expectations at each depth and the convergent operator bounds at finite places, and by Fubini with the power bounds at infinity. In particular we need no square integrability of $`W_0`$. Adding the equations yields
```math
\boxed{\displaystyle
          \frac{m'_s}{\nu_s}=\frac{d}{ds}\log(B_s/\nu_s).}         \tag{5}
```
This identity will supply a boundary term, but its right side by itself need not be summable over primes.

## 5. Estimates with summable remainders

Use $`\epsilon=1/32`$ and $`A_0\le\epsilon`$. In the estimates below $`O_2(p^{-b})`$ means that the same bound holds with a factor $`(1+\log p)^i`$ for every derivative of total order $`i\le2`$ in the indicated parameters. All constants are uniform in large good primes and in $`n`$.

The estimates of §3 of [`ideal-reflections.md`](ideal-reflections.md) extend with two derivatives as follows. For $`i=0,1,2`$,
```math
\begin{aligned}
  \|P_j|\partial_s^i W_s|\|_\infty
          &\ll (1+j)^i(1+\log p)^i p^{\lfloor j/2\rfloor},\\
  \|P_j|\partial_s^i W_s|\|_2
          &\ll (1+j)^{i+1}(1+\log p)^i .
 \end{aligned}                                                     \tag{6}
```
Here $`P_j`$ is applied to the absolute value and $`j\ge1`$. Indeed from $`W_s`$ one first cancels the factor $`1-z`$ for $`\chi=1`$, after which differentiation costs at most $`O((1+k)^i(1+\log p)^i)`$ times $`p^k`$. On each of at most four root directions the excess valuation has geometric tail, and $`k\le\lfloor v_p(F)/2\rfloor`$. Summing on each disk and then over disks gives (6), using probability $`O(p^{-h})`$ at valuation $`h`$. Derivatives of the denominators $`1-(z')^2`$ are harmless. In particular $`\langle|\partial_s^i W_s|\rangle\ll(1+\log p)^i`$.

Write $`N_t=D_t-P_0`$. The operator norm of $`N_t W_s`$, where $`W_s`$ denotes multiplication, is $`O_2(p^{-1+4\epsilon})`$ for $`s,t\le A_0`$, by summing $`R_t^j`$ against (6) with the derivative factors. Moreover
```math
\langle W_s\rangle
            =1-a_p p^{-1-s}-p^{-1}+O_2(p^{-3/2+2\epsilon}).       \tag{7}
```
For (7) use $`\langle H_s\rangle=1-a_p p^{-s}/(p+1)`$. The series for $`H_{1-s}`$ has geometric ratio $`p^{2s-1}`$, so $`H_{1-s}=1+O_2(p^{-1+2\epsilon})`$ uniformly in the index. Thus on the root disks $`W_s-H_s`$ costs $`O_2(p^{-2+2\epsilon})`$ after integration. On nonroot directions it equals $`-\chi z'(1+\chi z)+O_2(p^{-2+2\epsilon})`$. The sum of the residue characters is $`-a_p`$, giving (7).

For large $`p`$ the normalized map equals $`1+N_{s-u}(W_sh)/\langle W_sh\rangle`$ and the denominator on the ball is bounded below by (7) and positivity. Thus the map minus one and its derivatives, including input derivatives on the ball, are $`O_2(p^{-1+4\epsilon})`$ in norm. This proves the uniform contraction used above, after handling finitely many places by shrinking $`A_0`$. The differentiated recursions of §4 give
```math
g_s=1+O_2(p^{-1+4\epsilon}),\qquad
              f_s^{(n)}(u)=1+O_2(p^{-1+4\epsilon}).                \tag{8}
```

For $`n\ge1`$ there is a more precise estimate
```math
m_s^{(n)}(u)=1-a_p p^{-1-s}-p^{-1-2s-2u}
                                      +O_2(p^{-3/2+4\epsilon}).   \tag{9}
```
Indeed substitute one step of the recursion in $`\langle W_s f_s^{(n)}(u)\rangle`$. By (7)–(8), the preceding input can be replaced by one and the preceding mass by one, at cost $`O_2(p^{-3/2+4\epsilon})`$ because the term in question contains $`N_{s+u}`$. The resulting correction to (7) is
```math
\langle W_s N_{s+u} W_{s+2u}\rangle.
```
At depths at least two, symmetry of the differences $`P_j-P_{j-1}`$ and (6) bound this contribution by $`O_2(p^{-2+4\epsilon})`$. At depth one the covariance is
```math
p^{-s}p^{-s-2u}+O_2(p^{-1+2\epsilon}).
```
Indeed away from the root directions $`W_t=1+\chi p^{-t}+O_2(p^{-1+\epsilon})`$, the squared mean of the residue character is $`O(1/p)`$, and (6) bounds the conditional means on the root directions. Multiplication by $`\beta_{s+u}R_{s+u}`$ therefore gives
```math
p^{-1}(1-p^{-2s-2u})+O_2(p^{-2+4\epsilon}),
```
proving (9). The shift $`2u`$ matters in this term.

At $`u=0`$, (9) gives the stationary expansion. Also
```math
B_s-\nu_s=\langle W_s(g_s-1)\rangle+
                         \langle W_s(g_s-1)^2\rangle
             =(1-p^{-2s})/p+O_2(p^{-3/2+4\epsilon}).
```
It follows that $`C_p(s)=1+O_2(p^{-3/2+4\epsilon})`$, so $`C_f`$ converges with two derivatives. The residual Euler factors for $`\mathcal V_f`$ in the local reflection note likewise have this bound after subtracting one, by comparing (9) at zero step with $`L_p(E,1+s)^{-1}(1-p^{-1-2s})^2`$. Thus $`s^r V(s)`$ extends with two continuous derivatives to zero, with value $`c`$.

## 6. Summing the derivatives and evaluating the products

For $`n\ge1`$ put
```math
L_{p,n}(s,u)=\log\left(
            \frac{m_s^{(n)}(u)}{\nu_s}
               \frac{1-p^{-1-2s}}{1-p^{-1-2s-2u}}\right).
```
Formula (9) gives $`L_{p,n}=O_2(p^{-3/2+4\epsilon})`$ and $`L_{p,n}(s,0)=0`$. In fact the two displayed first-order prime terms in (9) cancel in this logarithm up to the stated error. By (5),
```math
\lim_{n\to\infty}\partial_u L_{p,n}(s,0)
                        =\frac d{ds}\log C_p(s).
```
The error in this derivative limit is $`O(b_p 2^{1-n})`$ for a summable sequence $`b_p`$. To see this at large $`p`$, the affine contraction defining $`v_s^{(n)}`$ has linear norm $`O(p^{-1+4\epsilon})\le1/2`$ and fixed point $`O(p^{-1+4\epsilon}(1+\log p))`$. At least one iteration therefore saves a second factor $`O(p^{-1+4\epsilon})`$ in the difference, and the remaining $`n-1`$ give $`2^{1-n}`$. The mass derivative uses the bounded functional $`h\mapsto\langle W_s h\rangle`$. Fixed primes have the same geometric bound with their own constants. Since $`n=N+1-j`$, Taylor's theorem and absolute convergence give
```math
\sum_{j=1}^N\sum_p L_{p,N+1-j}(s_j,u)
           =u\sum_{j=1}^N(\log C_f)'(s_j)+O_{E,A}(u)
           =\tfrac12\log C_f(A)+O_{E,A}(u).
```
All derivatives in the Taylor estimate are within the triangles of §4. At infinity the identical argument without the prime correction gives $`\tfrac12\log C_\infty(A)+O_{E,A}(u)`$ for the normalized operators.

The finite factors left in (2) have product
```math
\prod_{j=1}^N\frac{\zeta(1+4ju)}{\zeta(1+(4j+2)u)}
           =\frac{1+O_A(u)}{\sqrt{\pi u\,\zeta(1+2A)}} .
```
Indeed remove the pole with $`d(t)=t\zeta(1+t)`$, $`d(0)=1`$. The smooth factors give $`d(2A)^{-1/2}(1+O_A(u))`$ by summing logarithmic derivatives. The remaining product $`\prod(j+1/2)/j`$ is $`\sqrt N/\Gamma(3/2)`$ up to relative $`O(1/N)`$. At infinity restoring the raw normalization contributes
```math
\prod_{j=1}^N\frac{s_j}{s_j-u}
                       =\sqrt{\pi N}\,(1+O(1/N)).
```
This proves (3).

Lastly apply the trapezoidal rule to $`\log(s^r V(s))`$, using the extension in §5, and Stirling's formula to $`\sum_j\log(2ju)`$. The result is
```math
\prod_{j=1}^N V(s_j)=
          \exp\left(\frac{1}{2u}\int_0^A\log V(s)\,ds\right)
          \left(\frac u\pi\right)^{r/2}
                     \sqrt{\frac{V(A)}c}\,(1+O_{E,A}(u)).
```
Together with (3) this gives (4).

If the finite angular transforms are instead used with their full radial multipliers $`\beta_t^{-1}`$, the corresponding product over primes regularizes to $`b(t)=\zeta(2t)/\zeta(2-2t)`$. It is negative, smooth and nonzero near $`t=0`$. Restoring it in both moving and stationary factors of the first ratio in (3) gives the additional positive factor
$`\prod_j b(s_j-u)/b(s_j)=\sqrt{b(0)/b(A)}(1+O_A(u))`$.
These are local and regularized product identities. In particular the exponential in (4), the initialization, the global sums over rational directions and the contribution of exceptional or omitted terms all require justification in any application to an actual global functional equation.
