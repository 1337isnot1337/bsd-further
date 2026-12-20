# A sharp sum on the real boundary and two rational linear factors

> [Check of the symbol identities](symbols-audit.md). An integral congruence does not control the real logarithm of a lift. The transfer result requires a fixed polynomial as the prime varies.

Let $`E/\mathbb Q`$ have conductor $`N`$ and analytic rank $`r\ge2`$. Use $`f,\Omega_E,S,D,C_E`$ as in [`symbols.md`](symbols.md). The restriction to $`r\ge2`$ ensures a continuous weight at one endpoint. Put
```math
d=r-1,\qquad c=1/\sqrt N,\qquad
          w(x)=\mathbf 1_{x>c}\frac{2\log^d(x/c)}{d!\,x}.
```
For a large prime $`q\nmid6N`$ let $`m=\lfloor qc\rfloor`$. Then
```math
\boxed{\displaystyle
        \sum_{\substack{m<n\le m+q^2\\q\nmid n}}
             \frac{2S(n/q)}{d!\,n}\log^d\frac{n}{qc}
               =\frac{C_E}{\Omega_E}+O_{E,\epsilon}(q^{-1/4+\epsilon}).}  \tag{1}
```
The summation length is exactly $`q`$ complete periods. No smoothing of either endpoint is required. This gives a particularly simple simultaneous lift to rational $`q`$-units.

## 1. Mellin integral and the lower endpoint

Let $`F(z)=\sum_{n\ge1}(a_n/n)e^{2\pi i n z}`$, so $`F'=2\pi i f`$, and write $`T`$ for the boundary distribution $`\operatorname{Re} F/\Omega_E`$ on the line. Its Fourier coefficients for $`n\ne0`$ are $`a_{|n|}/(2|n|\Omega_E)`$, and its mean is zero. It has a bounded continuous periodic primitive $`P`$ by absolute convergence, since $`|a_n|\le \tau(n)\sqrt n`$. Integration of $`T`$ against piecewise smooth weights below is defined by integration by parts against $`P`$. In particular one must distinguish this distribution from a pointwise Fourier series on the boundary.

The functional sign is $`(-1)^r`$, and the weight-two Fricke eigenvalue is $`\epsilon_N=(-1)^{r+1}=(-1)^d`$. Since $`F(0)=L(E,1)=0`$, integration of the Fricke law gives
```math
F(-1/(Nz))=\epsilon_N F(z).
```
Thus $`T(1/(Nx))=\epsilon_N T(x)`$ on $`x>0`$, using evenness. To justify the boundary change of variables, a complex primitive of $`F`$ on the upper half-plane extends continuously to the real line by its absolutely convergent series. Compose this primitive with the Fricke map on compact intervals away from zero and differentiate distributionally. Its derivative introduces the ordinary Jacobian, giving the claimed pullback law after division by that nonzero factor.

For $`\operatorname{Re}s<1`$ put
```math
J(s)=\int_c^\infty T(x)(x/c)^s\,\frac{dx}{x}.
```
This integral is holomorphic there by integration by parts, including the boundary term at $`c`$. On $`1/2<\operatorname{Re}s<1`$,
```math
J(s)+\epsilon_N J(-s)=
  \frac{\Gamma(s)\cos(\pi s/2)}{\Omega_E}
        \left(\frac{\sqrt N}{2\pi}\right)^s L(E,1+s).                 \tag{2}
```
Indeed on $`[c^2/R,R]`$ substitute $`x=c^2/t`$ in the lower piece. This uses the change of variables for the continuous primitive, so the two values at the joining endpoint are consistent. On the full interval insert the Fourier series using the uniformly convergent primitive. The integrals of $`x^{s-1}\cos(2\pi n x)`$ on arbitrary positive subintervals are bounded by $`O_s(n^{-\operatorname{Re}s})`$ by scaling and integrating by parts above 1. Thus the series of integrated terms is absolutely dominated on the indicated strip. Letting $`R\to\infty`$ gives (2) by the cosine Mellin integral.

Continue to a neighborhood of zero. The pole of $`\Gamma(s)`$ removes exactly one order of vanishing. In degree $`d`$, the sign $`\epsilon_N=(-1)^d`$ doubles the right half of the integral, giving
```math
\int_{\mathbb R} T(x)w(x)\,dx=C_E/\Omega_E.             \tag{3}
```
In particular there is one fewer logarithm in (1) than in the usual Mellin derivative. The factor $`1/x`$ is essential.

## 2. Sampling at rational arguments

Use the continuous periodic function
```math
W(x)=\sum_{k\ge0}(w(x+k)-w(k)),\qquad 0\le x\le1 .
```
The series is uniformly convergent by the bound for $`w'`$ near infinity, and $`W(0)=W(1)=0`$ by telescoping. Its derivative has bounded variation on the circle. Indeed $`w`$ is continuous at $`c`$, $`w'`$ has at worst one finite jump, and $`w''`$ is integrable off that point. Hence $`\widehat W(n)=O_E((1+|n|)^{-2})`$. Integration by parts against $`P`$ gives
```math
\langle T,W\rangle_{\mathbb R/\mathbb Z}=\int_{\mathbb R} T(x)w(x)\,dx .
```
Here $`W'=\sum_{k\ge0}w'(x+k)`$ almost everywhere, with absolute integrability over all terms. Constant terms of the periodization do not contribute.

Write $`S(0)=0`$, so all points $`a/q`$, $`0\le a<q`$, may be used. The additive Fourier estimate (2) of [`symbols.md`](symbols.md) gives each nonzero frequency up to $`q/2`$ with error $`O_{E,\epsilon}(q^{-1/4+\epsilon})`$. The zero frequency is exactly zero by the Hecke relation and positive rank. Sum against $`\widehat W(n)`$. The two tails above $`q/2`$ are $`O_E(\log q/q)`$ using $`|S(a/q)|\ll_E\log q`$ and bounded Fourier coefficients of $`T`$. Thus
```math
q^{-1}\sum_{a=0}^{q-1} S(a/q)W(a/q)
                  =\langle T,W\rangle+O_{E,\epsilon}(q^{-1/4+\epsilon}).
```
Truncating $`W`$ to the first $`q`$ terms costs $`O_E(q^{-1}\log^{d+1}q)`$ in this expression by the derivative bound. Drop each $`w(k)`$ by the zero frequency. In the resulting sum over $`0\le n<q^2`$ the terms with $`n\le m`$ vanish. Extending the upper endpoint to $`q^2+m`$ costs $`O_E(q^{-1}\log^{d+1}q)`$. This proves (1).

## 3. Two fractional linear functions

For $`m<n\le m+q^2`$, $`q\nmid n`$, take
```math
U(n)=\frac{(d!\,q^4+1)n}{d!\,q^4 n-2q^3+1},
              \qquad Y(n)=\frac{(q+1)n}{qm+1}.
```
These are positive rational $`q`$-units for all large $`q`$, both reducing to $`n`$. All numerators and denominators are $`O_r(q^6)`$. The tensor
```math
\mathcal J_q=q^2\sum_n D S(n/q)\, U(n)\otimes Y(n)^{\otimes d}
                  \in(\mathbb Z_{(q)}^\times)^{\otimes r}
```
with this summation range satisfies
```math
\boxed{\begin{aligned}
      \operatorname{red}_q^{\otimes r}\mathcal J_q
            &=\sum_{a=1}^{q-1}D S(a/q)\,a^{\otimes r}=\mathcal S_q,\\
      \frac{l^{\otimes r}(\mathcal J_q)}{qD}
            &=C_E/\Omega_E+O_{E,\epsilon}(q^{-1/4+\epsilon}),
                 \qquad l(x)=\log|x|.
 \end{aligned}}                                                     \tag{4}
```
Indeed each nonzero residue occurs $`q`$ times and the resulting scalar $`q^3`$ acts as one on a group killed by $`q-1`$. On the real side, uniformly in the summation range,
```math
\begin{aligned}
  q\log U(n)&=\frac{2}{d!\,n}+O_r\!\left(q^{-3}+\frac{1}{qn^2}\right),\\
  \log Y(n)&=\log(n/(qc))+O_E(1/q).
 \end{aligned}
```
The first line follows on writing $`\log U`$ as the difference of the logarithms of $`1+1/(d!\,q^4)`$ and $`1-(2q^3-1)/(d!\,q^4 n)`$. The second uses $`m=qc+O(1)`$. Since $`n\gg_E q`$, the total error when inserting these estimates is $`O_E(q^{-1}\log^{d+2}q)`$. Apply (1).

## 4. The resulting comparison over the rationals

Assume rank equality and finite Sha and use $`g_E=\#\mathrm{Ш}(E)\prod_p c_p/|E(\mathbb Q)_{\rm tors}|^2`$. With the fixed normalization $`b`$ of [`rational.md`](rational.md),
```math
\frac1q l^{\otimes r}
       \left(\frac{\mathcal J_q}{D}
                 -\frac{g_E}{(-b)^r}\mathcal W_q\right)
       =\frac{C_E}{\Omega_E}-g_E\operatorname{Reg}_E
                             +O_E((\log q)^{-1/2}).                \tag{5}
```
One can clear the fixed rational coefficients before any reduction. Both terms are made from ordinary rational numbers, with a single ordinary absolute logarithm in every slot. The finite reductions give the modular symbols and normalized Frobenius regulator separately. Equation (5) does not assert vanishing of the limit.

Even the linear fractional shape alone is insufficient. Replacing $`2q^3`$ in $`U`$ by $`tq^3`$ for any fixed integer $`t`$ preserves every reduction and all the size bounds, and multiplies the first real limit by $`t/2`$. The value 2 here was forced by the Fricke change of variables. A valid comparison has to use that normalization.

## 5. Numerical check and endpoint variant

The companion program [`fricke-check.cc`](../checks/fricke-check.cc) reconstructs the discrete symbols by continued-fraction paths and compares (1) and (4) with an integral on the positive imaginary axis. The path reduction at these prime levels is detailed in [`finite-tests.md`](finite-tests.md). For large $`q`$ it groups the terms by residue and uses Euler–Maclaurin on the tail of each progression after its first 20 blocks. For the rational lift, expand the logarithm of the denominator as a power series in $`1/(k+a/q)`$ on those tails. The accelerated values agreed within $`10^{-11}`$ with direct summation for the test primes through 1009. The following are floating point comparisons, without certified quadrature error.

| $`N`$ | $`q`$ | Sharp sum (1) | Rational lift (4) | Integral reference |
|---:|---:|---:|---:|---:|
| 389 | 4001 | 0.140444504 | 0.142107780 | 0.152460178 |
| 389 | 100003 | 0.149642547 | 0.149670946 | 0.152460178 |
| 389 | 1000003 | 0.150375702 | 0.150377190 | 0.152460178 |
| 5077 | 4001 | 0.353285283 | 0.354398012 | 0.417143559 |
| 5077 | 100003 | 0.403365023 | 0.403519800 | 0.417143559 |
| 5077 | 1000003 | 0.427459469 | 0.427477178 | 0.417143559 |

At rank one $`W`$ instead has bounded variation with a finite jump. Equations (1) and (4) still hold by replacing $`W`$ in the sampling argument by its Fejér mean of order $`\lfloor q/2\rfloor`$. Indeed a translate by $`h`$ changes the mean absolute value of the grid differences by at most $`(|h|+1/q)\operatorname{Var}(W)`$ for $`|h|\le1/2`$, since at most $`q|h|+1`$ grid arcs cross any point of the variation measure. Integrating this bound against the Fejér kernel gives $`O_E(\log q/q)`$ by its usual bound $`O(\min(q,1/(qh^2)))`$. The Fourier coefficient sum for the approximant now costs $`O_E(\log q)`$, absorbed by $`\epsilon`$. The pairing error is $`O_{E,\epsilon}(q^{-1/2+\epsilon})`$ by $`|\widehat W(n)|\ll_E1/|n|`$ and the coefficients of $`T`$. The endpoint substitution is valid by continuity of the primitive and integration by parts, with the jump included. The discrete convention at the jump affects the estimate by at most $`O_E(\log q/q)`$ for any fixed finite choice.

More generally, in (1) one may replace the power $`\log^d(n/(qc))`$ by any fixed monic polynomial in that logarithm of degree $`d`$ and parity $`d`$. All lower terms have zero limiting pairing by the corresponding coefficients in (2), and the bounded-variation argument covers a constant term. Thus the first nonzero Mellin coefficient is insensitive to these lower terms.
