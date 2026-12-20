# Relative top coefficients under operator perturbations

This is an operator extension of the top-coefficient calculation in §§10 and 12 of [`modes.md`](modes.md) and [`genus.md`](genus.md) respectively. It concerns the possible arithmetic comparison. It does not construct an arithmetic operator with the required properties.

## 1. Statement

Let $`0<\nu_1\le\nu_2\le\cdots`$ be the positive noncentral ordinates of an elliptic completion, with multiplicities. Assume the real-ordinate hypothesis and the ordinary zero count $`N(x)\sim c x\log x`$ with $`c>0`$. In fact the argument only uses this count. On the Hilbert space with orthonormal basis indexed by this list, set
```math
H=\operatorname{diag}(\nu_j^{-2}),\qquad W_s=s^2H(I+s^2H)^{-1}.
```
For any positive trace-class operator $`A`$ write
```math
P_n(A)=n!\,[z^n]\det(I+zA).
```
In particular $`P_n(H)`$ is the expression for the section rank in (8) of the modes note. No similar geometric realization for arbitrary $`A`$ is assumed.

Let $`B=I+K\ge0`$ be a bounded self-adjoint operator and $`A=H^{1/2} B H^{1/2}`$. Suppose that just one weighted trace has a finite limit,
```math
\operatorname{Tr}(W_s K)\longrightarrow \tau
                       \qquad(s\to\infty).                         \tag{1}
```
No absolute summability of the diagonal or compactness of $`K`$ is needed in this hypothesis. Then
```math
\boxed{\displaystyle
       \lim_{n\to\infty}\frac{P_n(A)}{P_n(H)}
       = e^\tau
       \begin{cases}
          \det_2(I+K), & K\ \text{Hilbert--Schmidt},\\
          0,&\text{otherwise}.
       \end{cases}}                                                \tag{2}
```
Here $`\det_2(I+K)=\prod_j(1+\lambda_j)e^{-\lambda_j}`$ for the eigenvalues of a self-adjoint Hilbert–Schmidt $`K`$, with zero value if $`-1`$ occurs. In particular if the relative limit is positive it forces $`K`$ to be Hilbert–Schmidt and $`B`$ to be bounded below by a positive scalar. If $`\tau\le0`$, the limit is at most one and equality forces $`K=0`$.

## 2. Determinants on the positive axis

Put $`D_s=W_s^{1/2} K W_s^{1/2}`$, which is trace class at each finite $`s`$. Its spectrum is in $`(-1,\|K\|]`$ since $`I+D_s\ge I-W_s>0`$ with a strictly positive lower bound at fixed $`s`$. Factoring on both sides by $`(I+s^2H)^{1/2}`$ gives
```math
\frac{\det(I+s^2 A)}{\det(I+s^2 H)}
       =\det(I+D_s)=\exp(\operatorname{Tr}(W_sK))\,\det_2(I+D_s). \tag{3}
```
For Hilbert–Schmidt $`K`$ the matrices $`D_s`$ converge in that ideal to $`K`$, by the squared-entry sum. Hence the last factor converges to $`\det_2(I+K)`$. For example, this follows by finite-rank approximation and the power series for $`(I+D_s)e^{-D_s}-I`$, which converges in trace norm and starts in degree two.

For $`-1<x\le\|K\|`$, $`x-\log(1+x)\ge x^2/(2(1+\|K\|))`$, by integration. Thus
```math
\det_2(I+D_s)\le
             \exp(-\|D_s\|_{\rm HS}^2/(2(1+\|K\|))).
```
If $`K`$ is not Hilbert–Schmidt, monotone convergence of the squared-entry sum gives $`\|D_s\|_{\rm HS}\to\infty`$. This proves (2) for the determinant ratio on the positive axis. Passing to coefficients needs more than that real-axis limit.

## 3. A local estimate at the coefficient saddle

For $`J=H,A`$ let $`Y_J(s)`$ be a sum of independent Bernoulli variables with probabilities $`s^2\lambda/(1+s^2\lambda)`$, one for each eigenvalue $`\lambda`$ of $`J`$. This sum is finite almost surely by summability. Its mean and variance are denoted by $`m_J`$ and $`v_J`$. Then
```math
\Pr(Y_J(s)=n)=\frac{s^{2n}P_n(J)}{n!\det(I+s^2J)}.
```
Let $`s=s_n`$ be the unique solution $`m_H(s)=\operatorname{Tr}W_s=n`$. It exists by strict monotonicity, continuity and unboundedness. The count of ordinates in $`[s,2s]`$ and a dyadic upper bound above $`2s`$ show
```math
n\asymp s\log s,\qquad v_H\asymp n .
```

For either operator the variance gives the general bounds
```math
\sup_k\Pr(Y=k)\ll v^{-1/2},\qquad
   \Pr(Y=k)\sim (2\pi v)^{-1/2}
         \quad\text{if }v\to\infty,\quad |k-m|=o(\sqrt v).       \tag{4}
```
Indeed the characteristic function on $`[-\pi,\pi]`$ has modulus at most $`\exp(-2v\sin^2(t/2))`$ by the Bernoulli product. For $`|t|\le1/4`$ the logarithm of the centered product is $`-vt^2/2+O(v|t|^3)`$, by expanding each centered factor with third absolute moment at most the variance. Fourier inversion and dominated convergence after scaling by $`\sqrt v`$ prove both assertions.

**Variance lower bound for possibly singular $`B`$.** At $`s=s_n`$ the trace condition gives $`\operatorname{Tr}(W_s B)=n+O(1)`$. The contribution outside $`[c_1s,c_2s]`$ in ordinate space is at most $`n/2`$ for large $`n`$ if $`c_1>0`$ is sufficiently small and $`c_2<\infty`$ sufficiently large. Indeed the lower tail is bounded by $`\|B\|N(c_1s)`$, and the upper by the dyadic sum of $`\|B\|s^2/\nu_i^2`$. Choose these constants once, using the counting asymptotic at fixed multiples of $`s`$. In the middle block of dimension $`O(n)`$ the positive compression of $`B`$ therefore has trace at least $`n/3`$. Its norm is at most $`\|B\|`$, so a positive proportion of $`n`$ eigenvalues are bounded below by a fixed positive number. On this coordinate block $`H\ge(c_2s)^{-2}I`$. By the minimax principle the operator $`s^2 A`$ has at least $`c_3 n`$ eigenvalues above a fixed positive threshold. For the compression step one can pull the good subspace back by the inverse of the compressed $`H^{1/2}`$, which exists on this finite block.

On the other hand $`A\le\|B\|H`$, so at most $`N(s\sqrt{\|B\|/M})`$ eigenvalues of $`s^2 A`$ exceed $`M`$. Choose $`M`$ sufficiently large that this number is below $`c_3 n/2`$. Each eigenvalue left in the bounded positive interval contributes a fixed positive lower bound to the variance. Hence $`v_A\gg n`$, with no invertibility hypothesis.

It follows from (4) that the ratio of probabilities at $`n`$ is bounded. Consequently whenever (3) tends to zero, the coefficient ratio tends to zero as well.

## 4. The nonvanishing case

Here $`K`$ is Hilbert–Schmidt and $`B\ge c_0 I`$ for $`c_0>0`$. Set
```math
U=I-W_s,\qquad V=(I+s^2 A)^{-1},\qquad
           V=U^{1/2}(I+D_s)^{-1}U^{1/2}.
```
We have $`I+D_s\ge\min(1,c_0)I`$. Thus $`\|U-V\|_{\rm HS}=O(1)`$, and expanding $`I-(I+D_s)^{-1}`$ to first order leaves a trace-norm error $`O(\|D_s\|_{\rm HS}^2)=O(1)`$. Hence
```math
m_A-m_H=\operatorname{Tr}(U-V)
           =\operatorname{Tr}(U W_s K)+O(1)=o(\sqrt n).
```
For the last bound the diagonal operator $`UW_s/\sqrt n`$ has Hilbert–Schmidt norm at most one and converges weakly to zero in that space by entrywise convergence. Similarly $`\|W_s\|_{\rm HS}\le\sqrt n`$ and $`\|I-V\|_{\rm HS}\le\sqrt n+O(1)`$. The variance is mean minus the squared Hilbert–Schmidt norm of the success-probability operator, so $`v_A-v_H=O(\sqrt n)`$. Now (4) gives a ratio of probabilities tending to one. Combining with (3) proves (2).

## 5. How close would be sufficient?

Keep the arithmetic normalizations $`C,b,d,R,h`$ of [`collision.md`](collision.md). Write $`C_{\rm ar}=bRh/d^2`$, and let $`A_{n,r}(\alpha)`$ be the elementary Mellin moment of §10 of the modes note. If a construction from the arithmetic data supplied $`B`$ with
```math
P_n(H^{1/2}B H^{1/2})\sim A_{n,r}(\alpha)/C_{\rm ar},
```
then (9) there and (2) here would imply, under (1),
```math
\log\frac{C}{C_{\rm ar}}
          =\tau-\sum_j\big(\lambda_j-\log(1+\lambda_j)\big).
```
In particular for $`\tau=0`$ agreement of leading terms would force actual operator equality in those coordinates. A trace-neutral off-diagonal coupling cannot supply a missing positive correction to the logarithm.

There is a weaker sufficient condition using a *family*. For each $`l`$ suppose the top asymptotic for its arithmetic operator is $`A_{n,r}(\alpha)/C_l`$ with $`C_l\to C_{\rm ar}`$, $`B_l\ge c I`$ for a common $`c>0`$, and $`\tau_l\to0`$. Then
```math
|\log(C/C_l)|\le|\tau_l|+
             \frac{\|B_l-I\|_{\rm HS}^2}{2\min(1,c)}.
```
This follows by integrating $`x/(1+x)`$ on the eigenvalue intervals. Thus vanishing Hilbert–Schmidt error suffices with no control of the trace *norm*. Conversely, if the $`B_l`$ are uniformly bounded and $`C=C_{\rm ar}`$, (2) and the lower bound in §2 force that error to vanish. Constructing such arithmetic operators and proving their asymptotics remain open.

**Model checks.** I took 16,384 ordinates $`\nu_j=j/\log(j+2)`$, $`j\ge1`$. For $`K`$ I took successive symmetric two-by-two blocks with zero diagonal and off-diagonal $`k_j`$ on indices $`2j-1,2j`$. This makes the weighted trace exactly zero. With $`a=s_n^2/\nu_{2j-1}^2,\ b=s_n^2/\nu_{2j}^2`$ I multiplied the polynomials $`1+(a+b)z+ab(1-k_j^2)z^2`$, normalizing each at $`z=1`$ and tracking the determinant ratio separately. The numbers are the coefficient ratios at the indicated truncation.

| $`n`$ | $`k_1=0.6`$ only | $`k_j=0.6/\sqrt j`$ | $`k_1=1`$ only |
|---:|---:|---:|---:|
| 8 | 0.80753149 | 0.75707695 | 0.46536524 |
| 32 | 0.67542981 | 0.46247836 | 0.09841615 |
| 128 | 0.64436748 | 0.26304111 | 0.01213190 |
| 512 | 0.64042494 | 0.15129399 | 0.00118040 |

The corresponding infinite-model predictions are $`0.64,0,0`$. The second perturbation fails square summability. The third has a kernel in $`B`$. The floating-point checks concern a model spectrum only.
