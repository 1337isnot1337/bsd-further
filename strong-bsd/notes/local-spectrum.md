# An exact two-dimensional calculation for the angular operator

This note combines the affine identity in §1 of [`joint-reflections.md`](joint-reflections.md) with the positive operator from [`ideal-reflections.md`](ideal-reflections.md). At every odd good prime the positive eigenfunction and eigenvalue have elementary formulas throughout the interval $`0<s<1/2`$.

## 1. The quadratic equation

Take any degree-two pencil with good smooth reduction of the double cover at the odd prime $`p`$. Use
```math
z=p^{-s},\quad z'=p^{s-1},\quad R=z'/z,\quad
   \beta=\frac{1-z^2}{1-(z')^2},\quad
   W_s=H_s/H_{1-s},\quad
   D_s=P_0+\beta\sum_{j\ge1}R^j(P_j-P_{j-1}),\quad
   K_s f=D_s(W_s f).
```
The prime is suppressed. The expectation $`P_0`$ uses projective probability, and $`P_j`$ is conditional expectation modulo $`p^j`$. Set
```math
T=\frac{(1+R)(1-p^{-1})^2-(a_p z/p)(1-R)^2}{(1-(z')^2)^2},
             \qquad D=\beta^2 R .
```
The following identities hold, with the reciprocal of $`W_s`$ extended by zero on the branch directions:
```math
\boxed{\quad D_s W_s=T-D/W_s,\qquad
          K_s(1/W_s)=1 .\quad}                                    \tag{1}
```
Let $`\nu_+>\nu_-`$ be the roots of
```math
\nu^2-T\nu+D=0.                        \tag{2}
```
Then
```math
\boxed{\displaystyle
             \nu_p(s)=\nu_+,\qquad
        g_{p,s}=\frac{1-\nu_-/W_s}{1-\nu_-\langle1/W_s\rangle}.}      \tag{3}
```
The denominator uses $`\langle1/W_s\rangle`$ for the projective mean. The value of $`g`$ is strictly positive. The eigenfunction for the smaller root is $`1-\nu_+/W_s`$. These need not exhaust the spectrum of the full operator.

## 2. Proof

For an integral primitive direction $`v`$, let $`r_j(v)`$ count square roots of the pencil discriminant modulo $`p^j`$, and put $`r_0=1`$. Then
```math
H_s=1+\sum_{j\ge1}(r_j-r_{j-1})z^j,\qquad
             \mu_s=\langle H_s\rangle=1-\frac{a_p z}{p+1}.
```
The root presentation follows either from cyclic quotients of ideals or the quadratic formula for $`H_s`$. The average of $`r_1`$ is $`n_p/(p+1)`$. The average over lifts at the next level equals the old count by smoothness of the cover as a curve, since every point has $`p`$ lifts and every direction has $`p`$ lifts. Thus the first increment minus its mean lies in depth one, and each later increment lies in exactly its indicated depth space. For each real $`s>0`$ the series is absolutely convergent in $`L^1`$, by the bound on the mean counts. Applying $`D_s`$ takes $`z`$ to $`Rz=z'`$ in all the nonconstant pieces and gives
```math
D_s H_s=\mu_s+\beta(H_{1-s}-\mu_{1-s}).             \tag{4}
```

Put $`C_1=(1-(z')^2)/(1-R)`$, $`C_0=-\beta R C_1`$. The finite geometric sum in $`H_s`$, including the ramified terminal term $`(1-z^2)/(1-\chi z)`$, gives
```math
H_s=C_0+C_1 W_s,\qquad
                H_{1-s}=C_1+C_0/W_s .
```
These are the affine formulas of the joint reflections note. Substitute in (4) and use $`D_s1=1`$ to find
```math
D_s W_s=\beta(1+R)+\frac{\mu_s-\beta\mu_{1-s}}{C_1}
                            -\frac{\beta^2R}{W_s}.
```
The constant simplifies to $`T`$ by $`Rz=z'`$, $`zz'=1/p`$. This proves (1). In particular the span of $`1,1/W_s`$ is invariant, with matrix
```math
\begin{pmatrix}T&1\\-D&0\end{pmatrix}.
```
The two functions are independent. If there is a branch residue, its lifts have varying index. Otherwise the two signs must both occur by Hasse. The operator maps continuous functions to continuous functions by uniform convergence, since for fixed $`p,s`$ the conditional means of $`W_s`$ are $`O_{p,s}(p^{(1/2-s)j})`$, by summing the geometric tails in simple-root disks. On any compact subinterval of $`0<s<1/2`$ the resulting series for $`D_s(W_s f)`$ converges in operator norm. Thus the identities agree with the continuous representatives at branch directions too.

To see the positivity, set $`x=p^{1/2-s}>1,\ t=x+x^{-1},\ \lambda=p^{-1},\ a=a_p/\sqrt p`$. Direct substitution gives
```math
\frac{T}{\beta\sqrt R}
          = t+\frac{\lambda(t^2-4)(t-a)}
                        {(1-\lambda x^2)(1-\lambda/x^2)}
                      > t>2
```
by Hasse. The product of the roots being $`\beta^2 R`$, this gives $`\nu_+>\beta`$ and $`0<\nu_-<\beta R`$. The minimum over the three quadratic types and nonnegative order indices is bounded below by
```math
W_s\ge\beta\frac{1+z'}{1+z}>\beta R .
```
Hence the claimed positive eigenvector is bounded below by a strictly positive number for fixed $`p,s`$. The eigenvector equations follow directly from (1)–(2). Since the coefficients of $`D_s`$ in the conditional averages are positive, comparison with this vector in the weighted supremum norm shows that the spectral radius is $`\nu_+`$. The nonzero full-mean coefficient forces uniqueness up to scalar of the positive eigenvector by comparison at a maximum. This proves (3).

## 3. Consequences

The formula for $`T`$ gives $`\nu_+(0)=(n_p/p)/(1+p^{-1})^2`$ by continuity. Also $`T=1+R-a_p z/p-2/p+O(p^{-3/2+4\epsilon})`$ and $`D=(1-z^2)^2R+O(p^{-3+4\epsilon})`$ for $`0<s<\epsilon=1/32`$, uniformly for all sufficiently large good primes. Since the large root is $`T-D/T+O(D^2)`$, its first correction uses $`R(2z^2-z^4)=(2-z^2)/p`$. This gives
```math
\nu_+=1-a_p z/p-z^2/p+O(p^{-3/2+4\epsilon}).
```
It recovers the summable estimate required in the product result, independently of the operator perturbation argument. The other end has $`\nu_\pm\to1`$ as $`s\uparrow1/2`$.

There is also a pointwise formula involving the squareclass and the index only. Away from a branch direction put $`k=v_p([\widetilde{\mathcal O}:\mathcal O])`$. Then the unnormalized positive eigenfunction is
```math
1-\frac{\nu_-}{\beta}R^k\frac{1-\chi z}{1-\chi z'} .
```
Consequently its projective mean normalization is computable by a scalar identity:
```math
\langle1/W_s\rangle
                    =\frac{C_1-\mu_{1-s}}{\beta R C_1}.
```
In particular the mean-one normalization in [`split-sign.md`](split-sign.md) can be evaluated without an operator approximation.

I checked the trace, determinant and mean-one eigenfunction on the split unit direction numerically for all odd primes through 251, every integer trace in the Hasse interval and $`s=0.0001,0.01,0.1,0.25,0.4,0.49`$. There were 12,654 cases, including formal traces whether or not realized by a given curve. The maximum absolute differences against the matrix in the basis $`1,H_{1-s}-\mu_{1-s}`$ and equation (2) in the split-sign note were below $`2\cdot10^{-12}`$. These were floating-point consistency checks. The argument above uses exact identities.
