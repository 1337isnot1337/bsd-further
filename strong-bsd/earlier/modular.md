# Interpolation by heights on twists

> Early calculation, unreviewed. The uniform first-moment input needs a separate check. See the [twist argument](../notes/twists.md) and [truncation](../notes/truncation.md).

I obtain an archimedean interpolation formula for the leading coefficient in arbitrary rank, using **positive weighted averages of genuine rank-one Néron–Tate heights**. There is a corresponding interpolation by exact congruences of modular symbols at increasing augmentation depth.

I do not obtain the identification with the determinant of $`E(\mathbb Q)`$. I can locate the missing arithmetic comparison precisely. I also obtain an obstruction to recovering the answer from the usual degree-$`r`$ augmentation congruences.

The results below are deductions from the supplied hypotheses and established theorems. I make no claim of priority.

## 1. An archimedean interpolation theorem

Write
```math
L^*(E,1)=\frac{L^{(r)}(E,1)}{r!},\qquad
r=\operatorname{rank}E(\mathbb Q)\geq 2,
```
and let $`N`$ and $`w`$ denote the conductor and root number of $`E`$.

For an elliptic curve $`A/\mathbb Q`$, put
```math
C(A)=
\frac{\#\mathrm{Ш}(A/\mathbb Q)\prod_p c_p(A)}
{\#A(\mathbb Q)_{\rm tors}^{\,2}}.
```

All periods below are full real periods for minimal Néron differentials.

Choose a prime $`\ell>3`$ with
```math
\ell\equiv-1\pmod{8N}.
```
For $`j=0,1`$, define
```math
\delta_j=
\begin{cases}
1& w=(-1)^j,\\
-\ell&w\ne(-1)^j,
\end{cases}
\qquad F_j=E^{(\delta_j)}.
```
Thus $`F_j`$ has root number $`(-1)^j`$. Define the explicit correction
```math
B_j=\prod_{p\mid\delta_j} L_p(E,1),
```
with an empty product equal to one.

The auxiliary negative twist allows all subsequent varying characters to be even quadratic characters, hence characters of finite real abelian extensions.

### The averaging measures

Fix a nonnegative smooth function $`\Phi`$ supported in $`(1,2)`$ with integral one. As $`X\to\infty`$, set
```math
Y=\log\log X,\qquad
t=(\log Y)^{-1/2},\qquad Z=t^{-1}.
```

For $`F=F_j`$, consider positive squarefree integers $`D`$ satisfying
```math
D\equiv1\pmod{8N_F},
\qquad
(D,\prod_{p\leq Y}p)=1.
```

Give such $`D`$ weight
```math
W_{j,X}(D)=\Phi(D/X)
\prod_{\substack{p\leq Y\\p\nmid2N_F}}
(1+x_p\chi_D(p)),
```
where
```math
x_p=
\begin{cases}
\chi_{\delta_j}(p)&p\leq Z,\\
\chi_{\delta_j}(p)p^{-t}&Z<p\leq Y.
\end{cases}
```

These weights are nonnegative. Write $`\mathbb E_{j,X}`$ for expectation after normalization by their sum.

An important feature is that, on the support of these measures,
```math
\chi_{\delta_jD}(p)=1
```
eventually for every fixed prime $`p\nmid\delta_j`$. Thus the twisting characters approach the trivial character at every fixed unramified prime.

**Theorem.** Under the supplied RH hypotheses,
```math
\boxed{
L^*(E,1)=
\lim_{X\to\infty}
\frac{B_j}{2t^r(\log X)^j}
\mathbb E_{j,X}
\left[L^{(j)}(F_j^{(D)},1)\right]
}
\tag{1}
```
for both $`j=0`$ and $`j=1`$.

The weights involve neither the unknown leading coefficient nor the Mordell–Weil regulator.

Applying the supplied rank-zero and rank-one BSD formulas gives two arithmetic versions.

For rank zero,
```math
\boxed{
L^*(E,1)=
\lim_X\frac{B_0}{2t^r}
\mathbb E_{0,X}
\left[
\mathbf1_{\operatorname{rank}A_D=0}
\Omega_{A_D}C(A_D)
\right],
}
\tag{2}
```
where $`A_D=F_0^{(D)}`$.

For rank one, let $`P_D`$ generate the full free lattice of $`A_D=F_1^{(D)}`$ whenever its rank is one. Then
```math
\boxed{
L^*(E,1)=
\lim_X\frac{B_1}{2t^r\log X}
\mathbb E_{1,X}
\left[
\mathbf1_{\operatorname{rank}A_D=1}
\Omega_{A_D}C(A_D)\widehat h_{A_D}(P_D)
\right].
}
\tag{3}
```

The height in (3) is the actual real canonical height, with the normalization of the BSD regulator.

Higher-rank exceptional twists contribute exactly zero to the relevant analytic average. The density-one hypothesis is consequently unnecessary for these identities.

## 2. Proof of the interpolation theorem

I include the analytic argument because the transition from finite characters to a real leading coefficient is the essential point.

### 2.1. A uniform weighted first moment

Fix $`F=F_j`$. Write
```math
L(F,s)=\sum_{n\geq1}a_n n^{-s},
\qquad \lambda(n)=a_n/\sqrt n,
\qquad H=\frac{\sqrt{N_F}}{2\pi}.
```

Define
```math
V_j(y)=\frac1{2\pi i}
\int_{(2)}\Gamma(1+s)y^{-s}\frac{ds}{s^{j+1}}.
```
In particular,
```math
V_0(y)=e^{-y},\qquad
V_1(y)=\int_y^\infty e^{-u}\frac{du}{u}.
```

The completed functional equation, with sign $`(-1)^j`$, gives the exact identity
```math
L^{(j)}(F^{(D)},1)=
2\sum_{n\geq1}
\frac{\lambda(n)\chi_D(n)}{\sqrt n}
V_j\left(\frac n{HD}\right).
\tag{4}
```

For $`j=1`$, the possible derivative of the conductor and gamma factors multiplies the vanishing central value. Thus the left side really is the derivative of the uncompleted $`L`$-function.

Put
```math
M=8N_F\prod_{\substack{p\leq Y\\p\nmid2N_F}}p.
```

For good primes define
```math
U_p(s)=\sum_{k\geq0}
\lambda(p^{2k})p^{-2k(1/2+s)},
```
```math
T_p(s)=\sum_{k\geq0}
\lambda(p^{2k+1})p^{-(2k+1)(1/2+s)}.
```

The diagonal Euler product is
```math
\begin{aligned}
\mathcal B_X(s)
={}&\prod_{p\mid2N_F}L_p(F,1+s)\\
&\times
\prod_{\substack{p\leq Y\\p\nmid2N_F}}
\bigl(U_p(s)+x_pT_p(s)\bigr)\\
&\times
\prod_{p>Y}
\left(1+\frac p{p+1}(U_p(s)-1)\right).
\end{aligned}
\tag{5}
```
Here and below $`X`$ is sufficiently large that every bad prime is below $`Y`$.

I claim that, for some fixed $`c>0`$,
```math
\frac12\mathbb E_{j,X}L^{(j)}(F^{(D)},1)
=
\operatorname*{Res}_{s=0}
\frac{\Gamma(1+s)(HX)^s\Phi_s\mathcal B_X(s)}
{s^{j+1}}
+O_F(X^{-c}),
\tag{6}
```
where
```math
\Phi_s=\int_0^\infty\Phi(u)u^s\,du.
```

The estimate remains uniform if additional primes up to $`\sqrt{\log X}`$ are included in the coprimality condition with zero character bias.

#### Justification of the error term

Here are details sufficient to keep track of the required uniformity.

Work first in one invertible residue class $`D=a\bmod M`$. Expand squarefreeness by
```math
\mu^2(D)=\sum_{b^2\mid D}\mu(b).
```

Truncate at $`b\leq X^{1/100}`$. The omitted contribution to the unnormalized first moment is
```math
O(X^{99/100+o(1)}).
```

Indeed, the supplied elliptic RH gives the conductor-aspect Lindelöf bound on every fixed line strictly to the right of the central line. Applied to the Mellin integral in (4), this bounds the smoothed sum for an imprimitive quadratic character by $`X^{o(1)}`$. Removing the Euler factors attached to its square part costs $`X^{o(1)}`$. There are $`O(X^{99/100})`$ omitted pairs $`(b,D)`$, counted with multiplicity.

For clarity, the Lindelöf implication here follows from the zero-free half-plane, the polynomial conductor bound supplied by the functional equation, Borel–Carathéodory applied to the analytic logarithm, and the three-circles theorem between a right-hand absolute-convergence line and any fixed line to the right of the critical line.

For the remaining $`b`$, write
```math
D=b^2k,\qquad n=um,
```
where $`u`$ is supported on primes dividing $`M`$ and $`(m,M)=1`$.

Poisson summation in $`k`$, restricted to $`k=c\bmod M`$, produces the quadratic Gauss sums
```math
G_m(h)=\sum_{v\bmod m}\left(\frac vm\right)e(hv/m).
```
Apart from unit-modulus periodic factors, the resulting terms have the shape
```math
\frac{X}{b^2M}
\frac{\lambda(u)}{\sqrt u}
\frac{\lambda(m)}m
\frac{G_m(h)}{\sqrt m}
\widehat f_{um}\left(\frac{hX}{b^2Mm}\right),
\tag{7}
```
where
```math
f_n(v)=\Phi(v)V_j(n/(HXv)).
```

For $`h=0`$, the Gauss sum vanishes unless $`m`$ is a square, in which case it is $`\varphi(m)`$. Summing the squarefree sieve factor gives
```math
\frac{\varphi(m)}m
\prod_{p\nmid Mm}(1-p^{-2})
=
\prod_{p\nmid M}(1-p^{-2})
\prod_{p\mid m}\frac p{p+1}.
\tag{8}
```

This explains the factor $`p/(p+1)`$ in (5).

For completeness, consider the nonzero frequencies. Rapid decay allows restriction to
```math
um\leq X^{1.01},
\qquad
\frac{|h|X}{b^2Mm}\leq X^{0.01}.
```
Consequently
```math
|h|\leq X^{0.04+o(1)}.
```

Write $`m=lv`$, with $`l`$ supported on primes dividing $`h`$. The elementary prime-power Gauss sum formulas show that nonvanishing requires
```math
l\mid h^2,\qquad v\text{ squarefree},\qquad (v,h)=1.
```

Quadratic reciprocity and the squarefree Gauss sum evaluation turn the dependence on $`v`$, apart from its Hecke coefficient and smooth weight, into a bounded periodic function of period dividing $`4M|h|`$. The remaining Gauss factor has absolute value at most $`\sqrt l`$ after the normalization in (7).

The cancellation estimate needed here is
```math
\sum_{v\leq V}
\mu^2(v)\mathbf1_{(v,Q)=1}\lambda(v)e(\alpha v)
\ll_{\epsilon,F} V^{1/2+\epsilon}Q^\epsilon,
\tag{9}
```
uniformly in $`\alpha`$.

One proof begins with the elementary uniform bound
```math
\sum_{n\leq V}\lambda(n)e(\alpha n)
\ll_F \sqrt V\log(2V).
```
It follows from boundedness of $`y|f_F(z)|`$ and Fourier extraction with the Dirichlet kernel, followed by partial summation. To impose the squarefree and coprimality restrictions, convolve with the Euler product whose local factors at $`p\nmid QN_F`$ are
```math
(1+\lambda(p)z)(1-\lambda(p)z+z^2).
```
The linear coefficient vanishes. The resulting convolution coefficients are absolutely summable with weight $`n^{-1/2-\epsilon}`$, at cost $`O_\epsilon(Q^\epsilon)`$. The finitely many bad factors are harmless. This proves (9).

Expanding the periodic function into additive characters costs at most $`4M|h|`$. On each relevant dyadic interval $`v\asymp V`$,
```math
V\geq X^{0.89-o(1)}.
```
Partial summation in (9) therefore gains $`V^{-1/2}`$ against the factor $`1/v`$ in (7).

Summing $`b,h,l,u`$ gives an error bounded by
```math
X^{1+0.04+0.04-0.445+o(1)}.
```
Here the $`u`$-sum costs $`X^{o(1)}`$, since
```math
\prod_{p\mid M}(1-p^{-1/2})^{-2}=X^{o(1)}.
```
The $`l`$-sum also costs $`X^{o(1)}`$, using $`l\mid h^2`$.

These estimates apply uniformly to the residue classes under consideration, because $`M=X^{o(1)}`$, even with the additional primes allowed above.

Finally, averaging the zero frequency over residue classes with the indicated weights replaces odd powers of each small-prime character by $`x_p`$ and even powers by one. The elementary squarefree count supplies the same normalization as (8).

This establishes the diagonal Mellin integral associated with (5), with a power-saving error.

### 2.2. Evaluating the diagonal

At good primes write the normalized Satake parameters as $`\alpha_p,\beta_p`$, with $`\alpha_p\beta_p=1`$. Then, for $`z=p^{-1/2-s}`$,
```math
U_p(s)=
\frac{1+z^2}
{(1-\alpha_p^2z^2)(1-\beta_p^2z^2)}.
```

In particular,
```math
U_p(s)=
L_p(\operatorname{Sym}^2 F,1+2s)
(1-p^{-2-4s}).
```

The extra factor $`p/(p+1)`$ changes the large-prime Euler product by an absolutely convergent product near $`s=0`$. The established analytic continuation of the symmetric-square $`L`$-function consequently permits shifting the diagonal integral to $`\Re s=-1/8`$.

The small-prime factors cost $`X^{o(1)}`$ on that line. The gamma factor supplies vertical decay. This proves (6).

Taking residues gives
```math
\frac12\mathbb E_{0,X} L(F^{(D)},1)
=\mathcal B_X(0)+O(X^{-c})
\tag{10}
```
and
```math
\begin{aligned}
\frac12\mathbb E_{1,X}L'(F^{(D)},1)
={}&\mathcal B_X(0)\log X+\mathcal B'_X(0)\\
&+\bigl(\log H-\gamma+\Phi'_0\bigr)\mathcal B_X(0)
+O(X^{-c}).
\end{aligned}
\tag{11}
```

The elementary local formulas also give
```math
\frac{\mathcal B'_X(0)}{\mathcal B_X(0)}
=O_F(1+\sqrt Y\log Y).
\tag{12}
```

In particular the extra terms in the derivative average are negligible relative to its main term.

### 2.3. The archimedean comparison

The significant comparison is
```math
\boxed{\mathcal B_X(0)\sim B_j^{-1}L(E,1+t).}
\tag{13}
```

To prove it, write $`\lambda_E(p)=a_p(E)/\sqrt p`$.

For $`Z<p\leq Y`$ outside the fixed bad primes, the small-prime local factor in (5) is
```math
1+\frac{\lambda_E(p)p^{-t}}{\sqrt p}
+\frac{\lambda_E(p^2)}p+O(p^{-3/2}).
```

On the other hand,
```math
L_p(E,1+t)=
1+\frac{\lambda_E(p)p^{-t}}{\sqrt p}
+\frac{\lambda_E(p^2)p^{-2t}}p+O(p^{-3/2}).
```

The logarithmic difference is therefore
```math
(1-p^{-2t})\frac{\lambda_E(p^2)}p+O(p^{-3/2}).
\tag{14}
```

The supplied symmetric-square RH implies convergence of
```math
\sum_p\frac{\lambda_E(p^2)}p.
```
Partial summation shows that the sum of the main terms in (14) tends to zero. The remainder tends to zero as well, since $`Z\to\infty`$.

For $`p\leq Z`$, forcing the local character to equal the target character exactly costs, in logarithms,
```math
O\left(t\sum_{p\leq Z}\frac{\log p}{\sqrt p}\right)
=O(t\sqrt Z\log Z)=o(1).
```

For $`p>Y`$, the unweighted square diagonal contributes a tail tending to one, again by convergence of the symmetric-square prime sum.

The corresponding tail of $`L(E,1+t)`$ tends to one. Indeed, elliptic RH gives
```math
\sum_{p\leq u}\lambda_E(p)\log p
\ll_E \sqrt u\,\log^A(2u)
```
for a fixed $`A`$. The explicit formula gives this estimate directly. Partial summation bounds the linear prime tail by
```math
Y^{-t}\operatorname{poly}(\log Y,t^{-1})=o(1).
```
The higher-order prime tail is controlled by absolute convergence with the same choice of $`t`$, since $`t\log Y\to\infty`$.

At the fixed primes dividing $`\delta_j`$, the twist $`F_j`$ loses the original good Euler factor of $`E`$. This accounts for exactly $`B_j^{-1}`$. All other fixed local factors agree in the limit.

This proves (13).

Finally, weak BSD and the Taylor expansion at $`1`$ give
```math
L(E,1+t)=t^rL^*(E,1)(1+O_E(t)).
```
Combining this with (10)–(13) proves (1), and hence (2) and (3).

**The potentially delicate Euler-product issue is avoided here.** The argument approaches the central point from $`1+t`$, with $`t\log Y\to\infty`$. It requires no assertion about convergence of the unsmoothed central Euler product.

## 3. Exact modular-symbol congruences recover the same limit

The rank-zero side of the interpolation admits an integral group-ring formulation.

Let $`F=F_0`$, and define the normalized plus modular symbol
```math
m_F(x)=
\frac{1}{\Omega_F}
\Re\left(2\pi i\int_{i\infty}^{x}f_F(z)\,dz\right).
```

There exists a fixed positive integer $`b_F`$ with
```math
b_Fm_F(a/D)\in\mathbb Z
```
for all the conductors used above.

This follows from modular parametrization, rationality of the pullback multiple of the Néron differential, and the torsion property of cusp differences. There are only finitely many cusp classes.

Let
```math
G_D=(\mathbb Z/D\mathbb Z)^\times/\{\pm1\},
\qquad I_D=\ker(\mathbb Z[G_D]\to\mathbb Z),
```
and put
```math
\Theta_D(F)=
b_F\sum_{a\in(\mathbb Z/D\mathbb Z)^\times}
m_F(a/D)[\bar a].
```

For a positive fundamental discriminant $`D`$, the quadratic Gauss sum identity gives
```math
\chi_D(\Theta_D(F))
=\frac{b_F\sqrt D}{\Omega_F}L(F^{(D)},1).
\tag{15}
```

Since $`\chi_D`$ takes values in $`\{\pm1\}`$,
```math
\chi_D(I_D^k)\subseteq 2^k\mathbb Z.
\tag{16}
```

Consequently the exact group-ring congruence
```math
\Theta_D(F)\pmod{I_D^k}
```
determines the integer in (15) modulo $`2^k`$.

Fix any $`\eta>0`$ and take
```math
k_X=\left\lceil(1/2+\eta)\log_2 X\right\rceil.
```

The RH Lindelöf bound gives, uniformly for $`X<D<2X`$,
```math
|\chi_D(\Theta_D(F))|
\ll_{F,\epsilon}X^{1/2+\epsilon}.
```
Taking $`\epsilon<\eta`$, its centered residue modulo $`2^{k_X}`$ recovers the exact integer for all sufficiently large $`X`$.

If $`R_D`$ denotes this centered residue, (1) becomes
```math
\boxed{
\frac{L^*(E,1)}{\Omega_E}
=
\frac{B_0\Omega_F}{2b_F\Omega_E}
\lim_X t^{-r}
\mathbb E_{0,X}\left[\frac{R_D}{\sqrt D}\right].
}
\tag{17}
```

Thus the real leading coefficient is recoverable from exact finite augmentation congruences of logarithmically increasing depth.

Equations (3) and (17) also give an explicit mixed-character comparison between integral modular-symbol data and real rank-one heights.

### A depth obstruction

The same argument identifies a limitation.

If instead
```math
k_X\leq (1/2-\eta)\log_2 X,
```
then every centered residue satisfies
```math
t^{-r}\frac{|R_D|}{\sqrt D}
\ll t^{-r}X^{-\eta}\longrightarrow0.
```

Accordingly, direct archimedean averaging of these shallow residues necessarily gives zero, whereas the required leading coefficient is nonzero.

This applies in particular to fixed depth $`r+1`$.

It does not exclude a more sophisticated use of simultaneous congruences and additional arithmetic relations. It excludes the direct lifting procedure at that precision.

## 4. Fixed-depth quadratic projections vanish on almost all of the relevant mass

There is a stronger obstruction than the size estimate.

For a squarefree conductor $`D`$, let
```math
\nu_F(D)=\#\{p\mid D:a_p(F)\equiv0\pmod2\}.
```

I claim
```math
\boxed{
2^{\nu_F(D)}\mid\chi_D(\Theta_D(F)).
}
\tag{18}
```

This is an elementary integral modular-symbol divisibility argument.

For $`p\nmid mN_F`$, the Hecke distribution relation gives
```math
\operatorname{pr}_{mp,m}\Theta_{mp}(F)
=
(a_p(F)-[p]-[p]^{-1})\Theta_m(F).
\tag{19}
```

It follows by summing the modular symbol over the $`p`$ lifts of a residue class and removing the unique nonunit lift.

Let $`S`$ be the primes counted by $`\nu_F(D)`$. Write
```math
\chi_D=\psi\prod_{p\in S}\chi_p,
```
where the $`\chi_p`$ are the individual Legendre characters.

The integer obtained by evaluating the modular symbols against
```math
\psi(a)\prod_{p\in S}(\chi_p(a)-1)
```
is divisible by $`2^{|S|}`$ term by term.

Expand the product. Every proper-subset term descends by (19). Each removed prime contributes a factor
```math
a_p(F)-2\chi(p),
```
which is even. Induction on $`|S|`$ shows that every proper-subset term is divisible by $`2^{|S|}`$. The remaining term proves (18).

Odd intermediate characters simply vanish against the plus symbol.

Now fix any $`K`$. I claim that the proportion of the rank-zero interpolating **mass** carried by conductors with $`\nu_F(D)<K`$ tends to zero.

To see this, take primes
```math
Y<p\leq \sqrt{\log X}
```
splitting completely in the fixed $`2`$-division field $`F[2]`$. For these primes $`a_p(F)`$ is even. Chebotarev and partial summation show that their reciprocal sum tends to infinity.

Partition them into $`K`$ disjoint blocks, each having reciprocal sum tending to infinity.

For a block $`S_i`$, impose the extra condition
```math
(D,\prod_{p\in S_i}p)=1.
```
The uniform first-moment calculation in Section 2 applies. Relative to the original unnormalized $`L`$-weighted mass, this restriction contributes the factor
```math
(1+o(1))
\prod_{p\in S_i}
\frac p{p+1}
\frac{U_p(0)}
{1+\frac p{p+1}(U_p(0)-1)}.
```
Since $`U_p(0)=1+O(1/p)`$, this is
```math
\exp\left(-\sum_{p\in S_i}\frac1p+O\left(\sum_{p\in S_i}p^{-2}\right)\right)(1+o(1))
=o(1).
```

The central values are nonnegative by the supplied rank-zero BSD and weak BSD. A union bound over the $`K`$ blocks proves the claim.

Combining this with (18) gives the following conclusion.

**For every fixed $`K`$, conductors carrying $`1-o(1)`$ of the positive interpolating mass satisfy**
```math
\chi_D(\Theta_D(F))\equiv0\pmod{2^K}.
\tag{20}
```

This explains why the degree-$`r`$ augmentation term is particularly difficult to exploit in an archimedean comparison. The individual quadratic projections at that precision lose essentially all the mass used in (17).

## 5. An independent one-conductor interpolation for the original curve

There is also a direct real interpolation using the original modular symbols of $`E`$, without first passing to an auxiliary twist.

For a prime $`q\nmid N`$, put
```math
S_q(n)=\frac1q\sum_{a=1}^{q-1}
m_E(a/q)\cos(2\pi na/q).
```

Then for fixed $`n`$,
```math
\boxed{
S_q(n)=\frac{a_n(E)}{2n\Omega_E}
+O_{E,\epsilon}(q^{-1/8+\epsilon}).
}
\tag{21}
```

Here is an elementary proof of a sufficient error estimate.

The additive functional equation gives, with $`T>0`$ and $`U=Nq^2/T`$,
```math
\begin{aligned}
2\pi i\int_{i\infty}^{a/q}f_E(z)\,dz
={}&\sum_{m\geq1}\frac{a_m}m
e(ma/q)e^{-2\pi m/T}\\
&+w\sum_{m\geq1}\frac{a_m}m
e(-m\overline{Na}/q)e^{-2\pi m/U}.
\end{aligned}
\tag{22}
```

The first sum in the Fourier average contributes its $`m=n`$ term and an error
```math
O_\epsilon(q^{-1}T^{1/2+\epsilon}).
```

For the second sum one needs a bound for complete Kloosterman sums. Even the elementary bound
```math
\left|\sum_{x\in\mathbb F_q^\times}e((Ax+B/x)/q)\right|
\ll q^{3/4}
```
suffices when $`AB\ne0`$.

Indeed, the fourth moment over $`A,B`$ counts quadruples with equal sums and equal reciprocal sums. For a nonzero common sum the two unordered pairs coincide. For zero common sum there are at most $`(q-1)^2`$ possibilities. The total fourth moment is $`O(q^4)`$, and each nonzero parameter product occurs $`q-1`$ times.

Thus the dual contribution is
```math
O_\epsilon(q^{-1/4}U^{1/2+\epsilon}).
```
Taking $`T=q^{7/4}`$ proves (21). The cases where a Kloosterman parameter vanishes give smaller elementary contributions.

Now set
```math
K_{r,E}(x)=
4\sum_{n\geq1}
V_r\left(\frac{2\pi n}{\sqrt N}\right)
\cos(2\pi nx).
```

The series converges exponentially.

The order-$`r`$ central functional equation gives
```math
L^*(E,1)=
2\sum_{n\geq1}\frac{a_n}n
V_r\left(\frac{2\pi n}{\sqrt N}\right).
```
The lower derivatives vanish by weak BSD, so passing between the completed and uncompleted leading coefficients introduces no lower-order terms.

Using (21) and the exponential decay yields
```math
\boxed{
\frac{L^*(E,1)}{\Omega_E}
=
\lim_{q\to\infty}
\frac1q\sum_{a=1}^{q-1}
m_E(a/q)K_{r,E}(a/q).
}
\tag{23}
```

This is an explicit archimedean functional on the modular-symbol coefficients of one varying real cyclotomic extension.

Moreover, continued-fraction decomposition of a modular-symbol path into unimodular paths gives
```math
|b_E m_E(a/q)|\ll_E\log q.
```
Each unimodular path has one of finitely many values modulo the level, and the Euclidean algorithm supplies $`O(\log q)`$ paths.

Consequently exact coefficientwise congruences modulo
```math
\left\lceil(\log q)^2\right\rceil
```
suffice to recover all the modular symbols in (23) for large $`q`$.

This last observation concerns full coefficientwise information. It is considerably stronger than knowing the leading augmentation class.

## 6. Why the augmentation class alone cannot support this functional

There is a simple algebraic obstruction at a single prime conductor.

Write
```math
G_q=\langle g\rangle,\qquad m=|G_q|=(q-1)/2,\qquad I=(g-1).
```

Every class in $`I/I^{r+1}`$ has an integral representative $`B`$ satisfying
```math
\|B\|_1\leq\sum_{j=1}^r2^j.
\tag{24}
```

To prove this, proceed successively through the graded pieces. Since
```math
g^m=1,
```
the degree-$`j`$ coefficient can be represented modulo $`m`$. If its representative is $`a_j`$, use
```math
(g^{a_j}-1)(g-1)^{j-1}.
```
This has the desired leading coefficient and $`\ell^1`$-norm at most $`2^j`$. Subtract it and continue to the next degree.

There is also a symmetry-preserving version. For $`q\equiv3\bmod4`$, the group $`I/I^{r+1}`$ has odd order. Division by two is therefore possible. If $`\tau`$ denotes the Fricke involution on the group ring and $`A=w\tau A`$, choose a sparse representative of $`A/2`$ and replace it by
```math
B+w\tau B.
```

The resulting representative has the same Fricke symmetry and the same class modulo $`I^{r+1}`$, with norm bounded solely in terms of $`r`$.

For the original curve,
```math
\operatorname{aug}\Theta_q(E)=0
```
because $`L(E,1)=0`$ and the Hecke distribution relation applies.

Hence its fixed-depth class admits these uniformly sparse representatives. But the normalized functional in (23), evaluated on any such representative, is $`O_{E,r}(1/q)`$, whereas its value on the actual modular symbols tends to the nonzero number $`L^*(E,1)/\Omega_E`$.

This proves a limited but rigorous impossibility statement.

The fixed-depth class, even supplemented by augmentation zero, integrality, the coefficient growth bound and Fricke symmetry, does not determine the archimedean functional (23).

The constructed representatives need not satisfy all modular-symbol or interconductor relations. Those extra relations remain a possible source of additional information.

## 7. The exact remaining determinant problem

Let
```math
M=E(\mathbb Q)/E(\mathbb Q)_{\rm tors}
```
and let
```math
\mathscr D_E=(\det_{\mathbb Z}M)^{\otimes2}.
```

For a full lattice basis $`P_1,\ldots,P_r`$, put
```math
\omega_M=(P_1\wedge\cdots\wedge P_r)^{\otimes2}.
```
This is independent of the choice of integral basis.

The real height realization
```math
H_E:\mathscr D_E\otimes\mathbb R\longrightarrow\mathbb R
```
satisfies
```math
H_E(\omega_M)=\operatorname{Reg}_E.
```

The desired derivative zeta element would therefore be
```math
z_E=\frac{L^*(E,1)}
{\Omega_E\operatorname{Reg}_E}\,\omega_M.
```

Strong BSD asserts exactly
```math
z_E=C(E)\omega_M.
\tag{25}
```

The interpolation theorem identifies the real realization of $`z_E`$ by independently defined rank-one arithmetic quantities. To establish (25), the missing comparison can be stated entirely arithmetically as
```math
\boxed{
\begin{aligned}
&\lim_X
\frac{B_1}{2t^r\log X}
\mathbb E_{1,X}
\left[
\mathbf1_{\operatorname{rank}A_D=1}
\Omega_{A_D}C(A_D)\widehat h_{A_D}(P_D)
\right]\\
&\hspace{25mm}=
\Omega_E C(E)
\det\bigl(\langle P_i,P_j\rangle_E\bigr)_{1\leq i,j\leq r}.
\end{aligned}
}
\tag{26}
```

The left side now has a rigorous archimedean interpolation proof. I have no independent proof of (26).

There is a concrete difficulty with attempting to obtain it by ordinary descent. Under the quadratic-twist isomorphism, $`P_D`$ becomes a point
```math
Q_D\in E(\mathbb Q(\sqrt{\delta_1D}))
```
on which the nontrivial automorphism acts by negation. Hence
```math
\operatorname{Tr}_{\mathbb Q(\sqrt{\delta_1D})/\mathbb Q}Q_D=0.
```

For every $`P\in E(\mathbb Q)`$, Galois invariance of the canonical height gives
```math
\langle P,Q_D\rangle_E
=\langle P,-Q_D\rangle_E=0.
```

Thus these rank-one height lines are orthogonal to the target Mordell–Weil space. The increasing local agreement of their characters with the trivial character does not supply convergence of their generators into that space.

A valid completion would need an additional arithmetic mechanism relating the weighted mass of these orthogonal height lines to the covolume of the invariant lattice. Neither finite $`\mathrm{Ш}`$, weak BSD, nor the available finite augmentation congruences provide that mechanism in the argument above.

## 8. Circularity check and conclusion

The argument establishes the following without invoking high-rank strong BSD.

- A positive real interpolation of the arbitrary-rank leading coefficient by rank-zero BSD quantities.
- A positive real interpolation of the same coefficient by rank-one canonical heights and their full BSD factors.
- Recovery through exact modular-symbol augmentation congruences of increasing depth.
- A one-prime-conductor archimedean modular-symbol functional.
- Two obstructions to extracting that functional through fixed-depth congruences alone.

The regulator of $`E`$ enters only in Section 7, when stating the missing determinant comparison. It was not used in the interpolation proof.

**My strongest step is equation (3).** It supplies an actual archimedean height interpolation with explicit positive weights approaching the trivial character locally. The remaining gap is the arithmetic equidistribution or determinant identity (26). Given the preceding theorem, that identity is equivalent to the desired unrestricted strong BSD formula, so treating it as an assumption would be circular.
