# A relative formula supported on prescribed classes of primes

Research note. This gives an exact expression and a sharp sparsity bound. It does not establish that the expression has the predicted arithmetic value.

Take $`E/\mathbb Q`$ of conductor $`N`$, rank $`r\ge2`$, and put
```math
a=r\bmod2,\qquad q=(r-a)/2,\qquad \eta=(-1)^r.
```
Use the rank, finiteness and elliptic RH results of December and the low-rank formula and twist-density theorem of October as hypotheses. Use the period and height conventions in [`PROGRESS.md`](PROGRESS.md). In particular let $`C_A`$ denote the leading Taylor coefficient at 1 of the uncompleted function, and let $`R_A,t_A,h_A`$ denote the full regulator, torsion order and order of Sha. Set
```math
M_E=\frac{C_E t_E^2}{\Omega_E R_E\prod_p c_p(E)} .
```

**Result.** For every integer $`b\ge1`$, we can express $`M_E^b`$ using the arithmetic invariants of finitely many rank-zero and rank-one twists, the regulator and torsion of $`E`$, a possible ratio of real periods, and a convergent integral. The integral involves only odd powers of primes in a set of density
```math
2^{-2-v_2(bq)}.                           \tag{1}
```
We can exclude any prescribed finite set of primes. When $`N`$ is nonsquare we can remove both periods. The density is optimal for the support of the character weight in a balanced integer combination of this kind, before any additional vanishing of the individual Frobenius traces. Raising to powers of two gives arbitrarily sparse weights.

## 1. Choosing the twists

Write $`d=2+v_2(bq)`$, $`k=d+1`$. Take pairwise coprime nontrivial odd fundamental discriminants $`D_1,\ldots,D_k`$ prime to $`6N`$, with $`\chi_{D_i}(-N)=-1`$ for every $`i`$. We first take them all negative, split at the primes dividing $`6N`$ and the additional primes to be excluded. If $`N`$ is nonsquare, there is another choice. Fix $`p_0\mid N`$ with $`v_{p_0}(N)`$ odd, take $`D_2>0`$ inert at $`p_0`$ and split at the other primes in the list, and leave the conditions on all other discriminants unchanged. This also works at $`p_0=2`$, by using the class 5 modulo 8 for $`D_2`$.

Write $`D_S=\prod_{i\in S}D_i`$, $`E_S=E^{(D_S)}`$ for all subsets of $`\{1,\ldots,k\}`$, with the empty subset giving $`E`$. We can require that
```math
r_S=\frac{1-\eta(-1)^{|S|}}2\quad(S\ne\varnothing),
             \qquad r_\varnothing=r .
```
Indeed choose the $`D_i`$ successively. At each step there are only finitely many fixed previous twists. Each has a zero-density exceptional set of parameters of rank greater than one. Admissible squarefree discriminants have positive density in the chosen sign and residue classes. Avoid the union and impose coprimality to the previous discriminants. The root numbers give the assertion. This uses the argument of lines 100–165 in

[exact-low / build/sections/02-classical.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/02-classical.tex)

No uniform density estimate in the conductors is needed.

## 2. An integer combination

Define coefficients $`m_S`$ by the multilinear polynomial
```math
W(z)=\sum_S m_S\prod_{i\in S}z_i
     =\prod_{i=1}^d(1-z_i)
       \left(b+\left(b-\eta\,\frac{bq}{2^{v_2(bq)}}\right)z_{d+1}\right).
```
The last factor is nonzero at both signs since $`\eta bq/2^{v_2(bq)}`$ is odd. At the all-positive vector both $`W`$ and its first derivatives vanish. At the all-negative vector $`W(-\mathbf1)=4\eta bq`$. Hence
```math
m_\varnothing=b,\qquad
 \sum_S m_S=0,\qquad \sum_{S\ni i}m_S=0,\qquad
 \sum_S m_S r_S=2bq-\eta W(-\mathbf1)/2=0.                     \tag{2}
```
In particular the conductors $`N D_S^2`$ cancel multiplicatively. At a bad prime of $`E`$ all the twists are locally the same, or depend only on membership of 2 in $`S`$ in the second construction. Both contributions cancel by (2). A good prime dividing $`D_i`$ contributes either one or $`\#E(\mathbb F_p)[2]`$ to the component product, depending on membership of $`i`$. In the ramified case this is the $`I_0^*`$ component calculation at $`p\ge5`$, unchanged on scaling the roots of the auxiliary cubic by a unit. Thus
```math
\prod_S\left(\prod_p c_p(E_S)\right)^{m_S}=1.
```

Write $`\Omega^+=\Omega_E`$, and let $`\Omega^-`$ be the integral of the absolute minimal differential over the full anti-real subgroup $`\{P\in E(\mathbb C):\bar P=-P\}`$. Write $`\sigma_i=\operatorname{sgn}D_i`$. The period of $`E_S`$ is $`\Omega^{\operatorname{sgn}D_S}/\sqrt{|D_S|}`$, using superscripts here as sign labels. At primes dividing $`D_S`$ the good short model twists to a minimal model of discriminant valuation six. At the remaining primes the isomorphism over the unramified extension preserves the minimal differential up to a unit, including at 2. Thus the rational correction to the differential scaling has valuation zero everywhere. The real isomorphism gives the full real or anti-real subgroup according to sign. We obtain
```math
\prod_S\Omega_{E_S}^{m_S}
                =(\Omega^+/\Omega^-)^{W(\sigma)/2}.             \tag{3}
```
With $`D_2>0`$, $`W(\sigma)=0`$. With all $`D_i<0`$, $`W(\sigma)/2=2\eta bq`$.

## 3. The integral

For $`p\nmid N`$ put $`A(p^j)=1+p^j-\#E(\mathbb F_{p^j})`$. At an unramified prime put $`w_p=W((\chi_{D_i}(p))_i)`$. At $`p\mid D_i`$ use the same evaluation with a zero in position $`i`$. It is the mean of the evaluations with either sign in that position. Set
```math
T(x)=-2\sum_{\substack{p\nmid N,\ j\ge1\\j\ {\rm odd}}}
    w_p\frac{A(p^j)\log p}{p^j}(x-j\log p)_+,\qquad
 I=\int_0^\infty \frac{T(x)}{x^3}\,dx .                         \tag{4}
```
At every unramified prime the character weight vanishes unless all the first $`d`$ symbols are negative. This set has density $`2^{-d}`$ by independence of the square classes and Chebotarev. At a ramified prime the terms for twists ramified there have trace zero. Even powers always vanish in the combination since at most one coordinate can be zero and all others become positive. Bad primes of $`E`$ contribute zero by (2). The same argument excludes the additional prescribed primes.

Let $`B_A(x)=4\sum_{u>0}(1-\cos ux)/u^2`$ over the positive zero ordinates of $`A`$, with multiplicity. The second primitive in the elliptic explicit formula, or the geometric calculation in §4 of [`spectral.md`](spectral.md), gives
```math
T(x)=\sum_S m_S B_{E_S}(x).
```
Indeed twice the prime triangle for a single curve is $`r_Sx^2+2(\log(2\pi/\sqrt{N D_S^2})+\gamma)x+B_{E_S}(x)-2\sum_{m\ge1}(1-e^{-mx})/m^2`$. Every term other than $`B`$ cancels by (2). This proves boundedness of $`T`$ at infinity. It vanishes on $`0<x<\log 2`$, so (4) is absolutely integrable **after summing the triangles at each $`x`$**. No interchange with an infinite unsmoothed prime sum is needed. Truncating at $`X`$ costs at most $`4X^{-2}\sum_S|m_S|\sum_{u_S>0}u_S^{-2}`$.

By (4) of [`spectral.md`](spectral.md), the linear, gamma and rank corrections also cancel in the logarithms of the leading coefficients. The remaining kernel $`\tfrac12\int_0^s t^2e^{-tx}\,dt`$ tends increasingly to $`1/x^3`$, permitting dominated convergence against $`T`$. Thus
```math
\sum_S m_S\log C_{E_S}=-I .
```
Inserting only the known low-rank formulas for the nonempty subsets now gives
```math
\boxed{\displaystyle
 M_E^b=e^{-I}(\Omega^-/\Omega^+)^{W(\sigma)/2}
       \prod_S(t_{E_S}^2/R_{E_S})^{m_S}
       \prod_{S\ne\varnothing}h_{E_S}^{-m_S}.}                 \tag{5}
```
In particular the two sides of the targeted comparison can now be defined without any higher derivative or regulator of an auxiliary higher-rank curve. The remaining question is whether the displayed right side equals $`h_E^b`$.

## 4. Optimality of the support bound

More generally, allow any number $`k'`$ of independent quadratic characters, and any integral weights $`m_S`$ with $`m_\varnothing=b`$ for which both the total weight and the weighted rank vanish. Suppose the twists other than the original have the smallest possible ranks given their signs. Write $`\epsilon\in\{\pm1\}^{k'}`$ for the root-number multipliers of the individual characters, assuming the multiplier for $`S`$ is $`\prod_{i\in S}\epsilon_i`$. The rank equation forces $`W(\epsilon)=4\eta bq`$. In particular
```math
u=\min_{W(z)\ne0}v_2(W(z))\ \le\ d.
```
Make the substitution $`z_i=1-2x_i`$, $`x_i\in\{0,1\}`$. The polynomial $`2^{-u}W(1-2x)`$ has integral coefficients because they are finite differences of its integral values at the vertices. The original coefficients of monomials of degree $`j`$ before division were multiples of $`2^j`$. Thus the reduction after division gives a nonzero multilinear polynomial over $`\mathbb F_2`$ of degree at most $`u`$.

A nonzero multilinear polynomial of degree $`e`$ has at least $`2^{k'-e}`$ nonzero values. Fix a top-degree monomial and give arbitrary values to the other variables. Its coefficient remains nonzero, so at least one assignment to its own variables has nonzero value. Therefore at least a fraction $`2^{-u}\ge 2^{-d}`$ of the vertices support $`W`$. By Chebotarev this is a bound on the density of primes having nonzero character weight. Section 2 attains it.

In rank two with $`b=1`$ the last factor of $`W`$ is 1, so only two discriminants are needed. The weights are $`1,-1,-1,1`$ and the integral uses only the simultaneous inert primes apart from the finite ramified corrections. The same density $`1/4`$ is optimal in rank three with $`b=1`$, when the last factor is $`1+2z_3`$. In both cases estimates that see only the support size cannot identify the remaining arithmetic constant.

## 5. Consistency checks

I tested (2), the support size, and cancellation at the archimedean sign vector in the nonsquare construction for $`2\le r\le101`$, $`1\le b\le32`$, by the Walsh transform on the full sign cube. All 3,200 cases passed, covering 292,096 vertices.

For a numerical test I used $`E:y^2+y=x^3+x^2-2x`$ of conductor 389 and the rank-two identity $`W=(1-z_1)(1-z_2)`$. I used $`D_1=-7`$, $`D_2=29`$ or $`37`$. For this check I did not request extra splitting at the good primes 2 and 3. Both discriminants are prime to 6 and the sign prescriptions at 389 hold. The ranks $`2,1,1,0`$ were inputs for the calculation.

With $`\alpha_S=\sqrt{N_{E_S}}/(2\pi)`$, set
```math
M_{S,j}=\frac{2}{\alpha_S j!}\int_1^\infty
     (\log t)^j \sum_{n\ge1} a_n(E_S)e^{-nt/\alpha_S}\,dt.
```
For the parity of $`r_S`$ these are the completed Taylor coefficients divided by $`\alpha_S`$. Thus $`C_{E_S}=M_{S,r_S}`$ and $`U_S=\sum_{u>0}u^{-2}=M_{S,r_S+2}/M_{S,r_S}`$ by the paired product. Direct character sums gave $`a_p(E)`$, followed by the Hecke recurrence and quadratic twisting. I summed through $`n=48000`$ or $`nt/\alpha_S=54`$, whichever came first, and used Simpson quadrature in $`\log t`$ through $`t=55\alpha_S`$ with 1,024 and 2,048 panels.

For $`W_X=-\int_0^X T(x)\,dx/x^3`$, the finite formula weights each $`w_p A(p^j)/(jp^j)`$ by $`(1-j\log(p)/X)_+^2`$. The omitted term to subtract from $`W_X`$ is
```math
\frac{2}{X^2}\sum_S m_S U_S
 -4\sum_S m_S\sum_{u>0}\frac{1}{(Xu)^2}
     \int_1^\infty \frac{\cos(Xut)}{t^3}\,dt.
```
Only the second term was truncated in the check. I located sign changes up to ordinate 16 from the sine or cosine transform of the same Mellin integrand on a mesh of 0.02 followed by bisection. At $`X=10.75`$ the results were

| $`D_2`$ | Mellin log ratio | $`W_X`$ before correction | Absolute discrepancy after correction |
|---:|---:|---:|---:|
| 29 | −3.425012893 | −2.756375661 | about $`2.4\cdot 10^{-6}`$ |
| 37 | −3.307627341 | −2.564564734 | below $`5\cdot 10^{-8}`$ |

At all five tested cutoffs $`6,8,9,10,10.75`$, the sparse and four-curve finite sums agreed to the reported precision. The small discrepancies after correction depend on the zero search and Mellin moments. They give a floating-point check of the normalization only. The list of zeros was not certified complete and these computations do not test the order of Sha.

## 6. Reduction to twisting without new finite ramification

The algebra of §2 has a second application in every rank. Fix $`b=1`$ and use just three characters, with the variant
```math
W_*(z)=(1-z_1)(1-z_2)(1+c z_3),
        \qquad c=1-\eta q .
```
This choice satisfies (2) whether or not it attains the optimal density. Choose $`D_3`$ first, then $`D_1,D_2`$, imposing splitting of the latter two at every prime of $`D_3`$. The same finite-exception argument applies. Write
```math
F=\mathbb Q(\sqrt{D_1D_2}),\quad
 L=\mathbb Q(\sqrt{D_1},\sqrt{D_2}),\quad
 \psi=\text{the quadratic character of }L/F .
```
The extension $`L/F`$ is unramified at every finite place by the biquadratic discriminant formula. It splits at every place above $`6ND_3`$. Indeed at a prime where $`D_1`$ is split this follows by adjoining its square root. If $`N`$ is nonsquare choose the second sign prescription in §1. Then $`F`$ is imaginary quadratic and $`L/F`$ is unramified everywhere.

Use superscripts on the following product factors for multiplicities, with $`E_S`$ as in §1. All curves are base changed to $`F`$. Put
```math
A=E_F\times
 \begin{cases}
  (E_{\{3\},F})^{c}, &c\ge0,\\
  (E_{\{1,3\},F})^{-c}, &c<0 ,
 \end{cases}
 \qquad B=A^\psi.
```
A multiplicity zero means that factor is omitted. These are principally polarized products. They have the same conductor, even the same local curves at every bad place. They have good reduction away from $`ND_3`$ over $`F`$, since the character of $`D_1`$ becomes unramified there. To compute their ranks use the two rational factors of the restriction of scalars of each $`E_{S,F}`$, with indices $`S`$ and $`S\triangle\{1,2\}`$. Twisting by $`\psi`$ toggles index 1. The resulting signed multiplicities for $`A`$ minus $`B`$ are precisely the coefficients of $`W_*`$. In particular
```math
\operatorname{rank}A(F)=\operatorname{rank}B(F)=r+a.
```
For even $`r=2q`$ the original factor over $`F`$ has rank $`r`$ and its $`q-1`$ companions have rank zero. Over $`F`$ the other product has $`q`$ factors of rank two. For odd $`r=2q+1`$ the original factor has rank $`r+1`$, with $`q+1`$ companions of rank zero. The other product has one rank-zero factor and $`q+1`$ factors of rank two.

Let $`\delta(V/K)`$ be the quotient of the analytic leading coefficient by the BSD prediction over $`K`$, with the convention transported through restriction of scalars. Using Cassels–Milne compatibility under isogeny, products and restriction of scalars gives
```math
\delta(B/F)=1,\qquad \delta(A/F)=\delta(E/\mathbb Q).
```
Indeed the only rational factor outside the low-rank theorem occurs once in $`A`$. Thus it suffices to compare the two leading coefficients in the **same order of vanishing** under an unramified quadratic twist over $`F`$, with no local change at bad primes. If $`F`$ is imaginary quadratic, the archimedean volumes also coincide. To see this, choose the invariant differential from the rational model on each factor of $`A`$, and twist it by the anti-invariant generator $`\sqrt{D_1}`$ in the identification over $`L`$. The rational differential is rescaled at the finite places by the generator's local norms, since unramified descent preserves Néron lattices. These factors cancel the archimedean norm of the generator by the product formula. Equivalently one may work entirely on the rational factors using (3), where $`W_*(\sigma)=0`$ for this choice. The finite Tamagawa factors coincide over $`F`$.

For this imaginary case the remaining equality has the form
```math
\frac{L^{(r+a)}(A/F,1)}{L^{(r+a)}(B/F,1)}
 =
 \frac{\operatorname{Reg}_{A/F}\#\mathrm{Ш}(A/F)}
      {\operatorname{Reg}_{B/F}\#\mathrm{Ш}(B/F)}
 \frac{|B(F)_{\rm tors}|^2}{|A(F)_{\rm tors}|^2}.
```
The regulators here are those of the full $`F`$-point lattices. No substitution of a product of regulators of unsaturated rational sublattices has been made. For $`r=2`$, $`A=E_F`$ and $`B`$ is itself an elliptic curve. The identity would be new information beyond isogeny invariance since the twist need not be isogenous over $`F`$.
