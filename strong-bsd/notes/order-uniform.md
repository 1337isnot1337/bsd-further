# Prescribing a divisor of the finite regulator order

Calculation. Use the fixed data of [`order.md`](order.md), including any fixed nonzero multiplier $`d`$ of the tensor. Let $`E/\mathbb Q`$ have algebraic rank $`r\ge1`$. Let $`o_q`$ be the additive order of that tensor at a prime of good reduction off the fixed support. Write
```math
M_X(n)=\sum_{\substack{X<q\le2X\\n\mid o_q}}\log q,\qquad
 P=P^+(n),\quad P^+(1)=1 .
```
The sum is over primes. All implicit constants may depend on the fixed data and on $`\epsilon>0`$.

**Theorem.** Assume ERH for Dedekind zeta functions. Uniformly for positive integers $`n`$ with
```math
nP^{r+1}\le X^{1/2-\epsilon},                    \tag{1}
```
we have
```math
\begin{array}{ll}
 M_X(n)\asymp X/n &\text{if \(E\) has no CM or \(r\ge2\)},\\[2mm]
 X\varphi(n)/n^2\ll M_X(n)\ll X/n
                         &\text{if \(E\) has CM and \(r=1\)} .
 \end{array}                                                       \tag{2}
```
In the CM case the sum restricted to $`q`$ split in the CM field is of order $`X/n`$ for $`r\ge2`$ and $`X\varphi(n)/n^2`$ for $`r=1`$. In particular the latter is the order of the whole sum in CM rank one if the absolute fundamental discriminant divides $`n`$. Every upper bound holds throughout $`n\le X^{1/2-\epsilon}`$.

Thus for every fixed $`\delta>0`$, every positive integer $`n\le X^{1/(2r+4)-\delta}`$ divides the order at many individual primes in the interval. The exponent follows from (1) with $`\epsilon=(r+2)\delta`$. For each fixed $`n`$, positive lower prime density already holds unconditionally. The proof concerns the arithmetic tensor alone.

## 1. Integral tests

Use the integral adelic realization of the 1-motive in (8)–(9) of [`symbols.md`](symbols.md), allowing the row pushouts by $`b`$ and torus translations of (3) of [`rational.md`](rational.md). Use $`b=1`$ for the original construction. At $`p`$, in chosen splittings write
```math
g=\begin{pmatrix}\chi I_r&L&K\\0&T&U\\0&0&I_r\end{pmatrix},
 \quad \chi=\det T,\qquad
 A_p(g)=\begin{pmatrix}T-I&U\\L&K\end{pmatrix}.
```
Write $`V_{p^k}`$ for the module modulo $`p^k`$. The columns $`U`$ come from the free basis of rational points. With $`t=v_p(q-1)>0`$, (9) gives
```math
v_p(o_q)=\max\{0,t-v_p(d)-v_p(\det A_p(\mathrm{Fr}_q))\}.            \tag{3}
```
Only the valuation truncated at $`t`$ matters, so torus basis choices do not matter either.

If $`\chi=1\bmod p^k`$, deleting the first $`r`$ zero columns and last $`r`$ zero rows of $`g-I`$ gives $`A_p(g)`$ up to row permutation. Hence
```math
\# V_{p^k}^{g}=p^{rk}\#\ker(A_p(g)\bmod p^k).
```
By Smith form the base-$`p`$ logarithm of the second factor, truncated at $`k`$, is $`v_p(\det A_p(g))`$ truncated at $`k`$. A generator of the same cyclic subgroup fixes exactly the same vectors. These tests, including $`\chi=1\bmod p^k`$, are therefore invariant under conjugacy and replacement by any generator in a finite image containing the specified action.

## 2. Simultaneous local changes

Let $`J`$ be the kernel of the full adelic action on the elliptic Tate modules. By Serre's open image theorem in the non-CM case, and the CM open image theorem over the CM field $`F`$ in the CM case, the elliptic image contains a product of open neighborhoods of the identity with full factors outside a finite set. The ambient groups are $`\mathrm{GL}_2(\mathbb Z_p)`$ or the units of the local CM order. In the CM case $`J`$ fixes $`F`$, by the conjugation action on endomorphisms.

The image $`U(J)`$ is open in $`\prod_p(T_pE)^r`$. Here are details accounting for the full adelic kernel. At every $`p`$ the rational elliptic plane is absolutely simple over $`G_{\mathbb Q}`$ with scalar endomorphisms. In the CM case the torus separates the two eigenlines over an algebraic closure, and complex conjugation interchanges them. The same assertions hold residually at all sufficiently large primes by the full factors just described. A central scalar in the elliptic adelic image, supported at $`p`$ and nonidentity there, annihilates $`H^1`$ with rational plane coefficients via its difference from 1. Indeed for a cocycle $`c`$ and a central element $`s`$, $`(s-1)c(g)=(g-1)c(s)`$. At large $`p`$ take the scalar $`-1`$ at $`p`$ for the residual argument. Inflation-restriction thus detects the independent point Kummer classes on $`J`$, rationally at every $`p`$ and residually at large $`p`$. Independence before restriction follows from Kummer injectivity for the free basis. A proper submodule of a direct sum of copies of the simple plane is annihilated by a nonzero scalar linear combination of the coordinates. This proves full span rationally and surjectivity residually. The image is a closed additive subgroup, hence stable under $`\widehat{\mathbb Z}`$ and equal to the product of its projections by the coordinate idempotents and closure. Each projection is open and the large ones are full by Nakayama.

On $`J`$, Weil duality gives $`L`$ as the rows paired with the columns $`U`$, up to a common sign and the factor $`b`$. As in §2 of [`order.md`](order.md), commutators of elements with columns $`x,y`$ have $`U=L=0`$ and pure toric block with entries
```math
\pm b\big(e(x_i,y_j)+e(x_j,y_i)\big).
```
Here $`e`$ is the perfect alternating form. Taking one column at a time gives all symmetric shifts of $`K`$ at large primes, and an open sublattice of symmetric shifts at every prime, including 2. These shifts can be made simultaneously by the product assertion and compactness. No assumption on the original toric lifts enters the commutator.

Choose a finite set $`B_0`$ containing 2, 3, all primes dividing $`bd`$, the bad support, the primes dividing the CM order discriminant if applicable, and the exceptions to the full factors and shifts above. Choose $`g_0`$ with $`\chi=1`$ adelically, over $`F`$ in the CM case, with elliptic action $`-I`$ outside $`B_0`$. At $`p\in B_0`$ choose a determinant-one action sufficiently close to $`I`$ with no eigenvalue 1. For $`\mathrm{GL}_2`$ take $`\mathrm{diag}(u,u^{-1})`$ with $`u\ne1`$ close to 1. For CM take $`u/\bar u\ne1`$ close to 1 in the local quadratic algebra. This works also in the split algebra. Product openness permits these simultaneous choices. Modify $`g_0`$ by the pure diagonal toric shifts so that
```math
c_p=v_p(\det A_p(g_0))<\infty\quad(p\in B_0),\qquad c_p=0\quad(p\notin B_0).
```
Indeed the coefficient of the product of the $`r`$ independent diagonal shifts is $`\det(T-I)`$. This is nonzero over each local field and a unit outside $`B_0`$. The multilinear polynomial cannot vanish on an open lattice or, when the coefficient is a unit, on the entire residual grid. Set
```math
k_p=c_p+1\quad(p\in B_0),\qquad
          D=\prod_{p\in B_0}p^{c_p+v_p(d)} .
```
For fixed $`n`$, conjugacy to $`g_0`$ on the modules at $`p\mid n`$ modulo $`p^{c_p+1}`$, together with $`\chi=1\bmod Dn`$, defines a nonempty open conjugacy condition implying $`n\mid o_q`$ by (3). This proves the unconditional lower density claim by Chebotarev.

**Independence at a new large prime.** Enlarge $`B_0`$ to a fixed finite $`B_1`$ as follows. Over $`F`$ if applicable, the subgroup acting trivially on the fixed $`V_{p^{k_p}}`$ at $`p\in B_0`$ has finite index, so its elliptic image contains all factors supported at $`\ell\notin B_1`$. At such an $`\ell`$, any prescribed $`T_\ell`$ in the full factor can be realized while fixing the indicated $`B_0`$ data and *all* the 1-motive coordinates at $`p\notin B_0\cup\{\ell\}`$. In this assertion the action on the other elliptic Tate modules is also the identity, so their cyclotomic coordinates are fixed to every depth.

To see this, first lift the supported elliptic action to $`h`$ in the indicated subgroup. For $`a=2,3`$ choose $`s_a`$ over $`F`$ if applicable with scalar elliptic action $`aI`$ outside $`B_0`$ and $`I`$ on $`B_0`$. Put
```math
u_a=(s_a h s_a^{-1})h^{-a},
 \qquad h_a=(s_a u_a s_a^{-1})u_a^{-a^2}.
```
At every $`p\notin B_0\cup\{\ell\}`$, $`h`$ is block unipotent. Conjugation by $`s_a`$ scales its two adjacent blocks by $`a`$, so $`u_a`$ has only the central toric block, scaled under conjugation by $`a^2`$. Thus $`h_a`$ is trivial there. Both steps preserve triviality on the fixed $`B_0`$ modules. At $`\ell`$ the elliptic action of $`h_a`$ is $`T_\ell^{(1-a)(1-a^2)}`$, with exponents 3 and 16 respectively. The element $`h_3 h_2^{-5}`$ has the required action.

In addition, changes by $`J`$ giving arbitrary columns or pure symmetric shifts at $`\ell`$ can be supported there alone. Raise a chosen element of $`J`$ to the profinite exponent 1 at $`\ell`$, zero elsewhere, by taking a limit of integer powers. Each of its local block unipotent images is pro-$`p`$. All these changes preserve the CM component. The determinant of the full factor at $`\ell`$ is onto $`\mathbb Z_\ell^\times`$, by the norm on split or unramified quadratic units in the CM case. Thus even the next cyclotomic digit is freely variable at $`\ell`$, with arbitrary indicated other data fixed.

## 3. Conditional failure probabilities

Use Haar probability on the image, equivalently uniform counting in any common finite quotient containing the tests. Fix a prime $`\ell\notin B_1`$ and condition on $`\chi=1\bmod\ell^a`$, $`a\ge1`$, possibly fixing finer cyclotomic digits too. Also condition on any compatible other data allowed in §2 and, in the CM case, on the component. Call the event $`\det A_\ell=0\bmod\ell`$ a failure. Put
```math
H_\ell(g)=\frac{\# V_\ell^g-\ell^r}{\ell^r(\ell-1)},\qquad
 \eta=\begin{cases}2&\text{CM, split component, \(r=1\)},\\1&\text{otherwise.}\end{cases}
```
Then uniformly in the conditioning,
```math
\Pr(\text{failure})=\eta/\ell+O_E(\ell^{-2}),
       \qquad \mathbb E H_\ell\ll_E 1/\ell .                      \tag{4}
```
Here $`H_\ell`$ counts projective lines in $`\ker A_\ell\bmod\ell`$ under the cyclotomic condition. Without that condition it is still nonnegative, by the last $`r`$ zero rows of $`g-I`$.

For fixed residual $`T`$, let $`s=\dim\ker(T-I)`$. By §2, right multiplication by supported elements of $`J`$ makes the columns $`U`$ uniform, and with $`U,L`$ fixed permits every symmetric shift of $`K`$. For a line on $`(w,v)`$ in the elliptic plane plus $`\mathbb F_\ell^r`$, with $`v\ne0`$, the first equation costs $`\ell^{-2}`$ by uniformity of $`Uv`$, the second $`\ell^{-r}`$ by surjectivity of $`S\mapsto Sv`$ on symmetric matrices. For $`v=0`$, $`w`$ must be fixed by $`T`$, and $`Lw`$ is uniform by the paired rows on $`J`$. Thus
```math
\mathbb E(H_\ell\mid T)
       =\frac{1-\ell^{-r}}{\ell-1}
           +\frac{\ell^s-1}{\ell^r(\ell-1)}.                      \tag{5}
```
If $`s=0`$, two distinct kernel lines have independent $`v,v'`$ because the first equation determines $`w`$ from $`v`$. For each such pair the two first equations cost $`\ell^{-4}`$ and the bottom equations cost at most $`\ell^{-(2r-1)}`$, since $`S\mapsto(Sv,Sv')`$ has rank $`2r-1`$ by congruence to the first two coordinate vectors. There are $`O_r(\ell^{2r+2})`$ ordered pairs of lines. Hence the conditional expectation of $`H_\ell(H_\ell-1)`$ is $`O_r(1/\ell)`$, also when $`r=1`$ and there are no eligible pairs. As $`H_\ell>1`$ implies $`H_\ell\ge\ell+1`$, (5) gives conditional failure probability $`1/\ell+O_r(\ell^{-2})`$ for $`s=0`$.

In the non-CM case $`T`$ is uniform in $`\mathrm{SL}_2(\mathbb F_\ell)`$ by the supported actions of §2, using determinant-one lifts. The trace-two elements number $`O(\ell^2)`$ by the determinant equation, and $`s=2`$ requires the identity. Thus $`s=1,2`$ contribute $`O(\ell^{-2})`$ in total to (5). In the split CM component, $`T`$ is uniform in the norm-one Cartan of size $`\ell-1`$ or $`\ell+1`$. Residual norm-one elements lift to norm-one units by surjectivity of the norm on principal units. Only the identity has $`s>0`$. At the identity (5) is $`O(1/\ell)`$ for $`r\ge2`$, whereas for $`r=1`$ failure is automatic since the top two rows have rank at most one. In the inert CM component $`T`$ interchanges the two eigenlines, hence has trace zero. With determinant 1 and odd $`\ell`$ this forces $`s=0`$. This proves (4).

## 4. Counting the simultaneous tests

Let $`y=\log X/\sqrt{\log\log X}`$. Among primes dividing $`n`$ outside $`B_1`$, call those $`\le y`$ medium, the others large. Uniformly for $`n\le X^{1/2}`$,
```math
\sum_{\ell\mid n,\ \ell>y}1/\ell
          \le \frac{\log n}{y\log y}=o(1).
```
Write $`\delta_m`$ for the indicator of $`\chi=1\bmod m`$.

For the lower bound let $`f`$ indicate the following intersection.

* Require $`\delta_{Dn}=1`$.
* In the fixed finite image on the $`B_0`$ modules of depths $`k_p`$, on $`V_p`$ for $`p\in B_1\setminus B_0`$, and on the CM component if applicable, require conjugacy to a generator of the cyclic subgroup generated by the projection of $`g_0`$.
* Require no failure at any medium prime.

Given $`\delta_{Dn}=1`$, the second condition has probability bounded below by the reciprocal of the fixed group size, since $`g_0`$ lies in the cyclotomic kernel. It imposes the split component for CM and suffices for (3) at every $`p\mid n`$ in $`B_1`$. Using (4) successively at the medium primes gives
```math
\mu:=\mathbb E f
    \asymp_E \frac{1}{\varphi(n)}
          \left(\frac{\varphi(n)}{n}\right)^\eta .                \tag{6}
```
Indeed $`\varphi(Dn)\asymp_D\varphi(n)`$. Each medium factor is $`1-\eta/\ell+O_E(\ell^{-2})`$, whose ratio to $`(1-1/\ell)^\eta`$ is $`1+O_E(\ell^{-2})`$. Enlarge $`B_1`$ initially so these factors stay positive. The omitted fixed and large factors change the product by bounded ratios. At large divisors of $`n`$, (4) gives $`\mathbb E(fH_\ell)\ll_E\mu/\ell`$. By (3) we have the pointwise minorant on the Frobenius elements in question
```math
\mathbf 1_{n\mid o_q}
                     \ \ge\ f-\sum_{\ell\ \mathrm{large}} fH_\ell . \tag{7}
```
In CM it also minorizes the indicator with splitting required.

For the upper bound, treat the two CM components separately. Require $`\delta_n=1`$, the specified component if applicable, and at each medium $`\ell^a\parallel n`$ require either success or $`\delta_{\ell^{a+1}}=1`$. These conditions are necessary by (3). In any nonempty conditioning on the other coordinates the extra digit occurs with probability $`1/\ell`$ by §2. Equation (4) holds also conditional on its absence. The excluded probability is therefore $`\eta/\ell+O_E(\ell^{-2})`$. The majorant has mean at most a constant times the right side of (6) with the component's value of $`\eta`$. Empty components contribute zero. When $`|\operatorname{disc}(F)|\mid n`$, cyclotomic restriction already forces the split component by the quadratic character of $`F`$.

## 5. Error terms under Dedekind ERH

We give the permutation expansion to keep the cost independent of the degrees of the cyclotomic fields. For a sum $`\sum_i a_i\operatorname{Fix}_{S_i}`$ of permutation characters use cost $`\sum_i|a_i|\#S_i`$. Costs multiply as upper bounds under products, by Cartesian products. The cost of $`\delta_m`$ is 1 using the primitive $`m`$-th roots with coefficient $`1/\varphi(m)`$. That of $`H_\ell`$ is $`O_r(\ell^{r+1})`$.

Let $`G_y`$ be the common finite image on the fixed modules and component of §4 and on the medium residual modules. Its size is at most $`\exp(O_E(y))=X^{o(1)}`$, using $`\sum_{\ell\le y}\log\ell=O(y)`$. On this group impose $`\chi=1\bmod\ell`$ at every medium prime, already implicit in $`\delta_n`$. Each prescribed pattern of successes and failures together with the fixed tests is invariant under conjugacy and replacing an element by a generator of its cyclic subgroup, by §1. For each cyclic $`C\le G_y`$ the indicator of conjugates of its generators equals
```math
\frac{1}{|N_{G_y}(C)|}\sum_{j\mid |C|}
            \mu_{\rm Mob}(j)|C^j|\operatorname{Fix}_{G_y/C^j} .    \tag{8}
```
Indeed Möbius inversion counts conjugating elements carrying the test element to a generator of $`C`$, and their number when nonzero is the normalizer size. Summing over representatives of permitted conjugacy classes of cyclic subgroups costs at most a fixed power of $`|G_y|`$. For the upper bound split into the at most $`2^{\pi(y)}`$ exact failure sets $`S`$ among medium primes, multiplying each pattern by $`\delta_{n\prod_{\ell\in S}\ell}`$. The lower test simply multiplies by $`\delta_{Dn}`$. Each majorant and $`f`$ thus have cost $`X^{o(1)}`$, with no independence assumed in taking products of permutation characters.

For fixed smooth $`w`$ compactly supported in $`(1/2,3)`$, the argument of (6) of [`order.md`](order.md) yields for each of these expansions $`h`$, including $`fH_\ell`$, of cost $`L`$,
```math
\sum_q(\log q) w(q/X)h(\mathrm{Fr}_q)
    =X\left(\int w\right)\mathbb Eh+O_{E,w}(X^{1/2+o(1)}L).
```
Indeed each orbit field has degree $`m\le X^{O_E(1)}`$ and ramification supported on the fixed set and primes dividing $`n`$. The local different bound $`e-1+e v_p(e)`$ gives $`\log|\Delta|\ll_E m(\log X)^2`$, enough for the smooth prime-ideal estimate. All primes in the support of ramification are below $`X/2`$ for $`X`$ large. Summing over orbits and expansion terms gives the stated cost. The main term counts orbits by Burnside in the common image, including any intersections of fields.

Take a smooth nonnegative majorant of the interval for the upper estimate and a nonzero smooth weight between 0 and 1 supported inside $`(1,2)`$ for (7). The upper error is $`X^{1/2+o(1)}`$, negligible in the stated upper range. The subtraction in (7) costs $`o(X\mu)`$ in the main terms and the combined lower error is
```math
O_E\big(X^{1/2+o(1)} P^{r+1}\big)=o(X\mu)
```
by (1), (6), $`\omega(n)=O(\log X)`$ and $`\varphi(n)/n\ge X^{-o(1)}`$. This proves (2). The comparison of the finite tensors to a real leading coefficient is still open in this argument.
