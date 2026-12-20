# Two counts on one binary quartic at a common cutoff

> [Check of the counting arguments](divisor-count-audit.md). Under the stated inputs, the comparison of the two constants is equivalent to the missing BSD formula.

A calculation using [`quartic.md`](quartic.md) and the incidence idea from [`divisor-incidence.md`](divisor-incidence.md). The arithmetic comparison in §5 is still open. The finite counts use the **same** homogeneous polynomial, the **same** set of omitted primes and the **same** discriminant bound. The extension of the counting problem to integer multiples of a section is significant. It removes every extra good Euler factor, including the zeta factor that is singular for a primitive quadratic section with a marked root.

## 1. Data

Fix $`E/\mathbb Q`$ of positive rank $`r`$, $`S_0`$ the bad primes, $`M=E(\mathbb Q)`$ and $`d=|M_{\rm tors}|`$. Use the pencil $`|2O|`$ and the discriminant quartic $`F`$ from the divisor count in a basis integral away from $`S_0`$. The parameter is a pair of integers $`s\ne(0,0)`$, up to overall sign. Require the pair to be primitive at $`S_0`$ only. Write
```math
s=k s_0,\qquad k\ge1,\quad (k,\prod_{p\in S_0}p)=1,
```
with $`s_0`$ primitive everywhere. Exclude $`F(s)=0`$. Use
```math
H(s)=\left(\prod_{p\notin S_0}p^{v_p F(s)}\right)^{1/2}
                =k^2 H(s_0).
```
The divisor $`D(s)`$ is the zero scheme of the section on the generic curve. Its closure at a good prime uses the primitive section $`s_0`$. The reduction of the section $`s`$ itself can vanish identically at a prime of $`k`$.

For $`T\le t\le2T`$, put
```math
B=\exp(\exp(3T)),\qquad
     \mathcal P(t)=\{p\notin S_0:p\le e^t\},\qquad
     S(t)=S_0\cup\mathcal P(t),\qquad
     c_0=\tfrac12\prod_{p\in S_0}(1-p^{-1}).
```
Write $`V_{S(t)}=\Omega_E\prod_{p\in S_0}c_p\prod_{p\in S(t)}(n_p/p)`$, with $`n_p=\#E(\mathbb F_p)`$ at good primes and $`n_p=p-a_p`$ at bad ones. Fix an **even** integer $`n\ge2`$. Choose an $`n`$-cover $`\pi_\xi:X_\xi\to E`$ for every $`\xi\in\operatorname{Sel}_n(E)`$. This is a fixed finite list. We use $`\pi_\xi(P)-\pi_\xi(Q)=[n](P-Q)`$ for points on a single torsor. Put
```math
a_n=|M/nM|,\qquad h_n=|\mathrm{Ш}(E)[n]|,\qquad
    |\operatorname{Sel}_n(E)|=a_n h_n .
```
In particular none of the counting estimates at fixed $`n`$ requires finiteness of the entire group $`\mathrm{Ш}(E)`$.

## 2. Irreducible divisors with local roots

Count pairs $`(\xi,s)`$ with $`H(s)\le B`$, such that $`D(s)`$ is irreducible over $`\mathbb Q`$ and $`\pi_\xi^*D(s)`$ is irreducible and reduced. One may strengthen the latter condition by requiring it simultaneously for every cover in the list. Include the following marks in the count.

* At the real place and at each place of $`S_0`$, mark one local point of $`D(s)`$. Only locally split divisors survive.
* At each $`p\in\mathcal P(t)`$ mark a point of $`E(\mathbb F_p)`$ at which the **section** $`s`$ vanishes modulo $`p`$. This can be any point when $`p\mid k`$.

Write $`A_n(B,t)`$ for the resulting integer count. Uniformly for the indicated $`t`$, for each fixed $`n`$,
```math
A_n(B,t)
               =c_0 B\,a_n h_n V_{S(t)}+O_{E,n,\epsilon}(B^{2/3+\epsilon}).
                                                                    \tag{1}
```
Fixed choices of the pencil basis and covering maps are included in the constants.

To prove this put $`P_t=\prod_{p\in\mathcal P(t)}p`$, so $`P_t=B^{o(1)}`$. For each fixed $`k\le\sqrt B`$ apply the count of the quartic note to $`s_0`$ at bound $`B/k^2`$. Filtering or weighting the primitive residue vectors modulo $`P_t`$ costs at most a fixed power of $`P_t`$ in the error. Here are details of the uniformity. The high boxes and exceptional fibers in §§2 and 4 of that note can be bounded before filtering, multiplying by the supremum of the weights, at most $`P_t^{O(1)}`$. In the main box split into at most $`P_t^2`$ residue classes, keeping vectors nonzero modulo each prime of $`P_t`$. Use Möbius inversion away from $`S(t)`$ in place of $`S_0`$. The line slicing bound works for a lattice coset with the same error. At each Möbius divisor coprime to $`P_t`$ the residue is merely rescaled by a unit. The extra density is consequently the uniform average on the primitive residue vectors. All omitted tails have the same polynomial cost. Bounds with $`1\le B/k^2<2`$ follow by increasing the constant since the quartic count at bound 2 is finite.

For $`p\nmid k`$, a uniform primitive residue has a uniform projective class. For each fixed point of $`E(\mathbb F_p)`$ there is one projective section through it, by base point freeness. The local mean number of marks is therefore $`n_p/(p+1)`$. For $`p\mid k`$ it is $`n_p`$. The errors sum with $`\sum k^{-4/3}<\infty`$, and extending the main term to all admissible $`k`$ costs $`O(B^{1/2} P_t^{O(1)})`$. The sum with weights $`1/k^2`$ gives the overall multiplier $`\zeta(2)\prod_{p\in S_0}(1-p^{-2})`$ and the local means
```math
(1-p^{-2})\frac{n_p}{p+1}+p^{-2} n_p=\frac{n_p}{p}.
```
Finally the marks at the excluded places contribute $`2^{1+|S_0|}`$. Combining with (1) of the quartic note gives (1). No quantitative subspace theorem with a varying set of places is needed in this proof.

## 3. Split divisors with a character of the derivative

For the split count use **the same list of covers**. Sum over $`\xi`$ and ordered $`P,Q\in X_\xi(\mathbb Q)`$ with $`\pi_\xi(P)\ne\pi_\xi(Q)`$. There is a canonical marked root on the original pencil:
```math
U=[n/2](P-Q)\in E(\mathbb Q).
```
Indeed $`2U=\pi_\xi(P)-\pi_\xi(Q)\ne0`$. Subtracting $`\pi_\xi(P)-U`$ from both images gives $`U,-U`$. Let $`s_0`$ be the primitive section with these two zeros, up to sign. Use all $`s=k s_0`$ as in §1 with $`H(s)\le B`$.

At each good prime pull back the section along $`U`$ to first order. Its derivative $`ds|_U`$ is an element of the fiber of $`L\otimes\Omega^1`$ at $`U`$, defined intrinsically because $`s(U)=0`$. Take the quotient of that rank-one $`\mathbb Z_p`$-module by the derivative, and take the direct sum over all good primes. Include one additive character of this finite group in the count, allowing the trivial character. No independent local root marks are used on this side.

In fact the number of such characters is
```math
k I(U),\qquad I(U)=H(s_0)\in\mathbb Z_{>0}.  \tag{2}
```
At a good prime the primitive divisor is the union of the two distinct generic sections $`U,-U`$, with their integral closures. Its rank-two order embeds in $`\mathbb Z_p^2`$ with cokernel the intersection algebra by the union exact sequence. Thus its discriminant exponent is twice the intersection length. Locally the primitive equation is a unit times the product of the two section equations, since there is no vertical component. Evaluating its derivative on the first section gives exactly the intersection valuation. Scaling by $`k`$ adds $`v_p(k)`$ to that valuation, even at primes of 2. This proves (2).

Give the ordered pair the weight $`w_t(P)w_t(Q)`$ using
```math
H_\xi(P)=H_E(\pi_\xi(P))/n^2,\qquad
       w_t(P)=\mathbf1_{H_\xi(P)\le t^2}
                    \exp(-\pi H_\xi(P)/(e^\gamma t)).
```
Here $`H_E`$ is the canonical logarithmic $`x`$-height. Write $`D_n(B,t)`$ for this weighted count. Put
```math
Z_\xi(t)=\sum_{P\in X_\xi(\mathbb Q)} w_t(P),\qquad
       Z(t)=\sum_{P\in M}\mathbf1_{H_E(P)\le t^2}
                              \exp(-\pi H_E(P)/(e^\gamma t)).
```
Only the $`a_n`$ globally soluble covers contribute on the split side. For fixed $`n`$ and positive rank,
```math
D_n(B,t)=c_0 B\,a_n Z(t)^2(1+o(1))        \tag{3}
```
uniformly on $`T\le t\le2T`$.

Indeed $`H_E(U)\le n^2t^2`$ by the triangle inequality in the height norm. The logarithmic height of the primitive pair defining $`s_0`$ differs from $`H_E(U)`$ by a bounded amount because the pencil is the $`x`$-map up to a fixed linear fractional transformation. Hence $`\log I(U)=O_E(1+n^2t^2)`$ by the quartic and the bounded denominator of its coefficients. This is $`o(\log B)`$. Uniformly on the support the character count summed over $`k`$ is
```math
I(U)\sum_{\substack{k\le\sqrt{B/I(U)}\\(k,\prod_{p\in S_0}p)=1}}k
                =c_0 B+O_E(\sqrt{B I(U)}).
```
For any soluble cover choose a rational origin. Then $`H_\xi`$ is the squared norm on a translate of the free point lattice, with torsion multiplicity $`d`$. Poisson summation, with the Gaussian tail beyond squared norm $`t^2`$ estimated by a wider Gaussian, gives
```math
Z_\xi(t)=\frac{d(e^\gamma t)^{r/2}}{\sqrt{R_E}}(1+O_E(e^{-c_Et})),
```
uniformly in the translate, and the same formula for $`Z(t)`$. For a fixed first point, at most $`|M[n]|\le d`$ second points have the same image. Their total weighted contribution per cover is at most $`d Z_\xi(t)=o(Z(t)^2)`$, using $`r>0`$. This proves (3).

## 4. The resulting ratio

No individual period, local component order, torsion denominator, regulator or Sha order is needed to define the two counts. The free-point weights still use canonical heights. Combining (1) and (3) gives
```math
\frac{A_n(B,t)}{D_n(B,t)}
                     =\frac{h_n V_{S(t)}}{Z(t)^2}(1+o(1)).       \tag{4}
```
The absolute error in (1) is negligible here even without RH, since Hasse gives $`V_{S(t)}^{\pm1}=B^{o(1)}`$. The restriction to fixed $`n`$ in the estimates matters.

Use now the supplied rank, finiteness, elliptic RH and analytic prime-product inputs of [`twists.md`](twists.md). For any smooth probability density $`\phi`$ supported in $`(1,2)`$,
```math
\lim_{T\to\infty}\int_1^2\phi(v)
           \log\!\left(\frac{A_n(B,Tv)}{\sqrt{2}\,D_n(B,Tv)}\right)dv
     =\log\left(\frac{h_n\,\Omega_E R_E\prod_p c_p(E)}
                                    {d^2 C_E}\right).             \tag{5}
```
This follows from (4) and the prime product as in (9) of the divisor count. The $`\sqrt2`$ comes from the prime squares. In particular no factorial or zeta correction remains. Rank zero would require changing the exclusion of coincident images in the split count.

## 5. The missing estimate

The limits in (5) are nondecreasing under divisibility of $`n`$. Strong BSD for $`E`$ is equivalent to their supremum being zero over even $`n`$. Equivalently the limits along the factorials must tend to zero. The reason is that $`h_n`$ stabilizes to $`h=|\mathrm{Ш}(E)|`$ on this sequence, and every other $`h_n`$ divides $`h`$.

The two raw counts now involve different local information on one pencil. A point mark at a good prime on the irreducible side counts even a zero of an imprimitive section, and a character on the split side sees the full derivative of that same kind of section. But the congruence calculation only controls the first count, and the height lattice calculation only the second. No independent bound forcing the logarithmic ratio in (5) to tend to zero for large divisible levels has been proved.
