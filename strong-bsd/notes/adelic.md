# Bloch's extension and the size of the relaxed torsor group

Working note. The logarithmic estimates below use no analytic rank or leading coefficient theorem for the elliptic curve. They are too coarse to fix the strong BSD constant.

Use the notation of [`volume.md`](volume.md). Write $`d=|E(\mathbb Q)_{\rm tors}|`$, $`R=\operatorname{Reg}(E)`$, $`h=|\mathrm{Sha}(E)|<\infty`$, $`X=e^t`$, $`S=S(t)`$, and
```math
I(X)=[E(\mathbb Q):\Lambda_S],\qquad N_p=\#E(\mathbb F_p).
```
The index counts simultaneous reductions of rational points. The finite identity there gives $`I(X)|J_S|=h\prod_{p\in S}N_p`$.

## 1. A level-by-level covolume identity

Use the principal polarization to choose a free basis modulo torsion $`P_1,\ldots,P_r`$ of $`E^\vee(\mathbb Q)`$. Form the extension
```math
1\longrightarrow \mathbb G_m^r\longrightarrow G\longrightarrow E\longrightarrow 0
```
whose factors are the rigidified Poincaré line bundles for the $`P_i`$ with zero sections removed. This uses the usual identification of $`E^\vee`$ with extensions by $`\mathbb G_m`$. The theorem of the square and rigidification give the multiplication on the fibers. Local and rational surjectivity follow from Hilbert 90. At good places the integral lifting assertion follows from triviality of line bundles over a local ring, so the map on adeles is surjective.

Give each fiber the canonical local norm, normalized to satisfy the product formula with the standard Poincaré height. The sum of the negative log norms defines a continuous homomorphism $`\lambda:G(\mathbb A)\to\mathbb R^r`$. One may construct the local log norm as the unique continuous additive extension of $`-\log|\cdot|_v`$ on the central factor. For a finite place first define it as zero on a compact open subgroup and on its product with the central torus by the prescribed torus value, then extend uniquely across the finite quotient by division. At infinity one can first extend the real linear functional on the connected Lie algebra, killing the period lattice. Indeed the quotient of the identity component by the positive torus is a compact torus and the lifted periods span a complement to the central real logarithm space. The remaining component quotient is finite. Uniqueness follows from compactness of $`E(\mathbb Q_v)`$. These local extensions define the canonical norms since the rigidified addition is multiplicative. Almost everywhere they vanish on integral units of the extension. On a rational lift of $`P`$ the sum is the Poincaré height pairing with the $`P_i`$, up to the polarization sign. Equivalently, the heights of the algebraically trivial bundles are already additive in $`P`$, and the canonical pairing comes from bilinearity of the Poincaré bundle. Its diagonal after identification is twice the canonical quadratic height for the divisor of the origin. This agrees with the logarithmic $`x`$-height convention in lines 25–45 of [exact-low / build/sections/01-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/01-introduction.tex).

Consequently $`\lambda(G(\mathbb Q))`$ is a lattice of covolume $`R`$. The kernel on rational points modulo the rational torus has order $`d`$. Normalize multiplicative Haar on the torus by giving finite units volume one and each real sign branch ordinary log measure. The norm-one ideles modulo $`\mathbb Q^\times`$ have volume one, since one may make all finite components units and the real component positive by a unique rational multiplier. On $`E(\mathbb A)`$ take total volume $`V(t)=b_0\prod_{p\in S}(N_p/p)`$. Use quotient integration for $`G`$. Then
```math
\operatorname{vol}_t\bigl(G(\mathbb Q)\backslash G(\mathbb A)\bigr)=V(t)R/d .
```
Indeed, in $`\ker\lambda`$ the quotient by the rational torus is an extension of the compact group $`E(\mathbb A)`$ by the norm-one idele classes to the $`r`$th power. Surjectivity onto $`E(\mathbb A)`$ here follows by adjusting the real torus. Dividing by the remaining rational kernel costs $`d`$, and the real lattice contributes $`R`$. This decomposition also proves discreteness and cocompactness.

Let $`U_S`$ be the inverse image of the kernel of reduction $`E(\mathbb A)\to B_S`$ and $`\Gamma_S=G(\mathbb Q)\cap U_S`$. Then
```math
\operatorname{vol}_t(\Gamma_S\backslash U_S)
=\frac{b_0 R\, I(X)}{d P(t)},\qquad
\left(G(\mathbb A)/(G(\mathbb Q)U_S)\right)^\vee\simeq J_S/\mathrm{Sha}(E).
```
For the first identity the index of the finite quotient is $`|B_S|/I(X)`$, and all its fibers have equal volume. For the second, take the annihilator of the reduction image and apply finite duality. Also $`\mathrm{Sha}(G)\simeq\mathrm{Sha}(E)`$, since Hilbert 90 gives injectivity on $`H^1`$ and the obstruction to lifting a locally trivial class lies in the kernel of the localization of $`\operatorname{Br}(\mathbb Q)^r`$, which vanishes. These arguments give
```math
|J_S|\operatorname{vol}_t(\Gamma_S\backslash U_S)
= h\,\operatorname{vol}_t(G(\mathbb Q)\backslash G(\mathbb A)).
```
In particular the estimate in section 2 of [`volume.md`](volume.md) asks for smoothed logarithmic mean zero of
```math
\frac{h\,\operatorname{vol}_t(G(\mathbb Q)\backslash G(\mathbb A))}
{d\sqrt 2\,(e^\gamma t)^r}.
```
This follows by substituting $`Z(t)^2\sim d^2(e^\gamma t)^r/R`$ in that estimate. Passing through further levels preserves this unknown ratio.

The toric volume theorem alone cannot be applied to $`G`$. Over an algebraic closure the functions on $`G`$ decompose into the torus weights, whose spaces of sections on $`E`$ are degree-zero bundles of classes $`\pm\sum_i n_i P_i`$ for $`n\in\mathbb Z^r`$. Every nonzero weight gives a nontrivial bundle and hence has no section. Thus the only regular functions on $`G`$ are constants. Even a dominant rational parametrization by a linear algebraic group is impossible in characteristic zero, since over the algebraic closure the connected linear group is rational and its composition with the map to $`E`$ would be constant on rational curves.

## 2. The point index and torsor count on a logarithmic scale

With $`E`$ fixed one has
```math
\log I(X)=o(X),\qquad \log|J_S|\sim X.
```
The first assertion does not require finite $`\mathrm{Sha}`$. In fact
```math
\log\operatorname{lcm}_{p\in S} N_p=o(X).
```

**Proof.** First fix $`M>2`$. Among the good primes $`p`$, the condition that $`N_p`$ has no prime divisor greater than $`2M`$ from a chosen finite list of auxiliary primes has a Chebotarev density. Take lists consisting only of primes $`\ell>2M`$ outside a fixed exceptional set. The densities of avoiding the whole list can be made arbitrarily small.

For a non-CM curve use Serre's adelic open image theorem. After dropping finitely many primes, projections to finite lists of residual representations have the full product image. In $`\operatorname{GL}_2(\mathbb F_\ell)`$ the probability of eigenvalue one is at least $`(\ell-2)/(\ell-1)^2`$, by counting the conjugacy classes of $`\operatorname{diag}(1,a)`$ for $`a\ne0,1`$. This eigenvalue detects $`\ell\mid N_p`$ for $`p\ne\ell`$. Independence in the product and divergence of the reciprocal sum prove the assertion.

For a CM curve use the main theorem of complex multiplication, in its open-image form over the CM field. Outside a fixed finite set and using auxiliary primes split in the CM field, the residual images over that field are the product of the full diagonal tori. In the other coset they are the product of anti-diagonal cosets, since conjugation interchanges the two eigenspaces. Conditional on each coset the coordinates are independent. The probability of eigenvalue one is at least $`1/(\ell-1)`$ on the diagonal side and is exactly $`1/(\ell-1)`$ on the anti-diagonal side, where the off-diagonal entries must have product one. The reciprocal sum over split primes diverges. All lists are fixed before sending $`X`$ to infinity.

Now $`N_p\le 2X`$ for $`X`$ sufficiently large by Hasse. If $`N_p`$ has a prime divisor $`l>X/M`$, it is of the form $`b l`$ with $`b\le2M`$. Once $`X/M`$ exceeds the fixed list, it avoids that list. Hence the number of such $`p`$ is $`o_M(X/\log X)`$. In the logarithm of the least common multiple, powers up to $`X/M`$ contribute at most $`\psi(X/M)`$ for the Chebyshev function $`\psi`$. Higher powers with exponent at least two contribute $`O(\sqrt X\log X)`$ by counting their bases and bounding each total by $`\log(2X)`$. The remaining primes contribute $`o_M(X)`$ by the preceding count. The prime number theorem gives limsup after division by $`X`$ at most $`1/M`$ for every $`M`$.

The image of a group generated by $`r`$ free generators and torsion of order $`d`$ in a finite group of exponent dividing that least common multiple has order at most $`d`$ times its $`r`$th power. This proves the index estimate. Finally
```math
\log |J_S|=\log h+\log P(t)-\log I(X)+O(\sqrt X/\log X)
```
by Hasse and partial summation, and $`\log P(t)\sim X`$.

## 3. A lower bound on the index

For $`r>0`$ one always has $`\log I(X)\ge (r/2)\log X-O_E(1)`$. A nonzero rational point in $`\Lambda_S`$ has height at least $`2\log P(t)-O_E(1)`$ by the formal parameter at the origin. Thus all points of height at most $`(\log P(t))/4`$ have distinct reductions for large $`X`$, proving the claim by lattice point counting.

There is a stronger elementary bound when $`r\ge3`$ or $`E`$ has complex multiplication. Put $`\beta=1/2`$ in the non-CM case and $`\beta=0`$ for CM. Then
```math
\liminf_{X\to\infty}\frac{\log I(X)}{\log X\log\log X}
\ \ge\ \frac{1}{\log 2}\left(\frac r{r+2}-\beta\right).
```

**Proof.** Let $`a_p`$ be the size of the one-prime reduction image. For any $`Y\ge1`$, if $`a_p\le Y`$, the pigeonhole principle supplies a nonzero relation modulo $`p`$ on free generators with coefficients of size $`O(Y^{1/r})`$. There are $`O(Y)`$ such nonzero combinations, each a nontorsion point of height $`O_E(Y^{2/r})`$. The log of the product of all their $`x`$-coordinate denominators is $`O_E(Y^{1+2/r})`$. Every such $`p`$ divides this product. For any $`0<\alpha<r/(r+2)`$ put $`Y=X^\alpha`$. It follows that almost all primes in $`[X/2,X]`$ have $`a_p>Y`$.

Fix one value $`a>Y`$. Since $`a_p\mid N_p`$, there are $`O(X/a)`$ possibilities for $`N_p`$ when $`a_p=a`$. For each $`N_p`$ Hasse gives $`O(\sqrt X)`$ possible primes. For CM the bound is $`X^{o(1)}`$ instead. Indeed, up to finitely many bad and ramified primes, inert primes have $`N_p=p+1`$. At a split prime the Frobenius element $`\pi`$ in the CM field has $`N_p=\operatorname{Norm}(1-\pi)`$ and $`p=\operatorname{Norm}\pi`$. The number of elements of norm $`N_p`$ is bounded by the finite unit count times the divisor count of $`N_p`$, using ideals of the maximal order.

Each such $`a`$ divides $`I(X)`$. Comparing the prime count with the maximum multiplicity of an $`a`$ gives at least $`X^{\alpha-\beta-o(1)}`$ divisors of $`I(X)`$. By the maximal-order bound for the divisor function,
```math
\log\tau(n)\le(\log2+o(1))\log n/\log\log n.
```
The initial height bound gives $`\log\log I(X)\ge\log\log X-O_E(1)`$. Combining and then taking $`\alpha`$ up to $`r/(r+2)`$ proves the claim.

## 4. Simultaneous divisibility detection under Dedekind ERH

This and the next section additionally assume the extended Riemann hypothesis for number fields, as stated in lines 104–107 of [The / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex). It suffices to assume it for the fields used below.

There is a constant $`c_E>0`$ and a finite set of primes $`\Sigma_E`$ such that for
```math
Y=c_E X^{1/4}/\sqrt{\log X},\qquad
D=\operatorname{lcm}\{m\le Y: \text{all prime factors of }m\text{ lie outside }\Sigma_E\}
```
the simultaneous reduction map $`E(\mathbb Q)/D\to B_S/D`$ is injective for all large $`X`$. In fact reductions at good primes in $`[X/2,X]`$ suffice. Consequently $`D^r\mid I(X)`$ and
```math
\log I(X)\ge (r-o(1))Y .
```

**Orbit comparison.** Enlarge $`\Sigma_E`$ to contain 2, the primes dividing $`dN`$ and those exceptional in the open-image theorems. At every remaining $`\ell`$, the module $`E[\ell]`$ is irreducible over $`\mathbb F_\ell`$, and the image on $`E[\ell^a]`$ contains the central scalar $`-1`$ for all $`a`$. In the CM case this uses the full Cartan over the CM field. A nonsplit Cartan acts irreducibly, while for a split Cartan complex conjugation interchanges the two possible invariant lines.

Fix $`m=\ell^a\le Y`$ and $`P\in E(\mathbb Q)`$ nonzero modulo $`\ell`$. Consider the two finite Galois sets of size $`m^2`$
```math
V=E[m],\qquad W=[m]^{-1}(\ell^{a-1}P).
```
The set $`[\,\ell\,]^{-1}(P)`$ has no point over $`F=\mathbb Q(E[m])`$. Otherwise its Kummer cocycle descends to $`H^1(\operatorname{Gal}(F/\mathbb Q),E[\ell])`$, which vanishes. Indeed commutation with the central $`-1`$ gives $`(-2)c(g)=(g-1)c(-1)`$ for a cocycle $`c`$. Therefore the translations of a chosen $`Q\in[\,\ell\,]^{-1}(P)`$ under the subgroup fixing $`F`$ form a nonzero stable subgroup of $`E[\ell]`$, hence all of $`E[\ell]`$ by irreducibility. On $`W=Q+V`$ this subgroup acts by those translations. Its orbit set is $`V/E[\ell]`$ via subtraction of $`Q`$. The residual Galois action on that quotient is linear, since every conjugate of $`Q`$ differs by an element of $`E[\ell]`$. Thus the number of Galois orbits on $`W`$ equals that on $`E[m/\ell]`$. On $`V`$ there is at least one additional orbit, because the fiber over zero contains zero and nonzero points.

**Detecting the difference at a small prime.** The finite étale algebras for $`V`$ and $`W`$ have degree $`m^2`$ and are unramified outside $`\ell N`$, independently of $`P`$. This follows from good reduction, properness and étaleness of multiplication by $`m`$ there. Their log discriminants are $`O_E(m^2\log(2m))`$ by the local different bound $`v_L(\mathfrak D_{L/\mathbb Q_p})\le e-1+e\,v_p(e)`$ with ramification index $`e`$.

For a fixed smooth nonnegative function $`w`$ supported in $`(1/2,1)`$ with integral one, the ERH prime-ideal formula for either set $`U`$ gives
```math
\sum_{p\nmid\ell N}(\log p)w(p/X)\#U^{\mathrm{Frob}_p}
= X\,\#(U/\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q))
 +O_{E,w}(m^2\sqrt X\log(2m)).
```
Indeed apply the smoothed explicit formula to each field orbit. For degree $`n`$ and absolute discriminant $`\Delta`$, the pole contributes $`X`$ and the zeros contribute $`O_w(\sqrt X(\log\Delta+n))`$ by rapid decay of the Mellin transform, ERH and the unit-interval zero count $`O(\log\Delta+n\log(2+|\gamma|))`$. The archimedean and trivial terms are absorbed by the same bound. Terms with rational prime power exponent at least two cost $`O_w(n\sqrt X)`$ by Chebyshev's estimate summed over exponents. Removing primes dividing $`\ell N`$ costs $`O_{E,w}(n\log(2m))`$. The degree-one primes in each orbit field count precisely the Frobenius fixed points in that orbit.

Taking $`c_E`$ sufficiently small, the difference of the two weighted sums is positive uniformly in $`m`$ and $`P`$. Thus for some $`p\in[X/2,X]`$ the numbers of fixed points differ. At any allowed prime either $`W(\mathbb F_p)`$ is empty or it is a translate of $`V(\mathbb F_p)`$. It follows that $`\ell^{a-1}P`$ is not in $`mE(\mathbb F_p)`$. Since $`\ell`$ does not divide the rational torsion order, these classes exhaust the nonzero elements killed by $`\ell`$ in $`E(\mathbb Q)/m`$. Any nonzero kernel would meet that subgroup. Injectivity follows for $`m`$, and then for $`D`$ by the Chinese remainder theorem. Finally $`\log D=\psi(Y)-O_E(\log Y)\sim Y`$. There is no union-bound loss over the choices of $`P`$, since the argument gives a deterministic estimate with uniform error for each one.

## 5. An ERH upper bound by an elementary sieve

Under the same additional input,
```math
\log I(X)\ll_E \frac{X\log\log X}{\log X},
\qquad
\log|J_S|=\log P(t)+O_E\left(\frac{X\log\log X}{\log X}\right)
```
where the second assertion assumes finite $`\mathrm{Sha}`$. Use section 2 with $`M=\log X`$, $`z=X^{1/100}`$, and sieve out the auxiliary primes $`q`$ in $`(2M,z]`$. In the non-CM case use all such primes. In the CM case divide the counted primes $`p`$ into split and inert primes in the CM field. For split $`p`$ use split auxiliary primes, and for inert $`p`$ use all auxiliary primes, since $`N_p=p+1`$.

Here are details for the required uniformity. For each of these cases and a squarefree product $`b\le z^2`$ of allowed primes, the count of good primes $`z<p\le X`$ in that case with $`b\mid N_p`$ equals
```math
A\,g(b)+O_E(\sqrt X\, b^8\log X)
```
with $`A=\operatorname{Li}(X)`$ or $`\operatorname{Li}(X)/2`$ respectively. This uses the classical effective Chebotarev theorem under Dedekind ERH for the division field, or the cyclotomic field for inert $`p`$, adjoining the fixed CM field when applicable. Its degree is $`O_E(b^4)`$ and the log discriminant is $`O_E(b^4\log(2b))`$ by the same different estimate. The stated loose error allows summing a bound $`O(\sqrt X(\log\Delta+n\log X))`$ for each conjugacy class over at most $`n`$ classes. Removing primes up to $`z`$ is harmless.

The density factor $`g`$ is multiplicative by the open image statements after the finite exceptional set is excluded. The three local probabilities are
```math
g(q)=\frac{1}{q}+O(q^{-2}),\qquad
g(q)=\frac{2}{q-1}-\frac{1}{(q-1)^2},\qquad
g(q)=\frac{1}{q-1},
```
respectively. In the first case the extra matrices beyond the distinct-eigenvalue classes in section 2 have both eigenvalues one, and comprise $`O(q^2)`$ elements. In the second case one of two diagonal entries must be one. In the third use the cyclotomic condition $`p\equiv-1\bmod q`$.

For squarefree products $`a\le z`$ of allowed primes let $`F(a)=\prod_{q\mid a}(1/g(q)-1)`$ and $`G=\sum_{a\le z}1/F(a)`$ with this support. Choose real weights by triangular inversion of
```math
\sum_{a\mid b,\ b\le z}g(b)\lambda_b
=\frac{\mu(a)}{F(a)G}.
```
Then $`\lambda_1=1`$ and $`|\lambda_b|\le\prod_{q\mid b}(1-g(q))^{-1}\le b`$. The count of primes surviving the sieve is at most the sum of $`(\sum_{b\mid N_p}\lambda_b)^2`$ over the case in question. Its main term is $`A/G`$, by expanding
```math
g([b,c])=g(b)g(c)\sum_{a\mid(b,c)}F(a).
```
The error is $`O_E(\sqrt X\,z^{20}\log X)`$ by the weight bound and the above Chebotarev estimate.

Finally $`G\gg_E\log z/\log M`$. Restrict the Euler product $`\prod(1+1/F(q))`$ to allowed primes up to $`z^{1/10}`$. It has size comparable with $`\log z/\log M`$ by Mertens' theorem, using progression classes of fixed modulus in the split case. Under the normalized product weights the expected log of the chosen product is $`\sum g(q)\log q\le(\log z)/2`$ for large $`X`$ by the same prime estimates. At least half the mass therefore lies below $`z`$. This proves the bound on $`G`$. There are $`O_E(X\log\log X/(\log X)^2)`$ survivors, including every $`p>z`$ for which a prime above $`X/M`$ divides $`N_p`$. Inserting this count in the least-common-multiple argument proves both estimates.

## 6. One sparse set determines every reduction kernel at every cutoff

The rest of this note does **not** assume ERH. Retain finite $`\mathrm{Sha}`$. For a set $`W`$ of good primes put $`W_X=W\cap[1,X]`$, and put $`S_X=S(\log X)`$. There is a single set $`U`$ of good primes of relative density zero such that, for every $`X`$ and every $`U_X\subseteq S'\subseteq S_X`$,
```math
\begin{split}
\Lambda_{S'}&=\Lambda_{S_X},\\
J_{S'}&=J_{U_X}\oplus\bigoplus_{p\in S'\setminus U_X} H_p,
\qquad H_p\simeq E(\mathbb F_p)^\vee.
\end{split}
```
Here $`H_p`$ is one fixed subgroup of global torsors supported locally at $`p`$ and at **earlier primes of $`U`$ only**. Thus the splittings are compatible with inclusions. For every positive integer $`n`$ the actual kernels of the Selmer reduction maps
```math
K_n(S')=\ker\big(\operatorname{Sel}_n(E)\longrightarrow B_{S'}/nB_{S'}\big)
```
are equal to $`K_n(S_X)`$. The same is true of the subgroups $`\mathrm{Sha}(E)\cap nJ_{S'}`$. In particular this applies far beyond the range of bounded $`n`$ considered in [`divisibility.md`](divisibility.md). It requires a specially chosen set of retained primes.

**Construction.** Put $`D_p=E(\mathbb F_p)^\vee`$. For each prime power $`q=\ell^j`$, use the maps
```math
f_{p,q}:D_p[q]\longrightarrow \operatorname{Sel}_q(E)^\vee
```
dual to local Kummer evaluation followed by reduction. Process the good primes $`p`$ in increasing order. Add $`p`$ to $`U`$ precisely if, for some prime power $`q`$ dividing the exponent of $`E(\mathbb F_p)`$, the image of $`f_{p,q}`$ is not contained in the subgroup generated by the images of $`f_{v,q}`$ for $`v\in U`$ with $`v<p`$.

If $`p\notin U`$, choose a cyclic decomposition of $`D_p`$ into prime-power factors. Each generator $`\eta`$ of order $`q`$ has an image canceled by a tuple of characters in $`D_v[q]`$ at earlier selected primes. By finite Poitou–Tate duality the resulting tuple lifts to a class of $`H^1(\mathbb Q,E)[q]`$. This is exactly the finite Kummer argument of section 1 of [`divisibility.md`](divisibility.md) and uses no injectivity of reduction when $`v\mid q`$. The lift has order exactly $`q`$ by its $`p`$-coordinate. Together the chosen lifts define $`H_p`$ mapping isomorphically to $`D_p`$. No lift for another unselected prime has a nonzero coordinate at $`p`$. Subtracting the lifts of all the unselected coordinates proves the direct sum.

The identity $`[E(\mathbb Q):\Lambda_{S'}]|J_{S'}|=h|B_{S'}|`$ and the splitting give the same point index for all intermediate sets, so nested kernels coincide. Also $`|J_{S'}[n]|/|B_{S'}[n]|`$ is unchanged for every $`n`$. The first identity of section 1 in the divisibility note gives
```math
|K_n(S')|=n^r|E(\mathbb Q)[n]|\frac{|J_{S'}[n]|}{|B_{S'}[n]|}.
```
Again nesting proves equality of the kernels. The assertion about $`\mathrm{Sha}(E)\cap nJ_{S'}`$ follows from the direct sum since $`\mathrm{Sha}(E)\subseteq J_{U_X}`$.

**Size of $`U`$.** Write $`L_X=\operatorname{lcm}_{p\in S_X}N_p`$. For each $`q=\ell^j`$ the number of strict increases in the subgroup generated by the selected images is bounded by
```math
\log_\ell|\operatorname{Sel}_{\ell^j}(E)|
\le rj+\log_\ell(dh).
```
Every selected prime up to $`X`$ has witnessed such an increase for at least one $`q\mid L_X`$. For $`\ell\le\sqrt{2X}`$ sum this bound up to $`j\le\log(2X)/\log\ell`$, giving in total $`O_E(\sqrt X\log^2 X)`$. For larger $`\ell`$ only $`j=1`$ is possible. There are at most $`2\log L_X/\log X`$ such prime divisors of $`L_X`$. Section 2 proves this is $`o(X/\log X)`$, establishing the asserted sparsity. With the added ERH hypothesis, section 5 gives $`|U_X|\ll_E X\log\log X/(\log X)^2`$ instead.

## 7. A fixed sparse deletion changes the absolute constant

For each real $`u>0`$ there is a single set $`T`$ disjoint from $`U`$ such that $`|T_X|=O_{E,u}(\log X)`$ and
```math
\frac{\prod_{p\in S_X\setminus T_X}(N_p/p)}
     {\prod_{p\in S_X}(N_p/p)}
=u+O_{E,u}(X^{-1/2}).
```
Every conclusion of section 6 applies simultaneously to these deletions for all cutoffs and all $`n`$. This sharpens the perturbation argument in section 4 of [`divisibility.md`](divisibility.md).

Indeed let $`b_p=-\log(N_p/p)`$. In every sufficiently large dyadic block $`[Y,2Y)`$, Sato–Tate, including the CM case, gives $`\gg_E Y/\log Y`$ primes of each sign with $`c/\sqrt Y\le |b_p|\le C/\sqrt Y`$ for fixed positive $`c,C`$. One can take the primes with $`\pm a_p>\sqrt p`$ and use Hasse. Removing $`U`$ leaves the same lower bound. Starting in a sufficiently large block, add distinct available primes to $`T`$ in increasing order with sign directed toward $`\log u`$, stopping in that block at the first crossing or exact hit. The initial block can cover any fixed target since the available sum for either sign tends to infinity. Its final error is at most $`C/\sqrt Y`$. In every subsequent block the initial error is at most $`C\sqrt2/\sqrt Y`$, so the next crossing takes at most $`1+\lceil C\sqrt2/c\rceil`$ terms. The error throughout each such block is $`O(Y^{-1/2})`$. An exact hit needs no more terms. Exponentiating the partial sums proves the claim.

Only the factors at deleted primes change in the local volume. The unnormalized torsor groups do change by the direct summands in section 6. This argument does not contradict a comparison for the original, unmodified prime cutoff.

## Remaining issue

The logarithmic estimates control extremes of the two finite factors separately. Even an additive error bounded independently of $`X`$ in the logarithm of their product could hide the entire BSD discrepancy. Neither these estimates nor the finite component decomposition identifies the required absolute constant.
