# Variable modular units and the two regulator tests

This note concerns possible comparisons between [`fricke.md`](fricke.md) (1), (5) and [`reciprocity.md`](reciprocity.md) (17). It tests three operations with modular units at levels varying with a prime $`q`$.

* A simultaneous finite translation norm cannot realize the arithmetic tensor at all large primes if every summand has even one slot whose multiplication norm is a unit outside a fixed set and $`q`$. The other slots are unrestricted. The obstruction persists for rationally descended diagonal traces with arbitrary denominators.
* If the remaining scalar data are determined modulo auxiliary primes by Frobenius information invariant under the central shifts of the height matrix, there is a stronger obstruction. The primes of agreement have density zero.
* On the real side, retaining the product of the logarithms upstairs and tracing over the same marked points in every slot gives a vanishing normalized modular-symbol average for a class of Siegel labels. This argument does not require descent of the tensor.

Sections 6–8 give a positive construction with a *nonuniform* integral sum of exactly $`q`$ simultaneous Galois translates. It gives both real limits using the same ordinary logarithm in every slot. Its dependence on the initial Fricke profile remains essential. Section 9 shows that even a single automorphism of the full cyclotomic field can give any prescribed real limit while keeping all the indicated prime-level reductions. All statements use the specified operations. They do not rule out comparisons outside these classes. In particular the rational factors $`U(n),Y(n)`$ of the Fricke note have moving prime support, and its prescribed coefficient $`2q^3`$ is essential in the real evaluation.

## 1. A test killing one slot

Let $`E/\mathbb Q`$ have rational rank $`r\ge1`$. Use $`K=\mathbb Q(E)^\times`$, and the Poincaré lifts, integral relation tensor $`R_q^{\rm ten}`$ and simultaneous norm $`\mathcal D_q`$ of the reciprocity note. Thus for $`H_q=E(\mathbb F_q),\ h_q=|H_q|`$,
```math
\mathcal D_q(T)=\sum_{R\in H_q}(t_R^*)^{\otimes r}\operatorname{red}_q T,
  \qquad
  \mathcal D_q(\mathscr C)=R_q^{\rm ten}.
```
Here $`\mathscr C`$ is the fixed arithmetic tensor and $`R_q^{\rm ten}`$ is a constant tensor. Reduction on a function divides out its generic vertical power of $`q`$ first. This is a homomorphism into $`\mathbb F_q(E)^\times`$.

Fix a finite set $`S`$ of primes and a positive integer $`n`$. Enlarge $`S`$ to contain the prime divisors of $`n`$, all bad primes and the fixed exclusions of the arithmetic construction. For $`q\notin S`$ let
```math
U_{S,q}=\mathbb Z[1/p:p\in S\cup\{q\}]^\times\subset K,\qquad
 N_n f=\operatorname{Norm}_{[n]:E\to E}(f).
```
For each $`q`$ allow an arbitrary integral tensor $`T_q\in K^{\otimes r}`$ subject only to
```math
(N_n)^{\otimes r} T_q\longmapsto 0
        \quad\text{in } (K/U_{S,q})^{\otimes r}\otimes\mathbb Q.    \tag{1}
```
For example (1) holds if in every pure summand at least one slot $`f`$ has $`N_n f\in U_{S,q}`$. There are no bounds on the number, degrees or heights of the summands, and the coefficients may depend arbitrarily on $`q`$.

**Proposition.** Fix integers $`B,L`$ with $`L\ne0`$. On a positive-density set of primes $`q`$, independent of $`T_q`$ and $`B`$, it is impossible to have
```math
B\,\mathcal D_q(T_q)= L R_q^{\rm ten}.           \tag{2}
```
The same holds for equality after symmetrization, and therefore for the corresponding augmentation comparisons which imply symmetrized equality. The statement also allows $`B`$ to vary at every prime.

First, the quotient $`K/U_{S,q}`$ is free abelian. Its subgroup of constants is free on the remaining rational primes and its quotient by the constants embeds by the divisor map in a free abelian group. The resulting sequence splits. Hence (1) holds integrally. In particular there is no operation of reducing rational tensor coefficients with a denominator divisible by the test exponent.

Use the fixed-prime finite-group result of [`transfer.md`](transfer.md) §2, including its central shifts from [`order.md`](order.md). For each sufficiently large odd prime $`\ell\nmid nL,\ \ell>r`$, there is a positive-density set of good primes $`q`$ satisfying
```math
\begin{gathered}
        q\equiv1\pmod\ell,\qquad
        \ell\nmid h_q,\qquad
        p\in(\mathbb F_q^\times)^\ell\quad(p\in S),\\
                     \det H(q,\ell)\ne0,\\
  H_{ij}(q,\ell)=h_q^{-1}
       \lambda\!\left(\operatorname{red}_q([h_q]W_{ij})\right)
                    \quad\text{in }\mathbb F_\ell,                \tag{3}
 \end{gathered}
```
where $`\lambda:\mathbb F_q^\times\to\mathbb F_\ell`$ is any surjective exponent. Here $`W_{ij}`$ is the normalized lift of the arithmetic note. To justify simultaneity, work over $`\mathbb Q(\mu_\ell)`$ in the finite compositum of the residual 1-motive field and the Kummer fields of the rational primes in $`S`$. The elliptic action contains $`-I`$ for large $`\ell`$, also for CM by the Cartan subgroup. Lift $`-I`$ to this compositum, and raise the lift to the $`\ell`$-th power. This kills the rational Kummer characters while keeping $`-I`$, so $`T-I`$ is invertible for the elliptic block $`T`$. The central commutators in the cited result fix the rational characters and permit all symmetric shifts of $`H`$. The determinant on that affine space is a nonzero polynomial of degree $`r`$, as seen on scalar shifts. Pick an invertible value and apply ordinary Chebotarev to its conjugacy class. This proves (3) without a hypothesis on zeros of zeta functions.

At such a $`q`$ extend $`\lambda`$ arbitrarily from constants to a homomorphism
$`\widetilde\lambda:\mathbb F_q(E)^\times\to\mathbb F_\ell`$. This is possible by the same free-divisor splitting. For $`R\in H_q`$ use the functional on $`K`$
```math
f\longmapsto
         \widetilde\lambda\left(t_{nR}^*\operatorname{red}_q(N_n f)\right).
```
It kills $`U_{S,q}`$ on the **output** of $`N_n`$, since $`q`$ is removed in generic reduction, the primes of $`S`$ are $`\ell`$-th powers, and signs are killed. Also
```math
t_{nR}^*\operatorname{red}_q(N_n f)
                        =N_n(t_R^*\operatorname{red}_q f).
```
Indeed the multiplication map is finite étale on the good model at $`q\nmid n`$. After removal of the vertical powers the equality of norms under reduction follows by the determinant of multiplication at the generic point of the special fiber. The translation identity follows by permuting the fibers. Thus applying $`(\widetilde\lambda N_n)^{\otimes r}`$ to the left side of (2), with the outputs multiplied in $`\mathbb F_\ell`$, gives zero term by term in the sum over $`R`$ by (1).

On constants $`N_n`$ raises to the $`n^2`$-th power. The same functional on the right side yields
```math
L n^{2r}h_q\det H(q,\ell)\ne0.            \tag{4}
```
Indeed for a positive relation matrix $`U`$ of the rational basis the reduced entries of $`WU`$ are torus elements and their exponent matrix is $`HU`$, by first multiplying by $`h_q`$. The relation tensor has multiplier $`h_q/\det U`$, giving (4). Symmetrization multiplies the result by $`r!`$, which is invertible. The map on the group ring sending $`[x]`$ to $`x^{\otimes r}`$ kills the $`(r+1)`$-st augmentation power and sends a product of $`r`$ differences to the symmetrized tensor, by inclusion-exclusion. This proves the proposition.

This obstruction differs from fixed-tensor rigidity. It uses a single fixed auxiliary $`\ell`$ and detects a positive-density set of failures even for completely different tensors at different testing primes. For unrestricted $`q`$-dependence it does not prove density zero for the primes of agreement.

## 2. Modular units and descent from a common cover

Take a fixed modular parametrization $`\varphi:X_0(N)\to E`$ sending the infinity cusp to the origin. Use the standard Manin–Drinfeld torsion property of cusp differences, so some fixed $`n`$ kills the images of all cusps. Let $`\pi:X\to E`$ factor through $`X_0(N)`$, with $`X`$ a higher-level modular curve of level dividing $`Dq^a`$ for fixed $`D`$ divisible by $`N`$ and variable $`q,a`$. Work over a number field $`F`$ defining the curve, maps and functions if necessary. Take $`S`$ to contain the primes dividing $`6Dn`$ as well as the previous exclusions.

If $`f`$ is a modular unit on $`X`$ with $`f,f^{-1}`$ integral over the polynomial ring in $`j`$ over the integers of $`F`$ away from $`S\cup\{q\}`$, then
```math
N_n N_\pi f\in\mathcal O_{F,S\cup\{q\}}^\times.
                                                                        \tag{5}
```
In fact the pushforward of its degree-zero divisor is supported on the cusp images and vanishes after applying $`[n]_*`$. The resulting constant is a unit away from the indicated places. For detail, start with a valuation of $`F(E)`$ at the generic point of a good special fiber outside the fixed exceptions and $`q`$. Under the fixed maps $`[n]`$ and $`\varphi`$, every prolongation to the function field of $`X_0(N)`$ lies over a generic point of the special fiber there, since the fixed maps are finite on the models after finitely many exclusions. The function $`j`$ is integral at these generic points. It remains integral in all prolongations to $`F(X)`$, so $`f`$ and its inverse have nonnegative valuations there. The valuation formula for the norm proves the claim. This needs no common model for the varying covers.

For example one can use genuine modular functions obtained by raising the usual Siegel units of level $`M\mid Dq^a`$ to power $`12M`$. To recall the integrality check, take the product of $`Z-f\circ\gamma`$ over the cosets of a full congruence subgroup on which $`f`$ is invariant. Its coefficients are level-one modular functions holomorphic away from the cusp. The Siegel product expansion at each cusp has, up to a power of the cusp parameter, leading coefficient a root of unity times possibly a factor $`1-\zeta_M^b\ne0`$, and a power series integral away from $`M`$. This holds for the inverse as well because that leading coefficient is a unit away from $`M`$. Using the usual Siegel transformation law to permute the labels, one gets Laurent coefficients integral away from $`6M`$ throughout the product. The invariant coefficients are polynomials in $`j`$, and subtracting successive powers of $`j`$ starting at the leading pole shows that their polynomial coefficients are integral away from $`6M`$. This gives the indicated integrality after enlarging $`F`$ if necessary. Products, integral powers and multiplication by units outside $`S\cup\{q\}`$ preserve it. Arbitrary scalar rescaling of a modular unit need not preserve it.

Translating $`N_\pi f`$ on $`E`$ by any point leaves its constant in (5) unchanged. Thus one such factor per pure tensor suffices for (1) for slotwise norms, with all other slots unrestricted. The same conclusion holds if the functions are first multiplied in a slot and every factor in that slot has the indicated property.

One might try to preserve correlations between the slots by tracing all of them together. Write $`d_\pi=\deg\pi`$ and let $`L'`$ be a Galois closure of $`F(X)/F(E)`$. Inside the rationalized tensor of $`L'^\times`$ define the diagonal trace by
```math
\operatorname{Tr}^{\Delta}_\pi(f_1\otimes\cdots\otimes f_r)
          =\sum_{\sigma:F(X)\hookrightarrow L'\, /F(E)}
                             \bigotimes_i \sigma f_i .
```
If this trace or a linear combination of such traces is the pullback of a rational tensor on $`E`$, the descended value of the combination is obtained by replacing each displayed trace by
```math
d_\pi^{\,1-r}\bigotimes_i N_\pi f_i.             \tag{6}
```
Indeed apply the norm of $`L'/F(E)`$ in each slot, enlarging to one common Galois closure for all terms. The descended side acquires the $`r`$-th power of its degree. In each term every embedding contributes the same slotwise norm, raised to the relative degree over the embedded field. Dividing gives (6). This argues only after rationalization. Invariance under simultaneous Galois action alone need not imply descent.

Now suppose an **integral** $`T_q`$ on $`E/\mathbb Q`$ pulls back rationally to such a combination, with one slot satisfying (5) per summand. If needed take the norm from $`F(E)`$ to $`\mathbb Q(E)`$ separately in each slot after (6). It commutes with the multiplication norm by transitivity and carries the indicated constants to $`U_{S,q}`$. Any factor of $`[F:\mathbb Q]^r`$ is harmless in (1). Thus (1) follows rationally and hence integrally by §1. This includes rational normalizations with denominators divisible by $`\ell`$ or $`q-1`$, whenever an integral representative as specified exists.

For an elementary special case take the full level-$`q`$ cover over $`X_0(N)`$ and a Siegel unit labeled by a nonzero vector of $`\mathbb F_q^2`$. The individual norm to $`X_0(N)`$ is independent of the label modulo roots of unity, or exactly for powers removing the multipliers. Indeed $`\Gamma_0(N)`$ surjects onto $`\mathrm{SL}_2(\mathbb F_q)`$ for $`q\nmid N`$, by the upper and lower elementary matrices with the lower parameter a multiple of $`N`$. This group acts transitively on nonzero vectors and the norm is invariant under its deck action. Consequently if the only dependence on $`a\in\mathbb F_q^\times`$ in each slot is such a change of nonzero label, the sum of the descended tensors with weights $`D S(a/q)`$ vanishes rationally by $`\sum_a S(a/q)=0`$ at positive analytic rank. Any integral lift of that zero inside $`K^{\otimes r}`$ has order dividing two, by the free-divisor splitting and the torsion of $`\mathbb Q^\times`$.

## 3. A stronger exclusion with restricted dependence on Frobenius

Here is a useful sufficient condition for density zero. Keep $`n,B,L`$ fixed with $`L\ne0`$. Suppose $`(N_n)^{\otimes r}T_q`$ is a constant tensor for each $`q`$. Apply $`\lambda^{\otimes r}`$ to its generic reduction and denote the result by $`J(q,\ell)`$. Equation (2) would imply
```math
B J(q,\ell)=L n^{2r}\det H(q,\ell)
                \qquad(\ell\mid q-1,\ \ell\nmid h_q),               \tag{7}
```
because all $`h_q`$ translated constant tensors agree. The same argument applies to any scalar equality giving (7).

For every sufficiently large fixed $`\ell`$ assume the left side is a function of Frobenius in a finite Galois extension containing the residual 1-motive field. Use the common exponent convention of [`transfer.md`](transfer.md) §2, so equality in (7) is conjugacy invariant. Require that the left side be unchanged under a subgroup acting on $`H`$ by **all symmetric shifts** and fixing $`T,U,L_{\rm block}`$ in the block representation of that note. These assumptions concern $`q\equiv1\bmod\ell,\ \ell\nmid h_q`$, outside finitely many primes for each fixed $`\ell`$. For instance exponents of fixed rational units given modulo $`\ell`$ by polynomial functions of $`q,a_q`$ have this property, as does adjoining any finite abelian Frobenius data. Indeed lift the commutators used in the transfer note as commutators to the larger group. They act trivially in an abelian quotient and on the rational Kummer characters, as their two entries lie in the cyclotomic kernel. The hypothesis is not automatic for coefficients computed from the individual modular symbols at conductor $`q`$.

Condition on the cyclotomic character being one. The singular condition $`\det(T-I)=0`$ has probability $`O_E(1/\ell)`$. On the complement, along any of the shift orbits the difference in (7) is a nonzero degree-$`r`$ polynomial in the symmetric entries. Even along scalar shifts its leading coefficient is nonzero for $`\ell\nmid Ln`$, so at most a proportion $`r/\ell`$ satisfies (7). By ordinary Chebotarev, for this fixed $`\ell`$ the primes with $`q\equiv1\bmod\ell`$ where either singularity or (7) occurs have density $`O_{E,r}(\ell^{-2})`$.

For a finite block of such primes $`\ell`$, the upper density of primes passing all the required comparisons is consequently bounded by
```math
\prod_{\ell\ {\rm in\ block}}\left(1-\frac1{\ell-1}\right)
                       +O_{E,r}\left(\sum_{\ell\ {\rm in\ block}}\ell^{-2}\right).
```
The product counts the primes missing the block by Dirichlet's theorem. Increase the upper endpoint and then the lower endpoint to prove density zero. There is no uniform Chebotarev error requirement in this argument.

## 4. The real diagonal average without tensor descent

Assume positive analytic rank and write $`S(a/q)`$ for the real modular symbol of [`symbols.md`](symbols.md). For $`q\nmid N`$ we use
```math
\sum_{a\in\mathbb F_q^\times} S(a/q)=0,\qquad
        \max_a |S(a/q)|\ll_E \log q .                              \tag{8}
```
Let $`\tau`$ be in the standard fundamental domain, $`Y=\Im\tau`$, and $`A_\tau=\mathbb C/(\mathbb Z\tau+\mathbb Z)`$. For $`z=x\tau+y\ne0`$ write $`G_\tau(z)=\log|g_{(x,y)}(\tau)|`$ for the logarithm of the Siegel function in the usual product convention, before any integral power. A logarithm of an integral power is divided by that power. This gives well-defined real logarithms modulo the lattice. In the discrete calculations set $`G_\tau(0)=0`$. This is only a convention for sampling, not the logarithm of a unit.

Fix an integer $`D_0\ge1`$ and points $`V_i\in A_\tau[D_0]`$. The $`V_i`$ may vary with $`\tau`$. For each $`i`$ take any polynomial $`p_i\in\mathbb F_q[X]`$ of degree at most a fixed $`d\ge1`$. Let $`B_q`$ be the full $`A_\tau[q]`$ or any nonzero cyclic subgroup of it. Then
```math
\begin{aligned}
 &\left|\frac1q\sum_{a\in\mathbb F_q^\times} S(a/q)
      \frac1{|B_q|-1}\sum_{U\in B_q\setminus\{0\}}
                \prod_{i=1}^r G_\tau(V_i+p_i(a)U)\right|\\
 &\hspace{45mm}\ll_{E,r,D_0,d}
                \frac{\log q}{q}(Y+\log q)^r .                    \tag{9}
 \end{aligned}
```
The same bound applies to products of log ratios by expansion. In particular it covers the ratio with labels $`aU,U`$ in every slot. Labels that are identically zero with zero shift must be excluded in a modular-unit application. If each such polynomial is nonzero one can simply omit its exceptional roots, at the same cost as the right side of (9). The estimate is for normalized averaging, with the same $`U`$ in all slots.

### Fourier bound for the sampled logarithm

Use the probability metric $`|dz|^2/Y`$ of area one. Off zero the logarithm has Laplacian $`-2\pi`$, and at zero a logarithmic singularity of coefficient one. Indeed in $`0<x<1`$ the explicit formula is
```math
G_\tau(x\tau+y)=-\pi Y B_2(x)
   +\sum_{j\ge0}\log|1-e((j+x)\tau+y)|
   +\sum_{j\ge1}\log|1-e((j-x)\tau-y)| ,
```
where $`B_2(x)=x^2-x+1/6`$ and $`e(t)=e^{2\pi i t}`$. The logarithms are harmonic off their zeros and the quadratic term gives the constant Laplacian. The formula matches across the edges by shifting the product indices, and its mean is zero by the circle mean for each logarithm and the zero integral of $`B_2`$. Thus the Fourier coefficient at $`e(mx+ny)`$, $`(m,n)\ne(0,0)`$, is
```math
-\frac{Y}{2\pi |m-n\tau|^2}.
```
Multiply by $`e^{-\pi\epsilon |m-n\tau|^2/Y}`$ with $`\epsilon=(D_0^2 q^4Y)^{-1}`$ to obtain the smoothed function $`G^\epsilon`$. The sum of absolute Fourier coefficients is $`O_{D_0}(Y+\log q)`$. At $`n=0`$ it is $`O(Y)`$, and for $`n\ne0`$ summing over $`m`$ first gives $`O(|n|^{-1}e^{-\pi n^2/(D_0^2q^4)})`$, by comparison to the integral of $`(t^2+n^2Y^2)^{-1}`$ and its maximum.

At every nonzero point of $`A_\tau[D_0q]`$ the difference from $`G_\tau`$ is $`O_{D_0}(q^{-4})`$. To see this, the shortest nonzero lattice length in the metric is $`1/\sqrt Y`$, so the distance of the point to the lattice is at least $`1/(D_0 q\sqrt Y)`$. The difference $`G_\tau-G^\epsilon`$ off zero is
```math
-\frac12\int_0^\epsilon (K_t-1)\,dt,\qquad
     K_t(z)=\frac1t\sum_{\omega\in\mathbb Z\tau+\mathbb Z}
                       e^{-\pi |z+\omega|^2/(tY)}.
```
This follows from the Fourier coefficients and Poisson summation. For $`t\le\epsilon`$ the kernel at the indicated points is at most $`C t^{-1}\exp(-c/(D_0^2q^2Yt))`$. Indeed extract half the exponent using the distance bound, then sum the remaining Gaussian over the separated lattice by counting points in annuli. The integral of this bound is exponentially small in $`q^2`$.

On $`B_q`$ take Fourier coefficients with the normalized counting measure. Restricting a translate of $`G^\epsilon`$ to $`B_q`$ does not increase the sum of absolute coefficients, by grouping the characters. The error off zero adds $`O(|B_q|q^{-4})`$. Changing one value at the singular point to zero costs at most the supremum of $`G^\epsilon`$ in this Fourier norm. Hence for every shift as above,
```math
\sum_{\xi\in B_q^\vee}
             \big|\widehat{G_\tau(V_i+\cdot)}(\xi)\big|
                        \ll_{D_0} Y+\log q .                       \tag{10}
```

### Proof of (9)

Average over all $`U\in B_q`$, including zero. The zero input has a product independent of $`a`$ and hence contributes nothing by (8). The change of normalization costs at most a factor two. In the product of Fourier series, the surviving tuples satisfy
```math
\sum_i p_i(a)\xi_i=0
                         \quad\text{in }B_q^\vee .
```
If this vector polynomial vanishes identically, the sum over $`a`$ is zero by (8). Otherwise at least one coordinate has at most $`d`$ roots. The absolute sum over $`a`$ is then $`O_E(d\log q)`$. Applying (10) in every slot proves (9).

For the fixed map $`\varphi:X_0(N)\to E`$ one may integrate (9) against the measure obtained from probability Haar on $`E(\mathbb R)`$ or $`E(\mathbb C)`$ by averaging over the complex preimages on $`X_0(N)`$ with multiplicity. This is a common choice of sheets on the fixed base, followed by the indicated average of the varying marked points. All moments of $`Y`$ are finite. Indeed $`Y=O(1+\log^+|j|)`$ in the fundamental domain. Near each cusp $`P`$ the function $`j`$ has a pole of finite order and the local map to $`E`$ has finite ramification index. Thus $`Y`$ is at most a constant times one plus the absolute logarithm of the distance to $`\varphi(P)`$ downstairs. This is integrable to every finite power for either Haar measure. The integrated bound is therefore $`O((\log q)^{r+1}/q)`$. The same reasoning allows fixed bounded linear combinations and coefficients of total absolute size $`o(q/(\log q)^{r+1})`$, independent of $`a`$. An unnormalized sum over a growing cover need not obey that conclusion.

### Nonuniform averages on a marked line

If the $`p_i`$ are affine, fix $`U_0`$ of order $`q`$ and let $`U=tU_0`$ for a probability distribution $`\nu`$ on $`\mathbb F_q^\times`$ independent of $`a`$. Replace the inner average in (9) by this expectation. A bound valid without uniformity is
```math
O_{E,r,D_0}\big(\|\nu\|_2\log q\,(Y+\log q)^r\big),
                       \qquad \|\nu\|_2^2=\sum_t \nu(t)^2.          \tag{11}
```
In fact a tuple of Fourier frequencies on this line gives a factor
```math
\sum_t \nu(t)e(bt/q) A_q(-ct),\qquad
         A_q(m)=q^{-1}\sum_a S(a/q)e(-ma/q)
```
for $`b,c\in\mathbb F_q`$. This vanishes at $`c=0`$. Otherwise Cauchy–Schwarz and Parseval give the bound $`\|\nu\|_2(\sum_m|A_q(m)|^2)^{1/2}\ll_E\|\nu\|_2\log q`$. Use (10) again. In particular averaging uniformly over any $`q^\delta`$ or more generators for fixed $`\delta>0`$ still has a vanishing limit for the stated normalizations.

## 5. The ordinary logarithm at one cyclotomic embedding

The unaveraged cusp example behaves differently. Take $`e_a=(1-e(a/q))/(1-e(1/q))`$ in the specified embedding of $`\mathbb Q(\mu_q)`$. For analytic rank $`r\ge2`$,
```math
\frac1q\sum_{a=1}^{q-1}S(a/q)(\log|e_a|)^r
        =-\frac{r L(E,2)}{2\Omega_E}(\log q)^{r-1}
                       + O_{E,r}((\log q)^{r-2}).                  \tag{12}
```
Thus simply omitting the average and using the same ordinary logarithm in every slot does not give the Fricke limit. The weighted embedding functionals in [`cyclotomic.md`](cyclotomic.md) are different.

To prove (12) write $`g(x)=\log|1-e(x)|`$ on $`0<x<1`$ and set the grid value at zero to zero. For each fixed $`j\ge1`$,
```math
\frac1q\sum_{a=1}^{q-1}S(a/q)g(a/q)^j
       =\sum_{m\ne0}\frac{a_{|m|}}{2|m|\Omega_E}
                         \widehat{g^j}(m)+O_{E,j,\epsilon}(q^{-1/4+\epsilon}).
                                                                        \tag{13}
```
Indeed the ordinary coefficients are $`O_j((1+\log |m|)^j/|m|)`$ by cutting off the two end intervals of length $`1/|m|`$ and integrating by parts on the rest, treating the first few $`m`$ separately. On the $`q`$-grid, summation by parts and total variation $`O_j((\log q)^j)`$ give the bound $`O_j((\log q)^j/|m|)`$ for $`1\le |m|\le q/2`$. Up to $`|m|\le\sqrt q`$ the difference between grid and ordinary coefficients is $`O_j(((\log q)^j+|m|)/q)`$. This follows from the end intervals of length $`1/q`$ and the variation of $`g^j e(-mx)`$ on the rest, using $`\int_0^1|g|^j<\infty`$. Apply the additive Fourier estimate (2) of [`symbols.md`](symbols.md) through $`q/2`$, using the zero mean in (8). The coefficient sum costs only $`O_j((\log q)^{j+1})`$. With $`|a_m|\ll_\epsilon m^{1/2+\epsilon}`$, both tails above $`\sqrt q`$ and the discrepancy below $`\sqrt q`$ are absorbed in (13), after reducing the input $`\epsilon`$.

For $`j=1`$ the ordinary coefficients are $`-1/(2|m|)`$ at nonzero $`m`$, giving $`-L(E,2)/(2\Omega_E)`$. Now $`\log|e_a|=g(a/q)-g(1/q)`$ and $`-g(1/q)=\log q-\log(2\pi)+O(q^{-2})`$. The constant term vanishes by (8), and the binomial expansion with (13) proves (12).

Equations (9) and (12) give distinct obstructions to the indicated natural contractions. Neither determines the real limit of a tensor chosen with a different archimedean prescription, or proves the finite modular-symbol congruences. Constructing a common comparison with the arithmetic tensor remains open.

## 6. Positive integral averages realizing the Fricke limit

Assume $`r\ge2`$ and continue to take $`q\nmid 6N`$ prime. Use the cyclotomic units and embedding of §5, the prime $`\mathfrak q=(1-e(1/q))`$, and put $`\sigma_j(e(1/q))=e(j/q)`$ for $`1\le j<q`$. In the tensor power of the unit group of the localization $`\mathbb Z[e(1/q)]_{\mathfrak q}`$ consider
```math
\mathcal T_q=\sum_{a=1}^{q-1}D S(a/q)e_a^{\otimes r},
                 \qquad l(v)=\log |v|
```
using a common symbol denominator $`D`$ and the ordinary complex modulus in this one embedding. We will construct a multiset of $`q`$ automorphisms $`\gamma_{q,i}`$, repetitions allowed, such that the integral operator
```math
P_q=\sum_{i=1}^q\gamma_{q,i}^{\otimes r}
```
satisfies
```math
\boxed{\begin{aligned}
     \operatorname{red}_{\mathfrak q}^{\otimes r}P_q
                          &=\operatorname{red}_{\mathfrak q}^{\otimes r},\\
     \frac{l^{\otimes r}(P_q\mathcal T_q)}{q^2D}
                          &= C_E/\Omega_E+O_E(1/\log q),\\
     \frac{l^{\otimes r}(P_q\mathcal W_q)}{q^2}
                          &=(-b)^r\operatorname{Reg}_E
                                           +O_E((\log q)^{-1/2}).
  \end{aligned}}                                                    \tag{14}
```
The third line assumes rank equality and uses the rational tensor and normalization of [`rational.md`](rational.md) (4), embedded into the same tensor space. The construction of the multiset uses only $`N,r`$, one fixed good prime $`p`$ and $`a_p`$, and the chosen $`q`$. It uses no leading coefficient or regulator.

The first line holds for every such multiset. The Galois action at the totally ramified prime fixes the residue field, and $`q`$ acts as one on a tensor group killed by $`q-1`$. The third line also holds for every such choice, because each automorphism fixes every rational slot. We give the particular choice for the second line.

### A uniform expansion at small embedding indices

Define the absolutely convergent pairings
```math
B_{j,k}=\sum_{m\ne0}\frac{a_{j|m|}}{2j|m|\Omega_E}\widehat{g^k}(m),
 \qquad B_j=B_{j,1}=-\frac1{2j\Omega_E}\sum_{m\ge1}\frac{a_{jm}}{m^2}.
```
By the coefficient estimates of §5,
```math
|B_{j,k}|\ll_{E,k,\epsilon} j^{-1/2+\epsilon}.
```
Uniformly for $`1\le j\le \sqrt q/2`$, replacing $`g(a/q)^k`$ by $`g(ja/q)^k`$ in (13) gives the main term $`B_{j,k}`$ and the same error $`O_{E,k,\epsilon}(q^{-1/4+\epsilon})`$. For $`|m|\le\sqrt q`$ use the additive estimate at $`jm`$, since $`|jm|\le q/2`$. In the remaining range $`m\mapsto jm\bmod q`$ is injective on the centered representatives. Writing $`|v|_q`$ for the least absolute residue, Cauchy–Schwarz bounds the tail of its discrete main terms up to a constant by
```math
(\log q)^k
       \left(\sum_{|m|>\sqrt q} m^{-2}\right)^{1/2}
       \left(\sum_{0<|m|\le q/2}
                  |a_{|jm|_q}|^2/|jm|_q^2\right)^{1/2}
                          \ll_{E,k,\epsilon}q^{-1/4+\epsilon}.
```
The ordinary tail and the grid discrepancies in §5 have the same bounds uniformly, using $`j^{-1/2+\epsilon}\le1`$ for small $`\epsilon`$.

Let $`L=\log q`$ in this section and put
```math
M_j(q)=\frac1q\sum_{a=1}^{q-1}S(a/q)(\log|\sigma_j e_a|)^r.
```
Since $`-g(j/q)=L-\log(2\pi j)+O(j^2/q^2)`$, the binomial expansion as in §5 yields
```math
\frac{M_j(q)}{rL^{r-1}}
       =B_j+
          O_{E,r,\epsilon}\left(
             \frac{j^{-1/2+\epsilon}\log(2j)}L+q^{-1/4+\epsilon}\right).
                                                                     \tag{15}
```
The appearance of $`B_j`$ is independent of $`r`$ because just one of the $`r`$ slots is needed at top degree after the constant term vanishes.

## 7. Nonnegative coefficients by a Hecke recurrence

Use the periodic continuous $`W`$ of [`fricke.md`](fricke.md) §2 and its even part $`W^+`$. Set $`w_n=\operatorname{Re}\widehat W(n)`$ for $`n\ge1`$. Then $`w_n=O_E(n^{-2})`$, and the Fricke pairing with the even distribution $`T`$ of that note gives
```math
\sum_{n\ge1}\frac{a_n}{n\Omega_E}\,w_n=C_E/\Omega_E.
```
Use the coefficients
```math
c_j=-\frac2j\sum_{d\mid j}\mu(j/d)d\, w_d .
```
They satisfy $`|c_j|\ll_E \sigma_{-1}(j)/j`$, where $`\sigma_{-1}(j)=\sum_{d\mid j}1/d`$. Since $`-\sum_{j\mid n}j c_j/(2n)=w_n`$, we get
```math
\sum_{j\ge1} c_j B_j=C_E/\Omega_E.           \tag{16}
```
Interchanging the sums is justified by the absolutely convergent bound with $`|a_{jm}|\ll_\epsilon(jm)^{1/2+\epsilon}`$ and $`\sum_{j\le X}\sigma_{-1}(j)\ll X`$. Thus the Fourier expansion only needs to hold under this pairing.

Fix any good prime $`p`$. For every $`j`$, $`x_t=B_{p^t j}`$, $`t\ge0`$, satisfies
```math
p x_{t+2}=a_p x_{t+1}-x_t .
```
Indeed the Hecke relation applies term by term at the index $`p^{t+1}jm`$, always divisible by $`p`$. For every $`h\ge2`$ it follows by induction that
```math
p a_{p^{h-2}} x_h-a_{p^{h-1}}x_{h-1}=-x_0 .
```
The case $`h=2`$ is the recurrence itself, and the transition uses the recurrence for $`a_{p^t}`$. Choose the smallest $`h\ge2`$ with $`a_{p^{h-1}}\le0`$. Such an $`h`$ exists since $`|a_p|<2\sqrt p`$ and
```math
a_{p^k}=p^{k/2}\frac{\sin((k+1)\theta)}{\sin\theta},
                       \qquad 2\sqrt p\cos\theta=a_p,\quad0<\theta<\pi .
```
Thus **both coefficients** of $`x_h,x_{h-1}`$ displaying $`-x_0`$ are nonnegative integers. For every negative $`c_j`$ distribute its absolute value with these multiplicities to indices $`p^h j`$ and $`p^{h-1}j`$. Keep all positive $`c_j`$ at their original indices. The resulting $`b_j'`$ satisfy
```math
0\le b_j'\ll_{E,p} \frac{\sigma_{-1}(j)}{j},
                  \qquad \sum_{j\ge1} b_j' B_j=C_E/\Omega_E .       \tag{17}
```
Only two fixed dilations occur, so the bound follows from the bound for $`c_j`$. This positivity uses the eigenform relation. There is no assertion of a pointwise positive expansion of $`W^+`$.

## 8. Rounding, the remaining embeddings and ambiguity

For large $`q`$ let $`J=\lfloor L^4\rfloor`$. For $`1\le j\le J`$ allocate
```math
n_j=\left\lfloor\frac{q b_j'}{rL^{r-1}}\right\rfloor
```
copies of $`\sigma_j`$. There are $`O_E(q\log L/L^{r-1})=o(q)`$ copies in total, taking $`p`$ fixed once for the curve. The tail of (17) is $`O_{E,\epsilon}(J^{-1/2+\epsilon})`$ by partial summation. Equation (15) gives
```math
\frac1q\sum_{j\le J} n_j M_j(q)
                         =C_E/\Omega_E+O_E(1/L).                    \tag{18}
```
Indeed the $`j`$-weighted error in (15) costs $`O_E(1/L)`$ after (17), since $`\sum_j b_j' j^{-1/2+\epsilon}\log(2j)`$ converges. The other error costs $`O_E(q^{-1/4+\epsilon}\log L)`$ for a fixed small $`\epsilon`$. Rounding costs $`O_E(J L^{r-1}/q)`$ by (15). The floor operation can be replaced by any nonnegative integer approximation within one, so no exact decision about a numerical tie is needed.

Fill the remaining slots in the multiset by running cyclically through $`\sigma_1,\ldots,\sigma_{q-1}`$. Each index is used at most twice in this fill. Its contribution to the normalized mean is $`O_{E,r}(L^{2r+1}/\sqrt q)`$. In fact with the fill count at $`j`$ divided by $`q`$ denoted by $`\nu(j)`$, we have $`\|\nu\|_2\le 2/\sqrt q`$. The function $`g`$ sampled on the grid, including value zero at zero, has sum of absolute Fourier coefficients $`O(L^2)`$ by the discrete bound of §5. Expand $`(g(ja/q)-g(j/q))^r`$ on the grid. Each frequency tuple gives the expression of (11) with amplitudes $`\nu(j)`$, since its phase is $`e((b+ca)j/q)`$. The Parseval proof there applies unchanged to a subprobability distribution. This proves the bound, and (18) now proves (14).

Here is the remaining ambiguity. For any fixed real $`t`$ start with $`tW`$ in §7, including $`t<0`$ or zero. The entire construction works with the same $`q`$ copies and the second line of (14) now has main term $`t C_E/\Omega_E`$. The other two lines do not change. Even the full diagonal invariant projection of the tensor is unchanged between these choices, since projection followed by any $`\gamma^{\otimes r}`$ is the same projection. The probability measure on automorphisms in each construction differs from uniform by $`O_{E,t}(\log L/L^{r-1})`$ in total variation, by the number of allocated copies before the fill. Thus near-uniformity of the measures does not make the unbounded logarithmic evaluations close.

In particular the choice $`t=1`$ puts the Fricke and regulator limits into an ordinary logarithm of a common integral operator, with the fixed rational coefficients of (5) of the Fricke note cleared before reduction. The arithmetic significance of that particular choice is unresolved. The operator family itself shows why finite reduction, preservation of rational tensors up to the common scalar, positivity of the multiplicities and knowledge of the diagonal invariant projection do not suffice to settle the comparison.

## 9. Any real limit from one automorphism at all levels

In fact one can require compatibility of the acting automorphism across the entire cyclotomic tower, while varying the real limit of the ordinary-logarithm contraction. This section uses the usual prime equidistribution input for a fixed elliptic curve over $`\mathbb Q`$, Sato–Tate for non-CM and Hecke equidistribution for CM, as in [`genus.md`](genus.md). Precisely, for each open subinterval of $`(-1,1)`$ the good primes $`j`$ with $`a_j/(2\sqrt j)`$ in it have a positive natural density among primes. In the CM case the continuous part of the distribution suffices. In particular such primes occur in every $`(cX,c'X)`$ for all sufficiently large $`X`$, at fixed $`0<c<c'`$, by the prime number theorem.

For every real $`y`$ there is a single
$`\gamma\in\operatorname{Gal}(\mathbb Q(\mu_\infty)/\mathbb Q)`$ such that, through all large primes $`q`$,
```math
\boxed{\displaystyle
              \frac{l^{\otimes r}(\gamma^{\otimes r}\mathcal T_q)}{qD}
                            \longrightarrow y.}                    \tag{19}
```
One can require $`\gamma`$ to equal any given automorphism on a fixed cyclotomic field. It fixes every rational tensor, preserves the diagonal Galois invariant projection, commutes with norms between the cyclotomic fields and preserves every indicated reduction at $`\mathfrak q`$ of the tensor at conductor $`q`$.

For a good prime $`j`$, using $`a_{jm}=a_j a_m-\mathbf1_{j\mid m} j a_{m/j}`$ gives
```math
B_j=-\frac{L(E,2)}{2j\Omega_E}(a_j-j^{-1}).
```
Put $`X=(\log q)^{2r-2}`$ and use prime indices $`X/\log X\le j\le X`$. Uniformly in this range (15) implies
```math
M_j(q)=-\frac{rL(E,2)}{\Omega_E}
                         \sqrt{\frac Xj}\frac{a_j}{2\sqrt j}+o(1).  \tag{20}
```
Indeed multiplying the error there by $`r(\log q)^{r-1}`$ gives $`o(1)`$ for any sufficiently small fixed $`\epsilon`$ depending on $`r`$. The discarded $`j^{-1}`$ in the Hecke factor contributes $`O(\sqrt X/j^2)`$.

Since $`L(E,2)>0`$ by the absolutely convergent Euler product, choose $`0<c<1`$ so small that $`\alpha=-y\Omega_E\sqrt c/(rL(E,2))`$ lies in $`(-1,1)`$. One can take $`j(q)/X\to c`$ and $`a_{j(q)}/(2\sqrt{j(q)})\to\alpha`$ simultaneously. For each fixed tolerance there is such a prime in the indicated window for all large $`q`$ by the prime input. Minimizing the sum of the two absolute errors over the window proves the joint limit without a shrinking-interval equidistribution hypothesis. Equation (20) now gives $`M_{j(q)}(q)\to y`$.

The isomorphism
```math
\operatorname{Gal}(\mathbb Q(\mu_\infty)/\mathbb Q)
              =\widehat{\mathbb Z}^{\,\times}
              =\prod_q\mathbb Z_q^\times
```
allows the $`q`$-component to be any lift of $`j(q)\bmod q`$, since $`1\le j(q)<q`$ for all sufficiently large $`q`$. The finitely many other components may be prescribed. This proves (19), including the asserted finite restrictions. Commutation with field norms follows from the compatibility of a single automorphism and the abelian action. The reduction assertion uses total ramification as in §6.

For $`y=tC_E/\Omega_E`$ with fixed $`t`$, the choice of indices can be made without knowing $`C_E`$, $`L(E,2)`$ or the regulator. With $`w_n`$ as in §7 use
```math
U=\sum_{n\le \log q}\frac{a_n}{n}w_n,\qquad
          V=\sum_{n\le \log q}\frac{a_n}{n^2}.
```
Choose a good prime $`j`$ in the same window minimizing
```math
\left|tU+rV\sqrt{X/j}\,a_j/(2\sqrt j)\right|.
```
Again an additive $`o(1)`$ in the minimum is harmless. Here $`U\to C_E`$ by the Fricke pairing and $`V=L(E,2)+O_{E,\epsilon}((\log q)^{-1/2+\epsilon})`$. The latter error still tends to zero after multiplication by $`\sqrt{\log X}`$. The minimum therefore tends to zero by the preceding existence proof, giving the same limit by (20).

Thus even a common invertible Galois action preserving the rational side exactly and commuting with cyclotomic norms does not single out the value in the real comparison. This result is about the reductions at the prime of the corresponding conductor. It does not preserve specified residue embeddings at independent auxiliary primes.
