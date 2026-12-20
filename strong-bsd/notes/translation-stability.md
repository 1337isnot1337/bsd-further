# Which data of the translation matrices fix the two asymptotic constants?

Audit and calculation for [`translation-theta.md`](translation-theta.md). I use its hypotheses and conventions, including its fixed witness masks, and only modify the local projective matrices. The modified matrices are auxiliary tests. They do not describe the local point counts of a second elliptic curve.

## 1. Result

Write $`K_{p,A,\alpha}=B_p+(w_p(\alpha)-1)C_{p,A}`$, where $`B_p`$ is the centered covariance in (1) of the translation note, $`C_{p,A}`$ is the indicator of the image of $`P\mapsto(x(P),x(P-A))`$, and $`w_p(\alpha)=(p+1)(n_p/p)^\alpha-p`$. Let $`J_\xi,H_\xi`$ be (7) of that note with $`\alpha=1/2`$. For $`Y=T^D`$, $`D\ge2`$, use the hypotheses of §6 there with
```math
\max(3/4,1-1/D)<\sigma<1,\qquad
       0<\delta<(1-\sigma)/16.
```
This permits every $`\delta<1/64`$ when $`D=2`$ by choosing $`\sigma`$ sufficiently close to $`3/4`$ from the right.

**Proposition.** For every real $`c`$ there are real orthogonal matrices $`O_p`$ depending on $`E,c,p`$, independent of the translation $`A`$, exponent $`\alpha`$, time $`T`$ and masks, such that replacing
```math
K_{p,A,\alpha}\ \text{ by }\
      \widetilde K_{p,A,\alpha}=O_p K_{p,A,\alpha} O_p^{\mathsf t}
```
gives
```math
\widetilde J_\xi-J_\xi\longrightarrow0,\qquad
          \widetilde H_\xi-e^c H_\xi\longrightarrow0.                \tag{1}
```
The same change multiplies the leading incidence contribution for the full family of nonnegative $`\alpha`$ by $`e^{2\alpha c}`$, including its scalar normalization by $`L_Y^\alpha`$. Here the statement uses the sum over incidence pairs, allowing the finitely many pairs at a rational branch point. The arithmetic main term away from incidence is unchanged for all these exponents.

These perturbations tend uniformly to zero entrywise as $`p`$ grows, for $`\alpha`$ in any given compact interval. They fix $`B_p`$, all row and column sums, both separate symplectic Fourier identities of the line extension, and all simultaneous orthogonal invariants, including mixed traces of products. For every squarefree $`n\le e^{2T}`$ supported on $`p>T^D`$, the tensor product change of basis satisfies
```math
\left\|\bigotimes_{p\mid n} O_p-I\right\|_{\rm op}
                      \ll_{E,c,D} T^{1-D/4}/\log T .               \tag{2}
```
In particular, with $`D=4`$ the change of basis tends uniformly to the identity at every contributing level.

Thus even simultaneous local spectral data with this uniform control allow an arbitrary positive multiplier in the comparison. There is no ambiguity about analytic continuation for any fixed matrix family. The freedom arises from the action on rational evaluations of a change of eigenvectors. It does not preserve the exact geometric incidence entries of the prescribed test.

## 2. A slowly varying prime weight

There is a smooth nonnegative $`\eta(u)`$ with $`\eta(u)\ll 1/u,\ \eta'(u)\ll1/u^2`$ for large $`u`$, such that for every fixed $`D>0`$
```math
\int_{\log\log(T^D)}^{\log T}\eta(u)\,du=1+o(1).
```
Indeed choose $`b>2`$ and a smooth increasing (in the weak sense) function $`F`$ on $`[b,e^b]`$ equal to zero near the left endpoint and one near the right. Extend by $`F(e^u)=F(u)+1`$ for $`u\ge b`$ and by zero to the left. Then $`\eta=F'`$ satisfies $`\eta(u)=\eta(\log u)/u`$ above $`e^b`$. Differentiating again gives $`\eta'(u)=(\eta'(\log u)-\eta(\log u))/u^2`$, proving the bounds by induction. The integral is $`1+F(\log\log T)-F(\log\log T+\log D)`$ for large $`T`$.

Put $`\eta_p=\eta(\log\log p)`$ and $`z=1+i\tau`$. For any fixed real $`b_1,b_2`$ one has
```math
\sum_{p>Y}\eta_p
        \left(b_1\frac{a_p}{\sqrt p}+b_2\frac{a_p^2}p\right)
                  p^{-1-z/T}\longrightarrow b_2,                 \tag{3}
```
locally uniformly in $`\tau`$, with the sum of absolute values bounded independently of $`T,\tau`$. Here $`a_p=p+1-n_p`$.

For the proof, in addition to $`\sum_{p\le x}1/p=\log\log x+O(1)`$, the two sums with multipliers $`a_p/\sqrt p`$ and $`a_p^2/p-1`$ in the numerator are $`O_E(1)`$. Indeed the corresponding Euler logarithms are bounded as the arguments descend to $`3/2`$ for $`L(E,s)`$ and 1 for the unitary symmetric square. Use the elliptic RH and symmetric-square hypotheses of the translation note. Higher prime powers in the logarithms are absolutely summable there. To pass from shift $`1/\log x`$ to cutoff $`x`$, use boundedness of the multipliers and
```math
\frac1{\log x}\sum_{p\le x}\frac{\log p}p+
      \sum_{p>x}p^{-1-1/\log x}\ll1
```
by the elementary prime counting bound. The same argument for $`\zeta`$ gives the stated unweighted estimate. Partial summation with $`\eta`$ on $`[Y,e^T]`$ costs $`o(1)`$ for each bounded remainder since both the supremum and total variation of $`\eta`$ above $`\log\log Y`$ tend to zero. Finally the replacement of the sharp upper cutoff $`e^T`$ by $`p^{-z/T}`$ costs $`O((1+|z|)\sup_{p>Y}\eta_p)`$ using the same two bounds. For absolute values take $`z=1`$ and bound the prime multipliers by constants. This proves (3).

## 3. Simultaneous rotations

Partition $`\mathbb P^1(\mathbb F_p)`$ into the regular split set $`S_p`$, the branch set and the inert set according to whether the fiber has 2, 1 or 0 points. Write $`m=|S_p|\asymp p`$. For each $`A\in E(\mathbb F_p)`$ with $`2A\ne0`$ the matrix $`C=C_{p,A}`$ is real symmetric, with row sum equal to the fiber size $`r_x`$, operator norm at most 2 and trace at most 4. Indeed the ordered incidence map is injective, $`P\mapsto A-P`$ exchanges the coordinates, and the diagonal condition is $`2P=A`$. Use all such $`A`$ simultaneously below.

On the $`m`$-dimensional regular split block let $`P`$ be the orthogonal projection onto constants, adjoining a single real cosine vector of frequency one if $`m`$ is even. The latter uses any cyclic enumeration of $`S_p`$. Thus the entries of $`P`$ are $`O(1/m)`$, and $`W=\ker P`$ has even dimension. There is a skew-symmetric orthogonal complex structure $`J`$ on $`W`$, extended by zero elsewhere, for which
```math
\|J\|_{\max}+\max_{A:2A\ne0}\|J C_{p,A} J^{\mathsf t}\|_{\max}
                                  \ll \sqrt{\log p/p}.             \tag{4}
```
The norm here is the largest absolute entry.

To see this take an orthogonal conjugate on $`W`$ of a fixed skew orthogonal complex structure, using uniform Haar measure. For every fixed unit vector $`v\in W`$, $`Jv`$ is uniform on the unit sphere of $`W\cap v^\perp`$, by invariance under the stabilizer of $`v`$. In dimension $`d'\asymp p`$ on this subspace, both linear forms of norm at most one and the quadratic forms for the matrices $`C_{p,A}`$ have size $`O_M(\sqrt{\log p/p})`$ except on a set of probability $`O_M(p^{-M})`$, for arbitrary fixed $`M`$. The quadratic forms have compressed trace $`O(1)`$ because restriction to the regular split block cannot increase the trace of this nonnegative-entry matrix, and the further omitted subspace has bounded dimension. For details, write the uniform point as $`g/\|g\|`$ with $`g`$ standard real Gaussian. For eigenvalues $`|\lambda_i|\le2`$ of any compression, the moment generating function of $`\sum_i\lambda_i(g_i^2-1)`$ has log bounded by $`O(d't^2)`$ at real $`|t|\le1/8`$ by expanding
$`-t\lambda_i-\tfrac12\log(1-2t\lambda_i)`$. Exponential Markov at $`t`$ of size a large constant times $`\sqrt{\log p/p}`$ proves the needed numerator bound $`O_M(\sqrt{p\log p})`$, and the same calculation for the identity bounds the denominator away from zero at scale $`p`$. Linear forms use the one-dimensional Gaussian bound. Apply these estimates to normalized projections to $`W`$ of basis vectors and their pairwise sums and differences, ignoring zero projections. Polarization and a union bound over $`O(p^3)`$ events prove (4).

Choose a constant $`B>4|c|`$, and let
```math
t_p=\frac{\eta_p}{\sqrt p}\left(B+2c\frac{a_p}{\sqrt p}\right),
 \qquad \rho_p=\sqrt{1-t_p},\qquad
 O_p=\rho_p I+(1-\rho_p)P+\sqrt{t_p}J
                         \quad\text{on }S_p.
```
By Hasse $`0\le t_p\le1`$ for large $`p`$. Take the identity on the other blocks and at finitely many small primes. Orthogonality follows from $`J^2=-I`$ on $`W`$. Since $`\|O_p-I\|_{\rm op}\ll\sqrt{t_p}\ll p^{-1/4}`$, telescoping and $`\#\{p:p\mid n\}\le 2T/\log Y`$ give (2). The rotations fix the constant vector, the fiber-size vector and each vector $`a_z`$ of (1) in the translation note, for $`z`$ inert. Thus $`B_p`$ and all row and column sums are unchanged. The line extension of §6 of [`central-theta.md`](central-theta.md) still gives separate Fourier invariance. One may also extend $`O_p`$ orthogonally to the vector space of functions on $`\mathbb F_p^2`$ by acting on the values constant on each punctured line, fixing the value at zero and the orthogonal complement. Its action takes each line indicator to the indicated linear combination of line indicators since the column sums of $`O_p`$ are one.

## 4. Entry estimates and consequences

On $`S_p\times S_p`$, by (4),
```math
O_p C O_p^{\mathsf t}
        =(1-t_p) C + O\left(\sqrt{t_p\log p/p}+t_p/p\right)          \tag{5}
```
entrywise. Indeed, the terms with a single $`J`$ or $`P`$ use that $`C`$ has at most two unit entries per row and column. Terms with both $`P`$ and $`J`$ use in addition the bounded absolute row sums of $`P`$. The $`J C J^{\mathsf t}`$ term uses (4). On a block with exactly one index regular split, replace $`1-t_p`$ by $`\rho_p`$ in (5) by the same expansion on that side alone. Other blocks are fixed.

Uniformly on compact $`\alpha`$-intervals in $`[0,\infty)`$, $`w_p(\alpha)-1=-\alpha a_p+O_\alpha(1)`$. Hence the changes of the entries of $`K`$ are $`O_\alpha(\eta_p+p^{-1/4}\sqrt{\log p})=o(1)`$ everywhere and $`O_\alpha(p^{-1/4}\sqrt{\log p})`$ away from incidence. In the regular split block the change is
```math
\widetilde K_{p,A,\alpha}-K_{p,A,\alpha}
       =\alpha\eta_p\left(B\frac{a_p}{\sqrt p}+2c\frac{a_p^2}{p}\right)
                                 C_{p,A}
                    +O_\alpha(p^{-1/4}\sqrt{\log p}).             \tag{6}
```
Constants here may also depend on $`c,B`$.

For nonproportional rational columns off $`G_A=0`$, repeat the Dirichlet coefficient estimate of §§4,6 of the translation note. At ordinary primes the new error in the local absolute norm at $`\sigma`$ is $`O(p^{-\sigma-1/4}\sqrt{\log p})`$, summable because $`\sigma>3/4`$. At the other primes the previous bounds are unchanged. In the split main term the Euler ratio between perturbed and original tests is $`1+o(1)`$ uniformly for column lengths $`\le e^{\delta T}`$. In fact the log costs away from $`p\mid G_A(u,v)`$ sum to $`O(\sum_{p>Y}p^{-5/4}\sqrt{\log p})=o(1)`$, and at divisors the change costs $`O(1/p)`$ each, or $`O(T/(Y\log Y))`$ in total. This proves the first assertion of (1).

On incidence all columns are rationally split. At $`s=1+z/T,\ z=1+i\tau`$, the Euler multiplier of the modified series relative to the original is
```math
R_{u,v}(s)=
   \prod_{p>Y}
   \frac{1+\widetilde K_{p,A,\alpha}([u]_p,[v]_p)\,p^{-s}}
        {1+w_p(\alpha)\,p^{-s}} .                                \tag{7}
```
It converges absolutely in $`\Re s>1`$. Its modulus is bounded uniformly on $`\Re s\ge1+1/T`$ by (3) and the absolute entry estimates, including for branch pairs. For rational incidence pairs with neither column a branch point, the sum of $`1/p`$ over primes where either regularity fails is $`O_F(T/(Y\log Y))`$, since these primes divide the nonzero integer $`F(u)F(v)`$ with log size $`O(T)`$. Thus on the final line taking the log of (7) gives
```math
\log R_{u,v}(s)
         =\alpha\sum_{p>Y}\eta_p
              \left(B\frac{a_p}{\sqrt p}+2c\frac{a_p^2}{p}\right)
                         p^{-1-z/T} +o(1)\longrightarrow 2\alpha c
```
locally uniformly in $`\tau`$ and uniformly in the pairs of the indicated size. The error from linearizing the quotient is $`O(\sum_{p>Y}p^{-3/2})`$, using the bounded difference of coefficients and $`|w_p|\ll\sqrt p`$. The remaining error uses (6) and the bound at branch reductions. Thus (7) can be inserted in the same shifted contour with the same integrable majorant up to a constant, uniformly for all pairs. The finitely many rational incidence pairs with a branch column contribute $`O(T^{-r/2})`$ after the incidence normalization, using the uniform bound alone. This proves (1) and the general multiplier $`e^{2\alpha c}`$.

The equality of the two limiting terms in (8) of the translation note would force precisely one choice of $`c`$ in this perturbed family. No part of the calculation identifies that choice with zero. In particular a method relying solely on the local simultaneous spectra, marginal sums and Fourier identities would still lack a way to select the original normalization.

## 5. Preserving the finite translation graphs as well

A separate construction proves (1) using permutation matrices alone. Here (2) and the uniform closeness of the entries are no longer claimed. Instead all but a sparse set of primes are left unchanged. Every changed incidence matrix is still an indicator, and all the matrices at that prime, for every translation and exponent, are relabeled together. In particular the relabeling preserves pointwise products, not just matrix products, and the graph identities including incidence intersections. It fixes each inert direction and each branch direction. The affected prime set $`\mathcal P`$ satisfies
```math
\sum_{p\in\mathcal P}p^{-1}<\infty,\qquad
         \#\{p\in\mathcal P:p\le x\}\ll_\epsilon x^{1/2+\epsilon}.
                                                                    \tag{8}
```
Even among the full set of integers $`n\le e^{2T}`$, the upper proportion with a changed tensor factor tends to zero, since it is bounded by $`\sum_{p\in\mathcal P,\ p>Y}1/p`$.

**Choice of primes.** Select each sufficiently large $`p`$ independently with probability $`t_p`$ from §3. With probability one (8) holds by expectation and Markov on dyadic intervals. Indeed the expected reciprocal sum is finite and the expected count to $`x`$ is $`O(\sqrt x)`$. Also the two series
```math
\sum_p(\mathbf1_{\mathcal P}(p)-t_p)\frac1{\sqrt p},
        \qquad
      \sum_p(\mathbf1_{\mathcal P}(p)-t_p)\frac{a_p}p
```
converge almost surely by independence and the summable variance bound $`O(\sum p^{-3/2})`$. Fix such a choice. Partial summation of the tails against $`p^{-z/T}`$ costs at most $`1+|z|`$ times the supremum of the tails for $`\Re z=1`$. Applying (3) to the deterministic means gives
```math
\sum_{\substack{p>Y\\p\in\mathcal P}}
          a_p p^{-1-z/T}\longrightarrow 2c,\qquad
 \sum_{\substack{p>Y\\p\in\mathcal P}}
          p^{-1/2-1/T}=O(1),                                     \tag{9}
```
the first locally uniformly in $`\Im z`$, the second enough to bound the first absolutely for all ordinates.

**Relabeling.** Enumerate the infinite-order points $`A`$ of $`E(\mathbb Q)`$. At each selected $`p`$ take the first $`h=\lfloor\log p\rfloor`$ such translations, ignoring those with $`2A=0`$ after reduction. A fixed $`A`$ is used at every sufficiently large selected prime. There are no edges between two branches for these translations, since those would identify a difference of two points killed by two with $`A`$. On the regular split set take the union $`G`$ of the simple graphs of the selected incidence matrices, deleting loops. It has maximum degree at most $`2h`$. Let $`L`$ consist of all the regular split loop vertices and all regular split neighbors of a branch direction. Then $`|L|=O(h)`$. One can choose a permutation $`\pi_p`$ of the regular split set satisfying
```math
\pi_p(L)\cap L=\varnothing,\qquad
      \{i,j\}\in G \ \Longrightarrow\ \{\pi_p i,\pi_p j\}\notin G.
                                                                    \tag{10}
```
Extend it by the identity on branches and inert directions. With this choice none of the original incidence edges of the first $`h`$ graphs remains an edge in any relabeled graph of that list, including loops and branch edges.

Here is a switching argument giving both existence and a probability estimate. Start with a permutation avoiding $`L`$ on $`L`$, possible since $`m>2|L|`$. For any vertex $`i`$ exchange its image with that of $`w`$. Exclude $`w=i`$, all its choices adjacent to $`i`$, those with $`w\in L`$ or $`\pi_p w\in L`$, and those with $`\pi_p w`$ a neighbor of the image of a neighbor of $`i`$. Also exclude every $`w`$ adjacent to a preimage of any neighbor of $`\pi_p i`$. This excludes only $`O(h^2)`$ choices. After the switch no edge at $`i`$ or $`w`$ maps to an edge, and avoidance of $`L`$ on $`L`$ persists. If there is an offending edge, switching at one of its endpoints strictly decreases their number. This proves existence.

Use the uniform distribution on the permutations satisfying (10). For any fixed pair $`i,j`$ of projective directions and one of the listed translations $`A`$, the probability that $`C_{p,A}(\pi_p i,\pi_p j)=1`$ is $`O(1/p)`$. Indeed at least one endpoint of a possible edge must be regular split. Switch there, avoiding also the other endpoint if distinct. Each permutation giving the edge admits $`m-O(h^2)`$ switches, while the resulting permutation has at most four inverse choices that could give the edge, by the bound on row size or on loop count. This proves the probability bound.

**Uniform control of new congruences.** Choose these permutations independently at the selected primes. Fix a listed rational translation $`A`$, and let $`I_p(u,v)`$ be the indicator that $`p`$ is selected and the relabeled incidence condition holds at the reductions of the two primitive columns. For $`b=1/4,1/2`$, almost surely for every sufficiently large integer $`N`$ one has
```math
\sup_{\|u\|,\|v\|\le e^N}
       \sum_{p>N^2} I_p(u,v)p^{-b}
                   \ll_b N^{1-2b}/\log N.                         \tag{11}
```
Indeed for a fixed pair put $`\lambda=bN^{2b}\log N`$. By independence and (10) with the probability estimate, the logarithm of the exponential moment at $`\lambda`$ of the sum is at most
```math
C\sum_{p>N^2}\frac{e^{\lambda p^{-b}}-1}{p}
           \le C\lambda N^b\sum_{p>N^2}p^{-1-b}
               \ll_b N^b\log N=o(N).
```
The probability of exceeding $`6N/\lambda`$ is bounded by $`e^{-6N+o(N)}`$. There are $`O(e^{4N})`$ ordered pairs. The resulting probabilities are summable in $`N`$, proving (11). Fix a realization satisfying it for every translation in the countable list. Use $`N=\lfloor T\rfloor`$ so all tested columns meet the height bound and $`Y\ge N^2`$.

**Off incidence.** In the arithmetic estimate, the coefficient absolute norm at $`\sigma>3/4`$ costs a new factor at most $`1+O(p^{1/2-\sigma})`$ at primes of new incidence off the determinant. By (11) with $`b=1/4`$ these multiply to at most $`\exp(O(\sqrt T/\log T))`$, harmless for the strict exponent margin. The old incidence factors at primes dividing $`G_A(u,v)`$ and the determinant factors cost at most the original bounds. The argument with the quadratic characters remains valid, since absolute convergence of the auxiliary coefficients at $`\sigma`$ follows from the same estimates, including (11). For split pairs the extra Euler correction at 1 has logarithm $`O(1/\log T)`$ by $`b=1/2`$, and the old contribution over $`p\mid G_A(u,v)`$ is $`o(1)`$ as before. Consequently the off-incidence limit is unchanged.

**On incidence.** By (10) the new coefficient for an exact incidence pair is one at every selected $`p>Y`$ once $`T`$ is sufficiently large. At the other primes it is unchanged. The log multiplier corresponding to (7) is now
```math
\sum_{\substack{p>Y\\p\in\mathcal P}}
     \big(\log(1+p^{-s})-\log(1+w_p(\alpha)p^{-s})\big)
         =\alpha\sum_{\substack{p>Y\\p\in\mathcal P}}a_p p^{-s}
                          +O_\alpha\left(\sum_{\substack{p>Y\\p\in\mathcal P}}p^{-1}\right).
```
This tends to $`2\alpha c`$ locally uniformly on the rescaled line, and is bounded uniformly on the entire contour strip by (8)–(9). The previous Mellin argument gives the asserted multiplier.

This second construction changes the compatibility of the incidence correspondences with the **prescribed rational reductions** at the selected primes. It preserves their local graphs up to a common relabeling, even preserving the identifications at the inert and branch directions. Therefore any proof using these matrices needs a way to enforce or exploit cross-prime compatibility beyond the local graph isomorphisms or agreement away from a set satisfying (8).

## 6. Simultaneous projective linear changes

For $`j(E)\ne0,1728`$ there is actual rigidity if the change at each prime is required to be a **common projective linear map** $`g_p`$ in both columns and to preserve the inert set. For all sufficiently large $`p`$ it then fixes the entire matrix $`K_{p,A,\alpha}`$.

Indeed, representing $`g_p`$ by a linear map, take the quadratic character of $`F(x)F(g_p x)`$ on the projective line. It is one except at at most eight roots, since the inert sets agree. Thus the two branch divisors must agree. Otherwise the corresponding double cover, after removing square factors, would be geometrically connected of genus at most three with at least $`2(p+1-8)`$ points, contrary to the Hasse–Weil bound $`p+1+6\sqrt p`$. If one requires preservation of the three fiber types (equivalently the fiber counts) from the start, the branch equality follows directly. The quartics are proportional and the scalar is a square, by the same agreement away from the roots. Consequently $`g_p`$ lifts to an automorphism of $`E`$ commuting with negation. This is a translation by a point killed by two composed with an automorphism fixing the origin. Away from finitely many primes the latter is $`\pm1`$, by the short Weierstrass equation with both coefficients nonzero. Thus a difference of points equal to $`A`$ is sent to a difference $`\pm A`$, which gives exactly the same projective incidence. The centered kernel is fixed by preservation of the inert set.

**Exception with $`j=0`$.** In this family (1) is possible even using only common projective linear maps of determinant-one lifts, with the prime sparsity (8). In particular the extra geometry of linear changes does not give a general resolution. For example the short model $`y^2=x^3-2`$ has the point $`(3,5)`$ of infinite order by the Nagell–Lutz criterion. Here use $`y^2=x^3+b_0`$ for a fixed nonzero rational $`b_0`$. Changing the rational $`x`$-coordinate just conjugates the projective maps and excludes finitely many primes.

Choose the sparse set from §5 and omit all primes $`p\equiv2\bmod3`$. This leaves the first assertion of (9) unchanged because $`a_p=0`$ there by bijectivity of cubing. The absolute bound still holds. At each remaining selected prime choose a primitive cube root $`\omega_p`$ in $`\mathbb F_p`$. Apply $`x\mapsto\omega_p x`$ in both columns, induced by the matrix $`\operatorname{diag}(\omega_p^2,\omega_p)`$. This preserves the three fiber types and the centered kernel. At all other primes keep the identity.

For a complex primitive cube root $`\omega`$, let $`g`$ be the corresponding projective transformation and let $`\varphi`$ be its lift $`(x,y)\mapsto(\omega x,y)`$. Define
```math
R_A(u,v)=G_A(gu,gv)G_A(g^2u,g^2v),
```
using integral representatives over the Eisenstein integers, or a fixed integer multiple to clear denominators. It is a rational integral form. For each rational primitive pair the new incidence condition at a changed prime implies $`p\mid R_A(u,v)`$, outside finitely many primes.

On actual rational incidence, $`R_A(u,v)\ne0`$. Indeed the two directions have rational lifts, whereas a zero of either new factor would express $`\varphi A`$ or $`\varphi^2 A`$ as a signed sum of those rational lifts. Neither point is rational since they are conjugate and distinct for $`A`$ of infinite order. For column lengths up to $`e^{\delta T}`$, at most $`O_A(T/\log T)`$ primes above $`Y`$ divide $`R_A(u,v)`$. Thus the log multiplier on actual incidence differs from the final display of §5 by $`O_{E,A,\alpha}(T/(\sqrt Y\log T))=o(1)`$. This proves the incidence assertion as before.

Off incidence, if $`R_A(u,v)\ne0`$, the extra primes of $`R_A(u,v)`$ cost $`O_\epsilon(|R_A(u,v)|^\epsilon)`$ in the absolute auxiliary coefficient norm, and $`o(1)`$ in the log of the split main term, just as for primes of $`G_A(u,v)`$. This leaves the original estimate unchanged. There remain only finitely many rational projective pairs with $`R_A=0`$. Such a pair must lie on both conjugate curves. These are distinct irreducible curves because the correspondences of translations $`C,D`$ coincide only for $`C=\pm D`$. Indeed, fixing a generic lift $`P`$ of the first direction, their possible second directions are $`x(P\pm C)`$ and $`x(P\pm D)`$. Here $`\varphi A\ne\pm\varphi^2 A`$ for infinite-order $`A`$.

For completeness, these finitely many exceptional pairs make a negligible contribution even with no sign restriction at infinity. Neither pair of columns is simultaneously split over $`\mathbb Q`$, by the same signed-sum argument. At all sufficiently large selected primes they are both split locally because their transformed pair lies on the reduced incidence curve and $`g_p`$ preserves the fiber types. Their old coefficient is one there since $`G_A(u,v)\ne0`$. Consequently the ratio of the new and old Dirichlet series is the product of $`(1+w_p(\alpha)p^{-s})/(1+p^{-s})`$ over these primes, bounded in $`\Re s\ge1+1/T`$ by (8)–(9). For a fixed exceptional pair the old Dirichlet series including parity convolution is
```math
(1-2^{1-s})L(s,\chi_u)L(s,\chi_v)\,H(s)
```
as in §3 of [`squarefree-theta.md`](squarefree-theta.md), with at most one principal character. Thus there is no pole at one. On the same half-plane, up to $`\Re s=2`$, $`H`$ costs at most a power of $`\log(2Y)`$ from the omitted primes and a bounded factor from the rest, since the pair is fixed. The other factors grow at most polynomially in the ordinate, by partial summation and the cancellation at one. The Mellin integral on the shifted line is therefore $`O_{u,v}((\log(2Y))^{O(1)})`$, negligible in the off-incidence normalization. This proves (1).

The common linear changes here depend on the prime and need not come from a single global coordinate change respecting the fixed rational translation. The distinction remains even after imposing projective linearity at each local place.

## 7. Agreement at every fixed rational direction

In §§3–5 one may impose the further requirement that for every fixed $`x\in\mathbb P^1(\mathbb Q)`$ the reduction $`[x]_p`$ be fixed by $`O_p`$ for all sufficiently large $`p`$. Thus the old and new matrices are eventually **identical at each fixed rational pair**. This preserves (1), including every exponent multiplier. The uniform on-incidence statement preceding the lattice sum changes, since a slowly growing exceptional set of rational pairs has to be removed.

Indeed fix all the reductions of integer columns of length at most
$`R_p=(\log\log p)^{1/4}`$ in addition to the previous branch and inert directions. This removes $`O(\sqrt{\log\log p})`$ vertices from the available regular split block. Apply §3 on the remaining block. Its size is still $`\asymp p`$, the trace bound on the restriction of $`C`$ is still at most four, and formula (5) holds there. On entries with fewer than two free endpoints the old uniform bounds still apply, with the change bounded by $`O_\alpha(\eta_p+p^{-1/4}\sqrt{\log p})`$ on incidence. The off-incidence proof uses only those bounds.

For §5 impose (10) on the graph induced by the free vertices, putting its loop vertices in $`L`$. The packing need only remove previously present edges with both endpoints free. The same switching proof bounds by $`O(1/p)`$ the probability of an edge with at least one free endpoint, including one whose other endpoint is fixed. Use this condition in defining $`I_p`$ for (11). When both endpoints are fixed there is no new edge, so (11) still controls every new off-incidence factor.

For either construction it remains to estimate the weighted loss on true incidence. First consider primes $`Y<p\le e^{T^2}`$, so that the total number of candidate fixed rational directions other than the branches and inerts is $`O(\sqrt{\log T})`$, by taking all columns of length at most $`(2\log T)^{1/4}`$. Exclude those actual rational incidence pairs having either column in this list or at a rational branch point. There are only $`O(\sqrt{\log T})`$ such pairs because the two projections have finite degree. For the other incidence pairs any unexpected coincidence with a listed direction modulo $`p`$ forces divisibility of a nonzero integer determinant of log size $`O(T)`$. Branch reductions have the same bound from the two quartic values. Thus the total number of primes in this range where either endpoint is fixed is $`O(T/\sqrt{\log T})`$. Even with an error $`O(1/\sqrt p)`$ per prime in the logarithm of the Mellin multiplier, the total is $`O(1/\sqrt{\log T})`$. Beyond $`e^{T^2}`$ the Euler tail on the shifted line costs $`O(e^{-T/2})`$, by extracting $`p^{-1/(2T)}`$ and using the absolute bounds in (3) or (9) at $`2T`$. Hence the same limiting multiplier holds uniformly outside the excluded pairs. On the excluded pairs the general absolute bound on the multiplier still applies, so their incidence contribution after normalization is $`O(\sqrt{\log T}/T^{r/2})=o(1)`$. This proves the strengthened statement.

## 8. Scope of the checks

I checked (1)–(11) of [`central-theta.md`](central-theta.md), (1)–(11) of [`squarefree-theta.md`](squarefree-theta.md) and (1)–(9) of [`translation-theta.md`](translation-theta.md) algebraically, using the analytic and finite-mask inputs as specified there. This check includes the sign and exponent of the symmetric-square correction, the factor $`2^{3/8}`$, the shift of the smooth test in the shell integral, and the four signed pairs per rational point on the translation graph. I found no additional discrepancy. I did not verify the proofs of elliptic RH or of rank equality. In particular the limiting comparisons stated as equivalences remain open.

As finite checks for the constructions here I used $`y^2=x^3-x+1`$ at primes 401, 607 and 809 with three translations at each prime, chosen in ascending affine coordinates with $`0<y<p/2`$. With $`t_p=0.02`$ as an example angle and random complex structures from Gaussian orthogonal bases, the maximum changes of row sums and eigenvalues in floating point were below $`1.5\cdot10^{-12}`$ and $`4.4\cdot10^{-11}`$, respectively. The switching procedure made the three graphs jointly disjoint from their original union at each prime by direct integer checks. For $`y^2=x^3-2`$ all 60 primes from 5 to 299 passed the elementary trace-zero or cubic-rotation fiber test according to residue modulo three. These checks do not test a limiting equality.
