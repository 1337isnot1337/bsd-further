# Pure angular weights for Selmer tests and a discontinuity of rational restriction

Calculations for [`pair-period.md`](pair-period.md) and [`determinant-reflection.md`](determinant-reflection.md). A change in a single local variable $`x`$ can select rational pairs belonging to prescribed Kummer classes. It preserves the exact local normalization of the Fourier reflection. The same construction with an empty allowed set gives a discontinuity even for measures arbitrarily close in total variation. These results leave the global leading coefficient comparison open.

## 1. A mass-preserving local change

Use the minimal binary quartic $`F`$, the pair normalization $`\mathcal P_s(g)`$ in (1) of [`pair-period.md`](pair-period.md), and $`0<s\le 1/32`$. Write $`u,v`$ for its two primitive directions and $`\mu_p`$ for projective probability. The finite angular density in that note, up to a scalar independent of $`x`$, is
```math
W_p(x)=\beta_p U_p(F(x),s),\qquad
  V_p(u,v)=d_{p,s}^2\int W_p(x)|[u,x][v,x]|_p^{-2s}d\mu_p(x),
  \qquad d_{p,s}=\frac{(1+p^{-1})(1-p^{2s-1})}{1-p^{2s-2}} .
```
Set $`M_p=\int W_p\,d\mu_p`$. For large good primes it is $`1+O_E(p^{-1/2})`$, uniformly in $`s`$. At a residue direction with $`F`$ a unit the value of $`W_p`$ is constant on the residue disk and equals
```math
W_\pm=\frac{1\pm p^{-s}}{1\pm p^{s-1}}
```
in the split and nonsplit cases respectively. There are $`\asymp p`$ nonsplit unit residues by Hasse and simplicity of the quartic roots.

Choose a large threshold $`Y`$ containing all exceptional primes. At primes $`p>Y`$ choose **any subset** of the split unit residues for rejection, subject to the following size condition. Each selected residue must be represented modulo $`p`$ by a nonzero pair of integers of maximum norm at most $`\sqrt{\log p}`$. This is a set defined in the residue line alone, of cardinality $`O(\log p)`$, and every fixed primitive integer direction eventually meets the size condition. Write $`R_p`$ for the set selected and $`N_p`$ for all nonsplit unit residues. Put
```math
\delta_p=\tfrac14 e^{-1/s}p^{-2s},\qquad
  \widetilde W_p=W_p+\Delta_p,\qquad
  \Delta_p(x)=\delta_p\left(
        \frac{|R_p|}{|N_p|}{\bf1}_{N_p}(\bar x)
                      -{\bf1}_{R_p}(\bar x)\right).                \tag{1}
```
Use zero change at the remaining places. This weight is strictly positive off the branch set, since $`W_+\ge1`$. Its total angular mass $`M_p`$ is unchanged. The construction is independent of $`u,v`$ and of the determinant parameter $`t`$. In the angular measure of the determinant note, use $`\widetilde W_p\,d\lambda_p/\beta_p`$ in place of $`W_p\,d\lambda_p/\beta_p`$, so its total mass is also unchanged. In the torus integral this is multiplication by the corresponding density ratio at the image of the integration variable, as follows from the change of variables of §2 of the pair note.

### Effect on a fixed rational pair

For $`p\nmid[u,v]`$ the two endpoint disks are disjoint, and the mass cancellation gives the exact identity
```math
\widetilde V_p(u,v)-V_p(u,v)
      =d_{p,s}^2\,\frac{p^{2s}-1}{(p+1)(1-p^{2s-1})}
                      \big(\Delta_p(u)+\Delta_p(v)\big).          \tag{2}
```
Indeed one bracket has absolute value one on the other endpoint's disk, and both have absolute value one outside the two disks. The integral of $`|[u,x]|_p^{-2s}-1`$ is obtained by summing its successive jumps at depth $`j\ge1`$ against the probability $`p^{1-j}/(p+1)`$ of coincidence to that depth. Even at a prime dividing $`[u,v]`$, if both endpoint disks are unchanged the difference is zero, since the product of the distance factors is one on the support of $`\Delta_p`$.

For every fixed pair of distinct rational nonbranch directions, at all sufficiently large $`p`$ the directions are distinct unit residues and $`V_p(u,v)\asymp1`$. This last assertion follows directly by (2)'s disk calculation applied to $`W_p`$, with constant term $`d_{p,s}^2 M_p`$ added. In the ratio $`\widetilde V_p/V_p`$ each rejected endpoint costs
```math
\asymp \frac{e^{-1/s}(1-p^{-2s})}{p},
```
and all positive changes together cost at most $`O(e^{-1/s}\log p/p^2)`$ per prime. These estimates refer to the additive change of the ratio from one. They follow from (2) and the size bound on $`R_p`$. In particular for fixed $`s>0`$, the product of the ratios converges to zero if an endpoint is rejected on a set of primes of divergent reciprocal sum. Otherwise the product has a finite nonnegative limit. At every good place the ratio of the two local torus integrals equals $`\widetilde V_p/V_p`$, since the other scalar and determinant factors are unchanged.

Retain all the scalar factors of the original $`\mathcal P_s(g)`$ and take the prime limit for each pair before any summation. If either direction is rationally nonsplit, the original weight is zero under the hypotheses of §4 of the pair note and remains zero by the preceding ratio bound. If both are rationally split, neither endpoint ever lies in $`N_p`$. Thus their weight is exactly unchanged if neither is ever rejected, including when their two residues coincide or are branch residues. It is zero if one of them is rejected on a set of divergent reciprocal sum. We will use only these alternatives.

## 2. Fourier reflection and discontinuity

First choose $`R_p`$ to contain **every** split unit residue satisfying the size condition. Each rationally split nonbranch direction lies in $`R_p`$ at every sufficiently large prime. Hence the resulting rational torus periods all vanish at every fixed sufficiently small $`s>0`$, for every $`Y`$. Under the positive rank and analytic inputs of the pair note its original sum is finite and positive for such $`s`$. More precisely $`s^{2r}`$ times the original sum tends to $`\frac14(\pi/2)^r(b/C_E)d^2/R_E`$.

By contrast, the modified angular product measures converge in total variation to the original ones. For probability measures on the finite projective lines over the local fields use
```math
\sigma_p=W_p\,d\mu_p/M_p,\qquad
   \widetilde\sigma_p=\widetilde W_p\,d\mu_p/M_p .
```
With the total variation norm of the signed measure, the bound for **any** choices in (1) is
```math
\begin{split}
 \left\|\bigotimes_p\widetilde\sigma_p-
                   \bigotimes_p\sigma_p\right\|_{\rm TV}
 &\le \sum_{p>Y}\|\widetilde\sigma_p-\sigma_p\|_{\rm TV}
   =\sum_{p>Y}\frac{2\delta_p|R_p|}{(p+1)M_p}\\
 &\ll \sum_{p>Y}\frac{\log p}{p}
                         e^{-1/s-2s\log p}.                      \tag{3}
 \end{split}
```
The first inequality follows for finite products by telescoping and for the infinite product by approximation by cylinder functions. The last sum tends to zero as $`Y\to\infty`$ uniformly in $`s`$, since $`1/s+2s\log p\ge2\sqrt{2\log p}`$ gives a summable bound even on the integers. It is $`O(e^{-1/s}/s)`$ as $`s\downarrow0`$ uniformly in $`Y`$, by the elementary bound for $`\sum_p(\log p)p^{-1-2s}`$ from Chebyshev's estimate. Thus the perturbation is smaller than every power of $`s`$ in this norm.

Here is how this interacts with the precise determinant distributions. Denote by $`\mathcal D_{\mathbb A,t}`$ and $`\widetilde{\mathcal D}_{\mathbb A,t}`$ the respective normalized products of §4 of [`determinant-reflection.md`](determinant-reflection.md). The normalizations on the finite unit matrix balls are **identical** by (5) there and the unchanged angular masses. Both satisfy
```math
\widehat{\mathcal D}_{\mathbb A,t}
                                    =\mathcal D_{\mathbb A,4s-2-t}
```
with the same $`s`$ and the corresponding weights. For each fixed Schwartz–Bruhat test, the two pairings are identical once $`Y`$ exceeds its finitely many exceptional primes, since the test is a finite sum of tensors with the unit-ball indicator at all remaining primes. Equality holds simultaneously for every complex $`t`$, for every derivative in $`t`$, and for the Fourier transforms. The threshold depends only on the test.

There is also uniform control of the measures on the finite unit matrix balls, beyond that test-by-test assertion. For real $`t>-1`$, condition on a point mass at $`x`$ in the angular integral. Its kernel on the unit matrix ball is a positive measure of mass independent of $`x`$, by (5) of the determinant note. After normalization to mass one this is a probability kernel from $`x`$ to matrices. The two local measures there are therefore the images of $`\sigma_p,\widetilde\sigma_p`$ by the same probability kernel. The total variation distance on $`\prod_p M_2(\mathbb Z_p)`$ is bounded by (3) **uniformly for real $`t>-1`$** by contraction. At $`t=4s-2`$ the positive rank-one formula (4) of that note, applied by Fourier reflection from $`t=0`$, gives the same assertion. For any real $`t`$ at least one of $`t,4s-2-t`$ exceeds $`-1`$, so the bound applies on at least one side of the reflection. No total variation norm of an arbitrary complex distribution is needed.

### The leading products are also stable

For completeness, the same changes preserve the leading eigenvalue product of [`ideal-reflections.md`](ideal-reflections.md) and the triple product of [`triple-orbit.md`](triple-orbit.md) up to relative errors smaller than every power of $`s`$. Here the changes are made at $`p>Y`$ large enough for the uniform estimates of those notes.

Write $`D_s`$ for the symmetric angular transform on $`\mu_p`$ and $`g,\widetilde g`$ for the positive eigenfunctions of $`D_s W_p,D_s\widetilde W_p`$ respectively, normalized to have projective mean one. Both have sup distance from one $`O_E(p^{-1+4s})`$, since the rank-one part has mass $`M_p\asymp1`$ and the operator bound for the nonconstant part in §3 of the reflections note is unchanged by adding a bounded density. Pair $`D_s(\widetilde W_p\widetilde g)=\widetilde\nu\widetilde g`$ against $`W_p g`$ and move $`D_s`$ to the latter factor. The result is
```math
(\widetilde\nu/\nu-1)\int g\widetilde g W_p\,d\mu_p
                       =\int g\widetilde g\,\Delta_p\,d\mu_p .
```
The left integral is bounded below and the right is $`O_E(p^{-1+4s}\delta_p(\log p)/p)`$ by $`\int\Delta_p\,d\mu_p=0`$. The sum of absolute logarithmic changes is $`O_E(e^{-1/s})`$.

For the triple, use (5) of the triple note with the three angular densities replaced, dropping the common scalars in the ratio. The unmodified integral is at least $`M_p^3`$. Change one density at a time. Conditional on its direction $`u`$, integration in the remaining two directions is bounded uniformly in $`u,p,s`$. Indeed bound the product of the three distance kernels by the average of their cubes. For either density $`W_*`$ one has
```math
\int W_*(x)|[u,x]|_p^{-6s}d\mu_p(x)
       \ll 1+\sum_{j\ge1} p^{6sj-j+\lfloor j/2\rfloor}\ll1
```
by the conditional averages on depth-$`j`$ disks in the reflections note. This also bounds the contribution of the distance between the two remaining directions by integration once more. Thus the absolute logarithmic change of the triple product is $`O_E(\sum_{p>Y}\delta_p(\log p)/p)=O_E(e^{-1/s}/s)`$. These comparisons use absolutely convergent ratios, leaving the original scalar regularizations unchanged.

It follows that taking the sum of the rational torus periods is discontinuous on this positive angular family, both in the angular total variation topology and for weak testing of the normalized adelic distributions, even when the full parameter family is kept. The local Fourier reflection and the unit-box masses alone cannot specify a continuous rational restriction with the required values. The changes in (1) are test measures, and need not be the quadratic gamma factors of a different global curve. This argument does not rule out a comparison using arithmetic properties specific to those gamma factors.

## 3. A finite lemma for a union of local Kummer tests

The construction of §1 also suffices for two independent endpoint labels, without telling the integrand which endpoint is being tested. We use the scalar input of §8 of [`kummer-reflections.md`](kummer-reflections.md). Fix $`k\ge2`$ and $`L_0`$ supported on its prime divisors as there. For $`r_0\ge1`$, let $`D`$ be the part of $`\operatorname{lcm}(1,\ldots,r_0)`$ supported on those same primes, and put
```math
N=(kD)^{r_0}L_0,\qquad N_j=k^jD^{j-1}L_0
                   \quad (1\le j\le r_0).
```
Thus $`D N_{r_0}=N`$, $`N_j/k=D N_{j-1}`$ for $`j>1`$, and $`N_1/k=L_0`$. Write $`q_{N,k}`$ for the map on degree-one cohomology induced by multiplication by $`N/k`$.

**Lemma.** Suppose $`r_0`$ classes $`u_i\in H^1(\mathbb Q,E[N])`$ have the property that at every prime outside a finite set at least one class vanishes locally. Then $`q_{N,k}u_i=0`$ for at least one $`i`$.

Choose a common finite Galois group $`G`$ through which the cocycles and torsion action factor. Let $`H`$ be its kernel of action on $`E[N]`$, so $`G/H=\Gamma_N`$ is the torsion image. By Chebotarev, for every $`g\in G`$ some representative satisfies $`u_i(g)\in(g-1)E[N]`$, a property independent of the representatives. Suppose no projection to $`k`$ vanishes. On $`H`$ the cocycles are homomorphisms and their kernels cover $`H`$. At least one has image of size at most $`r_0`$, by counting. Such an image is killed by $`D`$, since its prime divisors divide $`k`$. After projection to $`E[N_{r_0}]`$ this cocycle descends to $`\Gamma_N`$.

Inductively suppose a nonempty collection of the cocycles descends to $`\Gamma_N`$ after projection to $`E[N_j]`$. Let $`a=N_j/k`$ and choose $`g`$ above the central scalar $`1+a`$ in $`\Gamma_N`$, available since $`L_0\mid a`$. None of these projected cocycles can take a value in $`aE[N_j]`$ at that scalar. Otherwise subtract a coboundary making the value zero and commute with the scalar, as in §8 of the Kummer note. This would kill the projected cocycle after multiplication by $`a`$, precisely its projection to $`k`$. Thus on the coset $`gH`$ only the remaining cocycles can meet the local condition.

For a remaining $`u_i`$, the condition $`u_i(gh)\in aE[N]`$ cuts out either the empty set or a coset of the kernel of $`u_i|_H`$ modulo $`aE[N]`$, since $`u_i(gh)=u_i(g)+g u_i(h)`$. These sets cover $`H`$. If no cocycles remain we already have a contradiction. Otherwise, for one remaining cocycle the image modulo $`aE[N]`$ has size at most $`r_0`$, hence is killed by $`D`$. For $`j>1`$ projection to $`E[N_{j-1}]`$ kills its restriction to $`H`$. Indeed $`E[N]/aE[N]\simeq E[a]`$ by multiplication by $`N/a`$, and $`a=D N_{j-1}`$. All previously descended cocycles still descend there. In this way at least one new cocycle descends at each step. At $`j=1`$ all $`r_0`$ have descended and the scalar $`1+L_0`$ gives the contradiction. This proves the lemma.

## 4. Independent lifts with a weight in $`x`$ alone

Apply §3 with $`r_0=4`$. Use $`\mathcal S_j=\operatorname{Sel}_j(E/\mathbb Q)`$ and $`\mathcal A_j=\kappa_j(E(\mathbb Q))`$. For fixed $`\xi\in\mathcal S_k`$ take all pairs of lifts
```math
\mathcal T_\xi=
       \{(\eta,\theta)\in\mathcal S_N^2:
                                q_{N,k}\eta=q_{N,k}\theta=\xi\}.
```
For $`\lambda=(\eta,\theta)\in\mathcal T_\xi`$, the allowed set at each $`p>Y`$ is
```math
S_{\lambda,p}=\{\pm c_{\eta,p},\pm c_{\theta,p}\}
                     \subset E(\mathbb F_p)/N E(\mathbb F_p),
```
where $`Y`$ includes the primes dividing $`2kN_E`$ and the cosets are defined as in the Kummer note. Take any nonempty subfamily $`\mathcal B\subset\mathcal T_\xi`$. For a split unit residue of the prescribed size in §1, take either lift $`\bar P`$ on $`E(\mathbb F_p)`$. Reject that residue precisely when $`[\bar P]\notin\bigcap_{\lambda\in\mathcal B}S_{\lambda,p}`$. This rule is independent of the lift chosen and uses only $`x\bmod p`$ and the given local labels. Use (1) with this choice to form $`\widetilde{\mathcal P}_{\mathcal B,s}`$, and set
```math
\mathcal P_{\xi,s}(g)=
            \sum_{\emptyset\ne\mathcal B\subset\mathcal T_\xi}
               (-1)^{|\mathcal B|-1}\widetilde{\mathcal P}_{\mathcal B,s}(g)
                                                                    \tag{4}
```
with value zero for an empty indexing set. The formula is linear in the adelic family of marked integrals after taking the individual prime limits. In particular each term has the same determinant reflection with an angular weight independent of both endpoints. All normalizing scalars are the original ones.

We claim the exact pointwise identity
```math
\mathcal P_{\xi,s}(g)=\mathcal P_s(g)\,
  {\bf1}_{\left\{\begin{smallmatrix}
       u=x(P),\ v=x(Q)\ \text{with }P,Q\in E(\mathbb Q),\\
       \kappa_k(P),\kappa_k(Q)\in\{\xi,-\xi\}
   \end{smallmatrix}\right\}}.                                   \tag{5}
```
To see this, nonsplit pairs already give zero by §1. For split pairs and a fixed label $`\lambda`$, failure of either endpoint's local test at one prime $`p>Y`$ implies failure on a positive density of primes, before the size restriction. Indeed it is the condition that none of the four preimage torsors for the two coverings and two signs has a local point. These finite schemes are unramified at $`p>Y`$ and the condition is determined by Frobenius on one finite Galois set. The size restriction and removal of branch reductions affect only finitely many primes for a fixed pair. Thus §1 shows that each term in (4) is $`\mathcal P_s(g)`$ times the indicator of passing **both** endpoints for **all** the labels in $`\mathcal B`$. Inclusion-exclusion leaves the existence of one pair of labels working at every prime for both endpoints.

If $`\lambda=(\eta,\theta)`$ works, apply §3 to the four classes $`\eta\pm\kappa_N(P),\theta\pm\kappa_N(P)`$. One projection vanishes, so $`\kappa_k(P)=\pm\xi`$. The argument with $`Q`$ gives the other endpoint condition. Conversely choose signs so that both $`\pm\kappa_N(P)`$ and $`\pm\kappa_N(Q)`$ project to $`\xi`$, and take these as the two labels. They work at every good prime. This proves (5) without assuming the finiteness of Sha, and without requiring a rational generator list to define the local weights.

## 5. The resulting leading term

Use the rank and analytic hypotheses of the pair note, with $`r>0`$, $`d=|E(\mathbb Q)_{\rm tors}|`$, and the full canonical logarithmic $`x`$-height regulator $`R_E`$. Put $`m_\xi=|\{\xi,-\xi\}|`$. The same estimates as in §4 of that note, now restricted via (5), give
```math
\lim_{s\downarrow0}s^{2r}\sum_{g\in G(\mathbb Q)/T(\mathbb Q)}^*
                     \mathcal P_{\xi,s}(g)
  ={\bf1}_{\xi\in\mathcal A_k}
   \left(\frac{m_\xi}{|\mathcal A_k|}\right)^2
         \frac14\left(\frac{\pi}{2}\right)^r
                         \frac b{C_E}\frac{d^2}{R_E}.             \tag{6}
```
Indeed $`\mathcal A_k`$ has order $`k^r\#E[k](\mathbb Q)`$, and each rational Kummer class has the same leading Gaussian lattice density by translation on $`kE(\mathbb Q)`$. The selected classes are symmetric under negation, so passing to directions divides the point count by two as in the unrestricted sum. Coincident directions are lower order. Absolute convergence follows already by (5).

Consequently the average over $`\xi\in\mathcal S_k`$ of the left side of (6) weighted by $`(|\mathcal A_k|/m_\xi)^2`$ is the unrestricted leading term divided by $`\#\mathrm{Ш}(E)[k]`$. This isolates the finite Selmer multiplicity inside period sums whose inputs are local angular measures. Equation (6) uses a **prime limit before the rational sum**. The discontinuity in §2 shows why the weak Fourier identity cannot by itself identify that average with an ambient integral.
