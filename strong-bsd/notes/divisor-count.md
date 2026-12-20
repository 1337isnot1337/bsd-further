# Counting divisors by the discriminant away from a set of places

> [Check of the counting arguments](divisor-count-audit.md). Under the stated inputs, the comparison of the two constants is equivalent to the missing BSD formula.

Research note. The counting statement below does not use BSD, a Riemann hypothesis or finiteness of Sha. Its application in the last section uses the rank, finiteness and analytic hypotheses of [`twists.md`](twists.md). The comparison between two families of divisors there remains open.

## 1. The counting statement

Let $`C/\mathbb Q`$ be an everywhere locally soluble genus-one curve with Jacobian $`E`$, and fix a rational line bundle $`L`$ of degree $`m\ge2`$ on $`C`$. Let $`S`$ be a finite set of primes containing all bad primes of $`E`$. Use the invariant differential $`\omega`$ on $`C`$ induced by a global minimal differential of $`E`$. The measures below are those of the absolute differential, with $`\mathbb Z_p`$ of measure one. Set
```math
V_S=\int_{E(\mathbb R)}|\omega|\ \prod_{p\in S}
                           \int_{E(\mathbb Q_p)}|\omega|_p
       =\Omega_E\prod_{p\mid N}c_p(E)\prod_{p\in S}\frac{n_p}{p},
\quad
 n_p=\begin{cases}p+1-a_p& p\ \text{good},\\p-a_p& p\ \text{bad}.\end{cases}
```
This follows by smooth Néron reduction and the component count. All the same volumes apply to $`C`$ by translation.

For a reduced effective rational divisor $`D\in|L|`$, at $`p\notin S`$ take the order $`A_{D,p}`$ of its schematic closure in the smooth proper model of $`C`$ over $`\mathbb Z_p`$. Such a model exists since $`C`$ has a local point. The choice of a local point does not matter, as translations extend on the good model. Define the positive integer
```math
\Delta^S(D)=\prod_{p\notin S}p^{v_p(\operatorname{disc} A_{D,p})}.
```
This is the discriminant of the order away from $`S`$. Replacing the order by the maximal order of its algebra can change the count.

At each place in $`S\cup\{\infty\}`$ require $`D`$ to split into $`m`$ distinct rational points over that completion. Initially keep these points separated, using a compact domain $`\mathcal U_v`$ of such divisors in the local linear system with boundary of measure zero. Exhaust the split distinct locus by such domains after taking the counting limit. For example, use small positive lower bounds on all pairwise distances for any compatible local metric, choosing bounds where the boundary has measure zero. We count each divisor once, with no ordering of its points.

Let $`N_{C,L,S}(B,\mathcal U)`$ count the **irreducible** divisors over $`\mathbb Q`$ satisfying the local restrictions and $`\sqrt{\Delta^S(D)}\le B`$. Write
```math
k_{m,S}=\frac{1}{m\,\zeta(m)(m!)^{1+|S|}}
                   \prod_{p\in S}\frac{1-p^{-1}}{1-p^{-m}}.
```
Then the iterated limit is
```math
\boxed{\displaystyle
   \lim_{\mathcal U\uparrow}\lim_{B\to\infty}
                   \frac{N_{C,L,S}(B,\mathcal U)}{B}
                         =k_{m,S}\, V_S^{\,m-1}.}                 \tag{1}
```
The inner limit may equivalently count all reduced divisors. The order of limits matters here. I give no uniform estimate near the discriminant locus. No points of $`C(\mathbb Q)`$ are required for (1).

## 2. The discriminant form

Put $`V=H^0(C,L)`$. At every $`p\notin S`$ extend $`L`$ to the smooth proper model and use its integral lattice of global sections. The extension exists by closure of a divisor on the regular model, and two extensions differ by a multiple of the whole special fiber. Fix extensions coming from a spread at almost all primes. The resulting lattices define a free $`\mathbb Z[1/S]`$-module of rank $`m`$, since that ring is principal. Choose a basis $`e_1,\ldots,e_m`$ and use the same basis over all the completions. Here $`\mathbb Z[1/S]`$ denotes the ring obtained by inverting the primes in $`S`$.

For a nonzero section $`s`$, with divisor $`D`$, let $`A_D=H^0(D,\mathcal O_D)`$. The cohomology sequence of
```math
0\to L^{-1}\xrightarrow{s}\mathcal O_C\to\mathcal O_D\to0
```
and Serre duality via $`\omega`$ give
```math
0\to\mathbb Q\xrightarrow{1} A_D
              \xrightarrow{\delta_s}V^\vee
              \xrightarrow{\lambda\mapsto\lambda(s)}\mathbb Q\to0. \tag{2}
```
This also holds over $`\mathbb Z_p`$ outside $`S`$ for a primitive section. Indeed the special fiber is integral so the nonzero reduction of a primitive section is a nonzerodivisor. Its zero scheme is finite flat of degree $`m`$ by properness and fiberwise regularity. It is the schematic closure of the generic divisor. Cohomology commutes with base change here by the genus-one dimensions in each fiber and the minimal differential is a generator of the relative dualizing sheaf.

For a basis $`1,f_1,\ldots,f_{m-1}`$ of $`A_D`$, send its determinant to
```math
\delta_s(f_1)\wedge\cdots\wedge\delta_s(f_{m-1})\wedge\lambda,
                  \qquad\lambda(s)=1 .
```
This determinant isomorphism is independent of the last lift. Let $`\mathcal D(s)`$ be the trace-pairing discriminant on the determinant vector mapping to $`e_1^\vee\wedge\cdots\wedge e_m^\vee`$. The discriminant on a determinant vector is quadratic in that vector. Scaling $`s`$ by $`a`$ scales the displayed isomorphism by $`a^{-m}`$, so $`\mathcal D(as)=a^{2m}\mathcal D(s)`$. The trace form and determinant isomorphism vary algebraically even at nonreduced divisors, by the universal finite flat zero scheme away from the zero section in $`V`$. Hence this is a homogeneous polynomial, using that a regular function away from the origin in affine dimension at least two extends across it. It vanishes exactly on the nonreduced locus in characteristic zero.

Take primitive integer coordinates for $`s`$, unique up to sign. By (2) over $`\mathbb Z_p`$ the valuation of $`\mathcal D(s)`$ away from $`S`$ is exactly the discriminant valuation of the order just defined. For reduced $`D`$, the product formula gives
```math
\sqrt{\Delta^S(D)}
              =|\mathcal D(s)|_\infty^{1/2}
                            \prod_{p\in S}|\mathcal D(s)|_p^{1/2}. \tag{3}
```
No choice of integral model or origin on $`C`$ at the excluded places enters this identity.

## 3. The local change of variables

Use the affine chart $`s=e_m+\sum_{j<m} t_j e_j`$ and a split distinct divisor $`D=x_1+\cdots+x_m`$. On the ordered space the last point is determined by the others and the class of $`L`$, using the usual genus-one sum map. In these coordinates,
```math
\boxed{\quad
         |\mathcal D(s)|_v^{-1/2}\prod_{j<m}|dt_j|_v
                    =\prod_{i<m}|\omega(x_i)|_v .
       \quad}                                                     \tag{4}
```
To verify (4), identify $`A_D`$ with the split algebra. Take $`f_i`$ to be the $`i`$-th coordinate idempotent for $`i<m`$. The basis $`1,f_1,\ldots,f_{m-1}`$ has discriminant one. The residue formula for Serre duality computes
```math
\delta_s(f_i)(e_j)=
               \operatorname{res}_{x_i}(e_j\omega/s)
               = e_j(x_i)\frac{\omega}{ds}(x_i)
```
up to the common sign convention on the boundary. The quotient uses any local trivialization at this simple zero. Differentiating $`s(x_i)=0`$ shows that the matrix in the first $`m-1`$ columns is precisely the negative Jacobian to $`\omega(x_i)`$, up to that sign. In the determinant isomorphism we may take $`\lambda=e_m^\vee`$. The absolute determinant is therefore $`|\mathcal D(s)|_v^{-1/2}`$, as required.

The left side of (4) gives a well-defined projective density since the degree is $`2m`$. Write $`I_v(\mathcal U_v)`$ for its integral. The ordered space maps onto the split locus with degree $`m!`$ on local points, with no ordering convention required. The diagonals excluded in $`C(\mathbb Q_v)^{m-1}`$ have measure zero. It follows that
```math
\lim_{\mathcal U_v\uparrow} I_v(\mathcal U_v)
                 =\frac1{m!}\left(\int_{C(\mathbb Q_v)}
                                             |\omega|_v\right)^{m-1}.     \tag{5}
```
In particular this local integral is finite, including at the bad primes and at the real place.

## 4. Global counting and irreducibility

For fixed compact restrictions the real set of allowed section vectors with $`|\mathcal D(s)|_\infty^{1/2}\le1`$ is bounded, by homogeneity and separation from the discriminant on the unit sphere. It has boundary of volume zero. In the projective chart of §3, write an arbitrary vector as $`a s`$, so Lebesgue measure is $`|a|^{m-1}da\,dt`$. Integration in both real directions gives volume $`2I_\infty(\mathcal U_\infty)/m`$.

At $`p\in S`$ take primitive vectors $`y\in\mathbb Z_p^m`$, meaning at least one coordinate is a unit. Then
```math
\int_{[y]\in\mathcal U_p,\ y\ {\rm primitive}}
                |\mathcal D(y)|_p^{-1/2}\,dy
                         =(1-p^{-1})I_p(\mathcal U_p).            \tag{6}
```
Indeed partition by the first coordinate of maximal absolute value and use it for the projective chart. Its scalar is a unit of measure $`1-p^{-1}`$. This argument works at 2 as well.

For each fixed compact restriction the valuations in (6) take finitely many values. On the corresponding local pieces (3) changes the real dilation by a constant times $`B^{1/m}`$. Its volume scales by $`B`$ times the product of the inverse local square roots. At fixed congruence conditions the ordinary lattice count has its Lebesgue main term by Riemann summation, with local densities by the Chinese remainder theorem. Approximation by finite unions of congruence classes works for the specified boundary-zero restrictions. Primitivity away from $`S`$ contributes $`\prod_{p\notin S}(1-p^{-m})`$. For example the error in ignoring common prime divisors above $`Y`$, divided by $`B`$, is bounded by a constant times $`\sum_{p>Y}p^{-m}`$ since all nonzero vectors lie in a box of side $`O(B^{1/m})`$. Finally divide by two for the two signs of a primitive representative. Thus the inner limit for reduced divisors is
```math
\frac1{m\zeta(m)}\prod_{p\in S}\frac{1-p^{-1}}{1-p^{-m}}
                   \prod_{v\in S\cup\{\infty\}}I_v(\mathcal U_v).  \tag{7}
```

For irreducibility there is an elementary sieve. At any additional good prime $`q\notin S`$, reduction is uniform among nonzero projective section classes in the limiting count. Identify the special fiber with the group using an origin over $`\mathbb F_q`$. Write $`F`$ for Frobenius. The trace $`T_j=1+F+\cdots+F^{j-1}`$ maps $`E(\mathbb F_{q^j})`$ onto $`E(\mathbb F_q)`$, since it is an isogeny and $`(F-1)T_j=F^j-1`$. Points of degree $`m`$ giving irreducible divisors in the prescribed system are exactly the full-degree points with $`T_m x`$ equal to its sum class. The full trace fiber has $`q^{m-1}(1+O_m(q^{-1/2}))`$ elements by Hasse. A proper subfield of degree $`j\mid m`$ contributes at most
```math
(m/j)^2\,\#E(\mathbb F_{q^j})/\#E(\mathbb F_q)
                   =O_m(q^{j-1}),
```
by applying $`[m/j]T_j`$, including when $`m=2`$. Divide by $`m`$ and by the size of projective space to obtain the probability $`1/m+O_m(q^{-1/2})`$ of irreducible reduction. Such a reduction forces generic irreducibility by flat closure of any proper subdivisor. The congruence restrictions are independent at each fixed finite set of auxiliary primes in (7). Letting the number of those primes grow after the counting limit shows the reducible contribution is zero. Substitution of (5) proves (1).

## 5. A comparison between two splitting types

Here is an application to the leading coefficient. Let $`m\ge3`$. For every $`a\in\mathrm{Ш}(E)[m]`$, take one torsor $`C_a`$ in its class and one rational degree-$`m`$ line bundle $`L_a`$. There is such a bundle. The degree-$`m`$ Picard torsor has class $`ma=0`$, and the Brauer obstruction to representing a rational divisor class by a rational line bundle vanishes locally by the existence of local points and hence globally by Brauer reciprocity. In the following counts divide each limiting coefficient of $`B`$ by the explicit $`k_{j,S}`$ for the degree $`j`$ of the irreducible part.

* Let $`A_m(S)`$ be the sum over $`a`$ of the normalized counts (1) of irreducible degree-$`m`$ divisors in $`|L_a|`$. It is independent of the chosen bundles.
* Let $`D_m(S,t)`$ count degree-$`m`$ divisors on $`E`$ with **one rational point** $`P`$ and a single irreducible residual divisor of degree $`m-1`$, with total sum $`Q`$ in the group law. Apply (1) to the residual divisor alone, of sum $`Q-P`$, and normalize by $`k_{m-1,S}`$. Sum over $`P,Q\in E(\mathbb Q)`$ with weights $`w_t(P)w_t(Q)`$, where
```math
w_t(P)=\mathbf 1_{H_E(P)\le t^2}
                      \exp\!\left(-\frac{\pi H_E(P)}{e^\gamma t}\right),
      \qquad Z(t)=\sum_{P\in E(\mathbb Q)}w_t(P).
```
Here $`H_E`$ is the canonical logarithmic $`x`$-height in the October convention. These are finite sums at each fixed $`t`$. The rational component is distinguished by the factorization itself. Its intersection with the residual divisor after reduction is **not** charged in the order discriminant. In particular the order for this count is the product with the rational summand separated.

No other locally soluble torsor contributes to the second type because having a rational point trivializes it. By §1,
```math
A_m(S)=|\mathrm{Ш}(E)[m]|\,V_S^{m-1},\qquad
       D_m(S,t)=Z(t)^2 V_S^{m-2}.                                 \tag{8}
```
Take $`S(t)`$ to contain the primes up to $`e^t`$ together with the bad primes. Let $`\phi`$ be a nonnegative smooth test of integral one supported in $`(1,2)`$. Assume the rank, finiteness and elliptic RH inputs of the twists note, and take $`m=m(T)`$ through factorials tending to infinity. Then
```math
\boxed{\displaystyle
  \lim_{T\to\infty}\int_1^2\phi(v)
      \log \frac{ A_m(S(Tv)) }{ \sqrt{2}\,D_m(S(Tv),Tv)}\,dv
    =\log\left(\frac{\Omega_E R_E\,|\mathrm{Ш}(E)|\prod_p c_p(E)}
                         {d_E^2 C_E}\right).}                    \tag{9}
```
Indeed $`Z(t)^2=(1+o(1))d_E^2(e^\gamma t)^r/R_E`$ by Poisson summation on the height lattice, $`d_E=\#E(\mathbb Q)_{\rm tors}`$, and the order of $`\mathrm{Ш}(E)[m]`$ stabilizes. Equation (11) of [`lattice.md`](lattice.md) or the smoothed prime product of [`twists.md`](twists.md) gives the remaining factor with precisely the displayed $`\sqrt2`$. The application here only needs the analytic prime product from that note. It does not require the low-rank formula for any auxiliary twist.

The comparison still needed is that the left side of (9) vanishes. Formula (1) by itself cannot establish that. Each linear system contributes the same local volume, leaving the number of systems on one side and the height distribution of rational points on the other. The two different treatments of the discriminant along the rational component in particular must be respected in any comparison using a degeneration of irreducible divisors.
