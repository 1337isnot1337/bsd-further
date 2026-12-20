# Two CM extensions and a common Hilbert period

Here is a proposed way to supply the two lower bounds left in [`tame-norm-example.md`](tame-norm-example.md). Fix $`\ell=449`$ or $`6317`$. The goal is
```math
\ell_{\mathbb Z_\ell}\mathrm{Ш}(E^{(4937)}/\mathbb Q(\zeta_{19})^+)
                                      [\ell^\infty]\ge2.                 \tag{1}
```

**Scope.** This is a conditional argument. Besides the inputs of the example, use solvable base change, ordinary Hida theory and the main-conjecture divisibility of [X. Wan, Theorem 101](https://doi.org/10.1017/fms.2015.16). Section 3 isolates the precise relative interpolation statement (H) used at a boundary specialization. Its justification from Wan's Proposition 84 and the weight-one extension of Hida's formula deserves separate review. We give the argument with (H) explicit so one can assess the conclusion without assuming an integral period comparison between base change and the original rational form.

## 1. Choice of fields

Use the notation
```math
\begin{aligned}
   F&=\mathbb Q(\zeta_{19})^+,\qquad T=3909=3\cdot1303,\qquad
                  H=F(\sqrt T),\\
   B&=E^{(-3)},\qquad E:y^2=x(x-10)(x-17),\\
   K&=H(\sqrt{-3\cdot4937}),\qquad
   K'=H(\sqrt{-59}).
 \end{aligned}
```
The totally real field $`H`$ has degree 18. Both $`K,K'`$ are CM, abelian over $`\mathbb Q`$, with group over $`F`$ elementary abelian of order four. Over $`H`$ we also have $`B\simeq E^{(-1303)}`$. In particular the only bad primes of $`B/H`$ are those over $`2,5,7,17`$. For either $`J=K,K'`$, Artin factorization gives
```math
L(B/J,s)=\prod_{d\in S_J} L(E^{(d)}/F,s),
```
where
```math
\begin{aligned}
   S_K &=\{-3,-1303,4937,19298733\},\\
   S_{K'} &=\{-3,-1303,177,76877\}.
 \end{aligned}
```
The two negative twists are common. The change from $`K'`$ to $`K`$ replaces two positive twists by two others.

Take $`\Sigma`$ in $`H`$ over the rational primes
```math
2,3,5,7,17,19,59,1303,4937,\ell .
```
Away from $`\ell`$ we remove these Euler factors. The residue degrees in $`H`$ for the nine fixed rational primes, in the displayed order, are
```math
18,9,9,6,9,2,9,3,18.
```
Every place in this list and over $`\ell`$ splits in **both** CM extensions, except that the places above 4937 ramify in $`K/H`$ and those above 59 ramify in $`K'/H`$. To check this, use orders modulo 19 up to sign for the degree in $`F`$, with degree one at 19. Double the residue degree for the primes inert in the quadratic factor of $`H`$. At 3 use the radicand $`-1303\cdot4937`$ for $`K`$. The remaining checks are quadratic characters over the residue fields, using the unramified quadratic character at 2. Thus both extensions satisfy Wan's condition (4), including splitting at every place ramified in $`H/\mathbb Q`$. Both have finite ramification.

For a place over $`\ell`$ the degree $`f_\ell`$ and rational trace $`a_\ell(B)`$ are
```math
(6,-10) \text{ at }449,\qquad (18,-18)\text{ at }6317.
```
In particular $`B`$ is ordinary at these places and $`a_\ell(B)^{f_\ell}\ne1\bmod\ell`$. At every fixed prime $`q`$ above, with degree $`f`$, the code checks $`q^f\not\equiv\pm1\bmod\ell`$ and that the inverse Euler factor at $`s=1`$ is an $`\ell`$-unit. At good places this last test is
```math
q^f+1-b_f\ne0\bmod\ell,\qquad
        b_0=2,\quad b_1=a_q,\quad b_{i+2}=a_q b_{i+1}-q b_i ,
```
using $`E^{(-1303)}`$ at 3 and $`B`$ elsewhere. At the multiplicative places the test is $`q^f-a_q^f\ne0\bmod\ell`$. At 2 the inverse Euler factor is one. The residue degrees are unchanged in the two CM extensions and ramification occurs only at good primes. All geometric component orders are $`\ell`$-units.

## 2. The ordinary family and the divisibility

Let $`f`$ be the Hilbert form of $`B/H`$, obtained by cyclic base change and ordinary stabilization. It is cuspidal by the large image. It has parallel weight two and trivial character. For a parallel Hida family through it take a local normal coefficient domain $`\mathbb I`$ finite over the parallel weight ring. Use the same branch and ordinary roots for both fields. The tame level is minimal. The following checks explain the use of Wan's Theorems 8, 82(ii) and 101.

* On each of the abelian fields, even after adjoining $`\mu_\ell`$, the residual image contains $`\mathrm{SL}_2(\mathbb F_\ell)`$ by the commutator argument of [`tame-triples.md`](tame-triples.md) §9. In particular the residual irreducibility hypotheses hold. The ordinary characters are distinct on inertia at $`\ell`$.
* At $`5,7,17`$ the geometric multiplicative order two is prime to $`\ell`$, so the residual inertia still has nontrivial monodromy. At 2 the potentially good inertia image has order dividing 24, so reduction preserves its ramification and conductor. Thus $`f`$ provides a minimal modular lift, ordinary of weight two at $`\ell`$. The Ihara condition for odd degree in Theorem 8 does not enter. The residue-size exclusion there holds at 2, and the other inertia restrictions away from $`\ell`$ are reducible.
* All primes dividing the tame level split in both extensions. Hence $`M^-=1`$, with zero prime factors, of the parity required for degree 18. The ramification condition at primes dividing $`M^-`$ is empty. The prime $`\ell`$ is unramified in $`H`$, and every place over it splits over $`H`$ in both CM fields. Theorem 101 is the relevant divisibility. The characteristic-zero infinitude statement in Theorem 102 has a different splitting hypothesis and would not give a bound on a finite group.

Write $`R_J=\mathbb I[[\Gamma_J]]`$ in Wan's notation, $`X_J^\Sigma`$ for the dual ordinary Selmer module of §2.5.2, and $`\mathcal L_J^\Sigma`$ for his integral imprimitive function, with trivial branch character. Let $`\phi_J`$ be specialization to $`f`$ and the trivial character of $`\Gamma_J`$, using a common coefficient DVR $`\mathcal O`$ at the two points. Write $`v_\ell(\ell)=1`$ also on $`\operatorname{Frac}\mathcal O`$. We use
```math
\operatorname{Fitt}_{R_K,0}(X_K^\Sigma)
       \ \subseteq\ \operatorname{char}_{R_K}(X_K^\Sigma)
       \ \subseteq\ (\mathcal L_K^\Sigma),\qquad
               \mathcal L_{K'}^\Sigma\in R_{K'}.                       \tag{2}
```
The first inclusion follows by localization at height one over the normal domain, including the zero-ideal convention for positive rank. The second is Wan's divisibility. Only integrality will be needed for the other field.

## 3. The precise interpolation issue

Use a fixed embedding of the algebraic numbers at $`\ell`$. The quotient on the right below is algebraic by §4. The input needed, when both complex values are nonzero, is
```math
\phi_K(\mathcal L_K^\Sigma)\ne0,\quad
  \phi_{K'}(\mathcal L_{K'}^\Sigma)\ne0,\qquad
  v_\ell\left(\frac{\phi_K(\mathcal L_K^\Sigma)}
                       {\phi_{K'}(\mathcal L_{K'}^\Sigma)}\right)
      =v_\ell\left(\frac{L(B/K,1)}{L(B/K',1)}\right).                   \tag{H}
```
Even a lower bound in the displayed direction, with left-hand side greater than or equal to right-hand side, suffices. In fact we will only use divisibility of the numerator by $`\ell^2`$, which also holds if the numerator vanishes.

Here is the proposed reduction of (H) to the specialization used by Wan. It matters that the **Hilbert cusp form stays fixed**.

1. In Wan §7.2.1 the integral functional is obtained by multiplying the projector by a congruence generator in the Hecke algebra of the form. Thus the multiplier between the two functions of Theorem 82 is common, as one sees on the generic interpolation locus, hence as an identity of fractions. At the classical point the projector is regular in characteristic zero, by separation of the new eigensystem and the distinct ordinary root. Use the same generator and branch. The ordinary classical comparison uses the same Petersson pairing, stabilization factor and congruence module in both quotients. This avoids any assertion that the Hilbert canonical period is a unit times a power of an elliptic period.
2. The interpolation locus of Theorem 82 by itself omits the desired point. Wan Remark 83 and Proposition 84 pass to [Hida's Rankin function](https://www.numdam.org/item/AIF_1991__41_2_311_0/) on the parallel subfamily. The comparison of the nonintegral functions is up to a unit and the Euler factors at deleted primes. At weight two with trivial CM character it uses the weight-one theta specialization. The local factors over $`\ell`$ are common since both quadratic algebras are split there. The ordinary unit root $`\alpha_v`$ satisfies $`\alpha_v\not\equiv1`$ in the residue field, so factors $`1-\alpha_v^{-1}`$ do not vanish. The root numbers away from $`\ell`$, the different factors and the powers of the conductors at the variable ramified places are units. The Euler factors deleted at $`\Sigma`$ are units by §1.
3. More explicitly, in [Hida, §§5 and 10](https://www.numdam.org/article/AIF_1991__41_2_311_0.pdf) the first form has parallel weight two and the second has parallel weight one, with the difference $`j=1`$ at the meeting point of the two cases of (10.3). No positive order of differentiation is needed. The local degree-two data for the second form at the trivial CM character are $`1\oplus\epsilon_{J/H}`$. The Rankin value therefore factors as $`L(B/H,1)L(B/H,\epsilon_{J/H},1)`$, with the same archimedean and first-form periods for $`J=K,K'`$. The second form varies, but its Petersson norm does not occur in Hida's denominator. Its ordinary stabilization at the split places is the specialization with unit root one. In the unfolding, the cusp form in the first variable ensures convergence initially in a right half-plane and kills the constant Fourier coefficient of the second form. At the weight-one endpoint one has to use this Eisenstein specialization of the theta series. Hida's Corollary 6.2 allows the parallel weight-one Eisenstein calculation for $`H\ne\mathbb Q`$.

### Boundary calculation for review

One can go further than the weight inequalities in point 3. In Hida's notation, writing $`{\bf t}`$ for the vector of ones, put
```math
n(P)=0,\quad n(Q)=-{\bf t},\quad
         v(P)=v(Q)=0,\quad m(P)=0,\quad m(Q)=-1 .
```
Here $`P`$ denotes $`f`$, and $`Q`$ denotes the second input to the convolution. The identities (10.3a,b) hold with equality. The output, on which one uses ordinary classical control, is of weight **two**. This distinction is useful because at $`Q`$ the induced theta series itself is Eisenstein. Below is a proposed justification of the substitution in Hida's calculation.

* Use the normalized CM family attached to the characters of $`J`$, with one prime at each split place above $`\ell`$ omitted in the ordinary ideal sum. At its trivial character, the coefficient at an integral ideal $`\mathfrak a`$ prime to $`\ell`$ counts ideals of $`J`$ of relative norm $`\mathfrak a`$. It is
```math
\sum_{\mathfrak b\mid\mathfrak a}
                                  \epsilon_{J/H}(\mathfrak b),
```
by factorization of the Dedekind zeta function. At $`v\mid\ell`$ only the unremoved prime is allowed, giving coefficient one at every power of $`v`$. These are precisely the coefficients of the ordinary stabilization of the parallel weight-one Eisenstein series for $`(1,\epsilon_{J/H})`$, normalized by the coefficient of the unit ideal. The stabilization $`1-V_v`$ removes the constant at every standard component. To check this assertion without assuming equality of constants at different cusps, let $`A_v`$ be translation by a uniformizer on the finite ray class group of the standard constant coefficients (Hida, Theorem 1.1). In (2.2a) the weight twist $`v(Q)`$ is zero, and the normalized determinant $`q_v\langle v\rangle=\epsilon_{J/H}(v)`$ is one. The Hecke eigenvalue on the unstabilized series is two, hence $`(A_v+A_v^{-1})a_0=2a_0`$. Thus $`(A_v-1)^2a_0=0`$. Finite order in characteristic zero implies $`A_va_0=a_0`$, which gives the assertion by the shift formula in §7.B. In the CM family the standard constants are already zero by specialization from its cuspidal weights. This gives matching standard expansions, including the constant, on every narrow class. This assertion concerns the standard expansions at infinity, without asserting classical vanishing at arbitrary cusps.
* In (10.1) take the product with Hida's Eisenstein measure first. At $`j=1`$ the auxiliary expansion is that of (10.4a) with differentiation order zero, by §§6 and 8. The tame level change on the second factor just changes the arguments of the same standard expansions. Thus the specialized product has the standard expansions of a classical holomorphic product of weight two. The measure construction puts the product in the completed cuspidal space. Apply the ordinary idempotent $`e`$ before taking the tame trace, as in (10.1). The formula (2.2b) for each $`U_v`$ transports the matching expansions through every power, hence through the ordinary limit. On the classical side this limit exists on the finite-dimensional space of weight-two forms at the given level, by the ordinary projection. On the completed cuspidal side Corollary 3.3 identifies the ordinary output at this weight with classical cusp forms at sufficiently large level. By the classical expansion principle these projected products agree. In particular one can take the tame trace **after** this identification. Section 7.D–E also defines the trace on the completions. Lemma 9.3 then applies to the output. No classical control theorem at weight one is being used.
* In the rest of Case I the identities of Propositions 7.3 and 7.4 are for modular forms, and the product has differentiation order zero. The trace adjunction can be used against the first cusp form. The Rankin unfolding (4.6)–(4.9) still pairs against a cusp form. It converges absolutely in a right half-plane since the other input has polynomial growth at cusps. In integration along the unipotent direction the zero coefficient of the other input can pair only with the zero coefficient of the cusp form. It therefore contributes zero. Meromorphic continuation gives the same identity at the evaluation in (10.4b,c). The twisting and Fricke factors for the second input here can also be read off from the induced pair of degree-one characters. The tame conductor of this pair is the relative discriminant, prime to the level of $`f`$, and its finite root number away from $`\ell`$ and conductor powers are $`\ell`$-units. At primes of coprime conductors the Rankin factors are those for $`f`$ and $`f\otimes\epsilon_{J/H}`$, with the specified imprimitive factors removed.

For an explicit local check write $`q_v=\ell^{f_\ell}`$, and $`\alpha_v`$ for the unit root at $`v`$. With Hida's nonunitary parameters the second form has $`\xi=\xi'=1`$ on a uniformizer, the first has $`\eta=\alpha_v,\ \eta'=q_v/\alpha_v`$. Hida's Lemma 5.3(v), unramified principal-series case, gives
```math
E_v=\frac{(1-\alpha_v^{-1})^2}{(1-\alpha_v/q_v)^2}.
```
The deleted local factors relative to the complete complex value contribute $`(1-\alpha_v^{-1})^2(1-\alpha_v/q_v)^2`$. The product is $`(1-\alpha_v^{-1})^4`$. The stabilization term of Lemma 5.3(vi) involves $`(1-\alpha_v^{-2})(1-q_v\alpha_v^{-2})`$. Both expressions are units since $`\alpha_v\bmod\ell`$ equals 77 or 5083 and the squares are 92 or 359, respectively. The $`\ell`$-local expressions are identical for the two CM fields in any case.

This is the proposed verification of the boundary input. The most sensitive identifications are the normalized ordinary theta expansion on Wan's subfamily, its identification with the specialized convolution before the trace, and the passage from the projector function to its integral multiple at that point. We retain (H) in the hypotheses pending independent review of these identifications.

### Support convention in the convolution

There is a printed discrepancy relevant to this argument. With $`L`$ the auxiliary tame level, Hida (8.1a,b) and (8.3a,b) print a coprimality condition with $`L\ell`$ on the index ideal $`y\mathfrak r`$. The expansion just below (10.4a) instead requires that $`y_\ell`$ be a unit, imposing coprimality with $`L\ell`$ on the **divisor** in the sum. These conditions differ even for an index equal to a single prime of $`L`$. We use the latter convention. It agrees with (6.3), Corollary 6.2 and the twist described on page 375. This choice needs to be made at the measure stage.

Here is the proposed construction with this convention. In (8.1a) give the index zero coefficient unless it is integral and $`y_\ell`$ is a unit. Otherwise sum the same evaluations at $`(y_\ell,[\mathfrak a])`$ over $`\mathfrak a\mid y\mathfrak r`$, $`(\mathfrak a,L\ell)=1`$. Keep the constant coefficients zero. The ray class in each evaluation is defined and the coefficient functionals have uniformly bounded norm by the nonarchimedean triangle inequality. All factors removed in converting the normalized coefficient in (8.1a) back to the expansion are units on this support. To see that the expansions lie in the completed space, first evaluate on the dense span of test characters and monomials in the proof of Theorem 8.1. For differentiation order zero the expansion is exactly that of Corollary 6.2 twisted at $`\ell`$ as on page 375, with the trivial twist understood as deletion of the indices nonunit at $`\ell`$. Indeed (6.3) extends the divisor character by zero at the excluded ideals. Higher monomials use the expansion derivative of §7.G. The uniform bound and the definition of the completed modular space by closure now give the measure. In (8.3b) the change of divisor $`\mathfrak a\mapsto y\mathfrak r/\mathfrak a`$ moves the coprimality restriction to the complementary divisor. Case I above uses (8.3a). The covariance (8.4) is unchanged since multiplying the $`\ell`$-part of the index by a unit preserves the support. Section 9 only needs this measure in the completed modular space before multiplying by the cuspidal family.

With this construction the input expansion in the computation of (10.4a) is the one used in §10. One must use the same measure on the generic locus and at the boundary. The generic interpolation identities of §10 then identify the resulting fraction by density, as needed to compare with Wan's Proposition 84. This is a proposed reconciliation of the two printed formulas. It is included in the review of (H).

## 4. The signed computations

Let $`d`$ be one of the six fundamental discriminants in §1 and $`\eta_d=(d/\cdot)`$. For $`t=1,19`$ take the half sums of [`tame-norm-example.md`](tame-norm-example.md) at denominator $`|d|t`$. For $`d<0`$ replace the real projection by the imaginary projection in units of the primitive imaginary length $`\omega_E^-`$. Indeed then $`\eta_d\chi`$ is odd for $`\chi`$ an even character of conductor $`t`$. Pairing opposite paths gives twice $`i`$ times the imaginary projection in the full Fourier sum. With $`\tau(\eta_d)=i\sqrt{|d|}`$ the resulting half sums are the corresponding Gauss-normalized values. Use [`companion-three.md`](companion-three.md) §5 for exactness in the imaginary calculation. For $`d>0`$ use [`cassels-period-proof.md`](cassels-period-proof.md). The two algorithms keep the signs of the continued-fraction columns differently.

Write $`b_d`$ for the first sum and $`P_d`$ for the polynomial of the nine half sums at $`t=19`$, sorted by the exponent of 2 modulo 19 up to sign. Let $`x_d^2,y_d^2`$ be the norms of $`P_d(\zeta_3)`$, $`P_d(\zeta_9)`$, respectively. The exact output is

| $`d`$ | $`b_d`$ | $`x_d`$ | $`y_d`$ |
|---:|---:|---:|---:|
| $`-3`$ | 4 | 4 | 359 |
| $`-1303`$ | 144 | 72 | 2368521 |
| 177 | 16 | 82 | 199153 |
| 76877 | 64 | 1104 | 3811040109 |
| 4937 | 144 | 6 | 8508999 |
| 19298733 | 4096 | 12720 | 9397930902189 |

The program [`tame-hilbert.cc`](../checks/tame-hilbert.cc) recomputes all twelve sums, building the imaginary table with ball arithmetic. The program [`tame-hilbert.py`](../checks/tame-hilbert.py) records every coefficient, checks the norms by integer determinants and verifies
```math
P_d(1)=(4-2\eta_d(19))b_d .
```
With the executable option it compares the complete arrays. The largest denominator is $`366675927`$.

The product over the nine even characters has the corresponding real or imaginary period to the ninth power. The remaining factors besides $`b_dx_d^2y_d^2`$ are powers of two, roots of unity, Gauss sums and powers of $`\sqrt{|d|}`$, all $`\ell`$-units. The negative twists coincide and there are two positive twists in each set. Thus all transcendental periods cancel in the quotient of the two complex values. Its valuation is
```math
\sum_{d\in S_K} v_\ell(b_dx_d^2y_d^2)
       -\sum_{d\in S_{K'}} v_\ell(b_dx_d^2y_d^2)=2 .                 \tag{3}
```
The entire contribution is from $`y_{4937}=3\cdot449\cdot6317`$. Both values are nonzero. By (H) and **integrality** at $`K'`$, (3) gives
```math
\phi_K(\mathcal L_K^\Sigma)\in\ell^2\mathcal O .
```
There is no need for a unit theorem for the value at $`K'`$.

## 5. Integral specialization and extraction of the summand

Here are details of the algebraic specialization. In particular specializing an equality of characteristic ideals is unnecessary. Let $`R=R_K`$, $`\phi=\phi_K`$, $`\mathcal T`$ be the free big representation in Wan §2.5.2 and $`M=\mathcal T\otimes_R R^\vee`$, with $`{}^\vee`$ the continuous Pontryagin dual. At $`\phi`$ the geometric representation is twisted by the cyclotomic character there, giving the ordinary Tate module of $`B`$. The representation at weight two is determined integrally up to homothety by residual irreducibility. The rank-one ordinary quotient is unramified at each place over $`\ell`$ at this point. The Frobenius eigenvalue is the unit root or its inverse according to the Frobenius convention, nontrivial modulo the maximal ideal.

For clarity, use the $`\Sigma`$-imprimitive definition in Wan §2.4 with global cohomology unramified outside $`\Sigma`$. All ramification of the representation is included. Outside $`\Sigma`$, classes restricting trivially to inertia are inflated from that global quotient because the coefficients are unramified there. At $`v\mid\ell`$, the ordinary local condition on $`M`$ is the kernel of restriction to $`H^1(I_v,M^-)`$. It is also the kernel of the map to $`H^1(K_v,M^-)`$. Indeed Frobenius minus one is a unit on the rank-one quotient before tensoring, by reduction modulo the maximal ideal of $`R`$. It is invertible also on inertia invariants, so the unramified subgroup is zero. The same applies after specialization.

We record a control argument including a possible coefficient extension. For a finite presentation $`R^b\to R^c\to\mathcal O\to0`$, applying $`\operatorname{Hom}_R(-,M)`$ gives the kernel description
```math
M_\phi=\operatorname{Hom}_R(\mathcal O,M)
                        =\ker(M^c\to M^b).
```
For global cohomology the natural map
```math
H^1(K_\Sigma/K,M_\phi)\longrightarrow
         \operatorname{Hom}_R(\mathcal O,H^1(K_\Sigma/K,M))            \tag{4}
```
is an isomorphism. Indeed split the map $`M^c\to M^b`$ at its image. Both the image and cokernel have zero global invariants, since every finite constituent on reduction is the absolutely irreducible nontrivial residual representation. To see this for an arbitrary element in a subquotient, lift it to a tuple annihilated by some power of the maximal ideal. The submodule of all such tuples has finite length and a filtration by the residual representation. The two degree-one exact sequences therefore identify the kernel on cohomology with cohomology of the kernel. The same argument applies locally to $`M^-`$ at $`v\mid\ell`$ by the nontrivial residual unramified character. Taking kernels of the global-to-local maps gives the corresponding isomorphism on ordinary Selmer groups. Here $`M_\phi`$ uses $`\mathcal O^\vee`$, isomorphic to $`\operatorname{Frac}(\mathcal O)/\mathcal O`$ as an $`\mathcal O`$-module by the inverse different.

At this specialization the ordinary condition is the Kummer condition. For example, over the unramified local field the étale quotient has no invariants on $`\ell`$-torsion by §1. The connected formal subgroup supplies the full completed point lattice. Its Kummer sequence on the valuation ring gives precisely the cohomology of the connected torsion subgroup on this finite condition. More explicitly, after unramified splitting of the height-one connected part it is the multiplicative Kummer condition. The extra valuation quotient in field cohomology has no invariants after twisting back, by the same unit-root test. Equivalently the image of $`H^1(K_v,B[\ell^\infty]^+)`$ is divisible of corank $`[K_v:\mathbb Q_\ell]`$ by local duality, the local Euler formula and the absence of invariants of the residual étale quotient. The formal Kummer image lies inside it and has this full corank. At the removed places away from $`\ell`$, the local $`H^1(K_w,B[\ell^\infty])`$ is zero. The Kummer subgroup there is zero by divisibility of the tensor factor, and the rest is dual to the completed point group, zero by the Euler and component unit tests of §1.

Dualizing (4) with local conditions, we thus obtain
```math
\operatorname{length}_{\mathcal O}(X_K^\Sigma\otimes_{R,\phi}\mathcal O)
     = e(\mathcal O/\mathbb Z_\ell)\,
        \ell_{\mathbb Z_\ell}\operatorname{Sel}_{\ell^\infty}(B/K),
```
whenever the group on the right is finite. This proof needs neither flat specialization nor an assumption excluding submodules supported in codimension two.

For finiteness, decompose the Selmer group under $`\operatorname{Gal}(K/F)`$ by the four quadratic characters. Their idempotents are integral at $`\ell`$ and ordinary restriction and corestriction identify the pieces with the Selmer groups of $`E^{(d)}/F`$, $`d\in S_K`$. This can also be done place by place since the local degrees divide four. For each $`d`$, (3) and its table show nonvanishing at every character. The rational rank-zero input gives the base contribution, zero at both primes by the first column, the period scaling and component and torsion units. Indeed the discriminants are prime to $`19040\ell`$. At a negative twist the connected real period scales from the imaginary length, and any power of two in changing the real-period convention is a unit. The two odd-order nontrivial orbits are bounded as in [`tame-norm-example.md`](tame-norm-example.md) §3 by $`v_\ell(x_d^2y_d^2)`$. Here the curve is good at $`\ell`$, its twist at the character of conductor 19 is unramified at $`\ell`$, and the full-image criterion holds for each quadratic twist by the same commutator argument. Hence the Selmer group is finite, and only $`d=4937`$ can contribute. It contributes at most two.

Finally Fitting ideals commute with this base change. By (2) and (3) with (H), the specialized Fitting ideal is contained in $`\ell^2\mathcal O`$. The length on the right of the preceding display is therefore at least $`2e(\mathcal O/\mathbb Z_\ell)`$. This proves (1) under the stated inputs, and gives equality. Together with the elementary divisors at three, the two-descent and the character exclusions, this yields the proposed degree-nine order in [`tame-norm-example.md`](tame-norm-example.md).
