# Genus characters and a height matrix over an unramified extension

Proof attempt, December 19, 2026. In rank two there is a common Eisenstein integral for the original curve and its unramified quadratic twist. An elementary abelian extension of the same construction gives a matrix identity whose unknown part has rank at most one. The low-rank inputs do not determine its last eigenvalue. Sections 1–5 give the calculation for an imaginary quadratic base. Section 6 compares two families of $`p`$-adic deformations. Sections 7–8 extend the bounded-denominator test (5) to every rank $`r\ge2`$ and every conductor.

Use the twist-density, low-rank formula, rank, finiteness, isogeny and restriction-of-scalars inputs of

[`relative.md`](relative.md)

and the analytic conventions of

[`comparison.md`](comparison.md)

Sections 5 and 8–15 additionally use the supplied elliptic Riemann hypothesis. Sections 9–15 investigate common spectral profiles. A maximum principle fails for arbitrary compact perturbations at a fixed set of twists. Sections 14–15 prove rigidity under support or regularity bounds as the conductor grows. Section 6 uses the conditional marked cochain calculation of

[`mixed.md`](mixed.md)

No claim of formal verification is made.

## 1. A class group quotient

Let $`E/\mathbb Q`$ have rank two and nonsquare conductor $`N`$, with newform $`f=\sum_{n>0}a_n e^{2\pi inz}`$. Fix an even number $`k\ge2`$ of independent, pairwise coprime odd fundamental discriminants $`D_i`$ prime to $`6N`$. Choose one positive with $`\chi_{D_i}(-N)=-1`$, the others negative and split at all primes of $`N`$. The positive one can be inert at a single prime occurring to odd exponent in $`N`$ and split at the others. As in §1 of the relative note, arrange by successive choices that every nonempty subset twist $`E_S=E^{(D_S)}`$, $`D_S=\prod_{i\in S}D_i`$, has rank one for odd $`|S|`$ and rank zero for even $`|S|`$. Define
```math
D=\prod_iD_i=-M,\qquad F=\mathbb Q(\sqrt D),\qquad
 L=\mathbb Q(\sqrt{D_1},\ldots,\sqrt{D_k}),\qquad
 G=\operatorname{Gal}(L/F)=\{(\varepsilon_i):\prod_i\varepsilon_i=1\}.
```
The extension $`L/F`$ is unramified. At a ramified rational prime inertia over $`\mathbb Q`$ has order two acting in just one coordinate and maps injectively to $`\operatorname{Gal}(F/\mathbb Q)`$. At the other finite primes there is no inertia. All places over $`N`$ split completely in $`L/F`$ because at most one coordinate is nontrivial in rational Frobenius. Write $`h=|G|=2^{k-1}`$ and $`\kappa=(-1,\ldots,-1)\in G`$.

The Artin map from the ideal class group of $`F`$ onto $`G`$ gives genus characters $`\psi_S`$ indexed by subsets $`S`$ modulo complement. Write $`\chi_S=\chi_{D_S}`$, with the trivial character for the empty subset. The elliptic curve $`V_S=E_F^{\psi_S}`$ is $`F`$-isomorphic to $`(E_S)_F`$. Hence
```math
L(V_S/F,s)=L(E_S,s)L(E_{S^c},s).
```
Its rank $`d_S`$ is two for the trivial character and every odd subset, zero for every nontrivial even subset. Its root number is always positive. Its BSD discrepancy is one except possibly at the trivial character, where the discrepancy equals that of $`E/\mathbb Q`$. This follows from the two rational factors by the isogeny compatibility, including the full regulators. Denote the common product of the period and all finite component factors over $`F`$ by $`V_{\rm loc}`$. Equality of the finite factors follows from splitting at all bad places. For the periods the twist is unramified at finite places and trivial at infinity. The scaling of the differential under the twisting isomorphism cancels by the product formula as in §6 of the relative note.

## 2. A single integral against ordinary genus theta series

For $`g\in G`$ put
```math
\Theta_g(z)=\frac{\#\{C\in\mathrm{Cl}(F):\operatorname{Art}(C)=g\}}
                     {|\mathcal O_F^\times|}
        +\sum_{\substack{\mathfrak a\subset\mathcal O_F,\ \mathfrak a\ne0\\
                         \operatorname{Art}(\mathfrak a)=g}}
                         e^{2\pi i \mathrm N\mathfrak a\,z}.
```
Here $`\mathrm N`$ denotes the absolute norm. These are holomorphic forms of weight one, level $`M`$ and character $`\chi_D`$ by the binary theta transformation law. Indeed for a representative ideal $`\mathfrak b`$ in the inverse of a given ideal class, sum the theta series of $`x\mapsto \mathrm N(x)/\mathrm N\mathfrak b`$ on $`\mathfrak b`$ and divide by the number of units. The nonzero terms count exactly the ideals $`(x)/\mathfrak b`$ in the given class. The norm form has discriminant $`D`$.

Use unnormalized Fourier transform $`\widehat T(\psi)=\sum_g T(g)\psi(g)`$ and convolution $`(T*U)(g)=\sum_xT(x)U(x^{-1}g)`$. All characters are real. The positive coefficients of $`\widehat\Theta(\psi_S)`$ are $`(\chi_S*\chi_{S^c})(n)`$, where this one convolution is Dirichlet convolution. Indeed induction to $`\mathbb Q`$ of $`\psi_S`$ is $`\chi_S\oplus\chi_{S^c}`$, since $`\psi_S`$ is the restriction of $`\chi_S`$ and its two extensions differ by $`\chi_D`$. This gives the identity at the ramified primes as well.

With $`y=\Im z`$, set
```math
H(z,u)=\frac{\sqrt M}{4\pi}(M/\pi)^u\Gamma(1+u)
       \sum_{\substack{(c,d)\ne(0,0)\\M\mid c}}
           \frac{\chi_D(d)y^u}{(cz+d)|cz+d|^{2u}},
```
using continuation from absolute convergence. Define the following vector of integrals and its Taylor coefficients at zero,
```math
I(u)(g)=\int_{\Gamma_0(NM)\backslash\mathbb H}
       H(Nz,u)\Theta_g(z)\overline{f(z)}\,dx\,dy,\qquad I_j=[u^j]I(u).
```
Then
```math
\boxed{\displaystyle
 \widehat I(u)(\psi_S)=
   \frac{\Lambda(E_S,1+u)\Lambda(E_{S^c},1+u)}{2N\sqrt M}
   =U(u)L(V_S/F,1+u),}
 \qquad
 U(u)=\frac{\sqrt M}{8\pi^2}
       \left(\frac{NM}{4\pi^2}\right)^u\Gamma(1+u)^2 .              \tag{1}
```
Here $`\Lambda(E_S,s)=(\sqrt N |D_S|/(2\pi))^s\Gamma(s)L(E_S,s)`$.

For a direct check, remove the common divisors in the first Eisenstein series and apply the level correction in §1 of the comparison note. The lower-level terms vanish by tracing the newform at $`N`$ because the second factor already has level $`M`$. Thus for $`\Re u`$ large unfolding gives
```math
U(u)L^{(N)}(1+2u,\chi_D)
       \sum_{n\ge1}\frac{a_n(\chi_S*\chi_{S^c})(n)}{n^{1+u}}.
```
The scalar comes from $`N^u`$ in the level correction and the integral $`\Gamma(1+u)/(4\pi n)^{1+u}`$. At a good prime with $`X=p^{-1-u}`$, the generating function has numerator $`1-p\chi_D(p)X^2`$ and denominator the two inverse Euler polynomials evaluated on $`\chi_S(p)X,\chi_{S^c}(p)X`$. This follows by multiplying the degree-two Hecke recurrence by the finite geometric sum for the second coefficient. If one character is ramified, its argument is zero. At a bad prime the coefficients $`a_{p^j}`$ are geometric and the numerator is 1. Cancellation proves (1), then analytic continuation proves it near zero. This computation needs only the positive Fourier modes of the holomorphic theta factor.

For $`k=2`$, the two theta forms are the sum and difference of the two genus series. In the notation $`A,B`$ of the relative note we obtain the exact ratio
```math
\frac{\widehat I_2(1)}{\widehat I_2(\psi)}
               =\frac{L''(A/F,1)}{L''(B/F,1)} .                   \tag{2}
```
Both use the same $`H_2(Nz)=[u^2]H(Nz,u)`$. This does not represent the holomorphic part of an Eisenstein derivative by ideal-class weights. The derivative remains on the other factor in the pairing.

## 3. The nullspace of the central convolution

Write $`\delta_g`$ for unit mass at $`g`$, $`e`$ for the identity of $`G`$, and $`\mathbf 1`$ for the constant function. The exact projector onto the kernel of convolution by $`I_0`$ is convolution by
```math
\Pi=\frac{\mathbf 1}{h}+\frac{\delta_e-\delta_\kappa}{2}.
```
In fact $`\widehat\Pi(\psi_S)=\mathbf1_{d_S=2}`$ since $`\psi_S(\kappa)=(-1)^{|S|}`$, and the nonzero central values in (1) are exactly the complementary characters. All odd coefficients $`I_{2j+1}`$ vanish by the functional equations. The second coefficient on the kernel has eigenvalues
```math
\widehat I_2(\psi_S)=U(0)\,C_{V_S/F},\qquad d_S=2,
```
with $`C_{V_S/F}`$ the uncompleted leading Taylor coefficient. For $`k>2`$ the projection is essential, since at the other characters $`I_2`$ refers to higher Taylor coefficients of nonvanishing functions.

## 4. A polarized height matrix

For each rank-two character choose an **actual full free basis** of $`V_S(F)`$ modulo torsion, and write its two images under the twisting isomorphism in $`E(L)`$ as $`P_{S,1},P_{S,2}`$. Put $`X_i=\sum_{d_S=2}P_{S,i}`$, using one representative per character. On $`E(L)`$ take the absolute bilinear height $`B_{\rm abs}`$ of the October convention. Distinct character components are orthogonal by Galois invariance. The absolute height of the transported basis is the original absolute height because the isomorphism preserves the principal polarization. The relative pairing over $`F`$ is twice that absolute pairing. Hence the matrix
```math
b_{ij}(g)=\frac2h B_{\rm abs}(X_i,gX_j),\qquad
        R_*=b_{11}*b_{22}-b_{12}*b_{21}
```
has $`\widehat b_{ij}(\psi_S)=2B_{\rm abs}(P_{S,i},P_{S,j})`$ on the rank-two components and zero elsewhere. Consequently
```math
\widehat {R_*}(\psi_S)
     =\mathbf1_{d_S=2}\operatorname{Reg}_{V_S/F}.
```
There is no assumption that the union of these bases is saturated over $`L`$. Saturation is needed separately in each $`V_S(F)`$, and is built into the choice. Put
```math
\widehat S_{\rm ar}(\psi_S)
       =\frac{\#\mathrm{Ш}(V_S/F)}{|V_S(F)_{\rm tors}|^2},
 \qquad
 A_{\rm ar}= S_{\rm ar}*(\delta_e-\Pi+R_*).
```
The term $`\delta_e-\Pi`$ supplies the regulator 1 at rank zero. The exact identity furnished by all the low-rank inputs is
```math
\boxed{\displaystyle
      \Pi*I_2-U(0)V_{\rm loc}\,\Pi*A_{\rm ar}
       =\frac{U(0)}h
        \bigl(C_{E/F}-V_{\rm loc}\widehat A_{\rm ar}(1)\bigr)\mathbf1 .} \tag{3}
```
Indeed all nontrivial Fourier components agree. In particular the two sides compared on the left have identical differences between every pair of genera. As convolution operators their difference has rank at most one. An independent equality at a single genus would suffice. Translating or taking differences of the equality at two genera cannot establish the constant.

## 5. A generating function and a test at a nonidentity genus

For each $`\psi_S`$ take the multiset of positive ordinates of the noncentral zeros of the two completed rational factors. Define a convolution-valued entire function by
```math
\widehat{\mathcal D}(u)(\psi_S)
             =\prod_{\gamma>0}\left(1+\frac{u^2}{\gamma^2}\right).
```
The paired product follows from the order-one Hadamard factorization, functional equation and the assumed Riemann hypothesis. The central monomial has already been removed. No leading coefficient is used in this definition. It has constant term 1 at every character. Define
```math
K(u)=\frac{U(0)V_{\rm loc}}{U(u)}
         A_{\rm ar}*(\delta_e-\Pi+u^2\Pi)*\mathcal D(u).
```
For $`u>1/2`$ put
```math
W(u)(g)=L^{(N)}(1+2u,\chi_D)
    \sum_{\operatorname{Art}(\mathfrak a)=g}
          \frac{a_{\mathrm N\mathfrak a}}{(\mathrm N\mathfrak a)^{1+u}},
```
where the sum is over nonzero integral ideals. By (1), $`\widehat W(u)(\psi_S)=L(V_S/F,1+u)`$. The paired product and the low-rank formulas therefore give the exact identity
```math
K(u)-W(u)=
      \frac{\delta(E/\mathbb Q)^{-1}-1}{h}
                   L(E/F,1+u)\mathbf1,                            \tag{4}
```
where $`\delta`$ denotes the BSD discrepancy. For any $`g\ne e`$, no ideal of norm one contributes to $`W(u)(g)`$, so that entry tends to zero exponentially as $`u\to+\infty`$. The remaining $`L`$-function in (4) tends to 1. Thus for any one fixed nonidentity genus,
```math
\delta(E/\mathbb Q)=1
            \quad\Longleftrightarrow\quad
       \lim_{u\to+\infty}K(u)(g)=0.
```
This test uses the polarized height matrix, the arithmetic finite groups and the noncentral zero products. Its unknown equality is the absence of a constant term at a nonidentity genus. The right side has not been proved independently. Replacing $`K`$ by $`W`$ at that genus would assume precisely the missing comparison.

**A bounded-denominator version at one fixed prime.** Fix a good prime $`\ell\ge5`$ and require it to split for every $`D_i`$, possible in the initial positive-density progressions. Vary even $`k`$ without bound. By (4), $`K(u)`$ has an absolutely convergent Dirichlet series in $`n^{-1-u}`$ for $`u>1/2`$. Let $`b_k`$ be its coefficient at $`n=\ell^2`$ and any nonidentity genus. The entire $`\ell`$-power contribution to $`W`$ is supported on the identity, including the scalar correction $`L^{(N)}(1+2u,\chi_D)`$. The two rational factors of $`L(E/F,1+u)`$ have the same good Euler polynomial at $`\ell`$. Thus
```math
b_k=(3a_\ell^2-2\ell)
                     \frac{\delta(E/\mathbb Q)^{-1}-1}{2^{k-1}}.  \tag{5}
```
The first factor is odd for odd $`a_\ell`$, and has 2-adic valuation one otherwise. Consequently it would suffice to prove rationality of just these coefficients and a bound on the powers of two in their reduced denominators along any unbounded subsequence of $`k`$. Even a bound $`k-\epsilon(k)`$ on the denominator exponents with $`\epsilon(k)\to\infty`$ suffices. Indeed one nonzero rational coefficient would force $`\delta(E/\mathbb Q)^{-1}-1`$ to be a fixed nonzero rational, making the denominator exponent $`k+O(1)`$. The integral structure of the finite group alone cannot give the required saving, since Fourier inversion itself divides by $`2^{k-1}`$.

## 6. The $`p`$-adic orders in the relative problem

Return to §6 of the relative note, now in arbitrary rank $`r\ge2`$, with $`a=r\bmod 2`$. Use its imaginary $`F`$, its two products $`A,B`$ of rank $`r+a`$, and an odd $`p`$ split in $`F`$. One can impose splitting in the rational auxiliary fields as well by taking $`p`$ outside the fixed support. In this section count determinant orders **for the minimal complexes with Kummer conditions at both $`p`$-places**, with non-$`p`$ local complexes contractible at the rational origin. These are arithmetic orders. No $`p`$-adic analytic leading term formula is assumed.

Assume the marked tame tests and finite-model hypotheses of the mixed note. Choose the multiquadratic splitting field to avoid the CM field if applicable. The following use of those tests needs only characteristic-zero arithmetic cochains. At a nonsplit bad place the new anticyclotomic logarithm is unramified and zero, since the prime ideal is fixed by conjugation. The rational local complex is acyclic by the vanishing of local Tate invariants and duality. Thus inert bad places give zero in the cup calculation. No split Heegner parametrization or theta-unit theorem over this $`F`$ is invoked.

**Anticyclotomic directions.** For a single factor write $`M^\pm`$ for its sign spaces on points over $`F`$. Take fresh tame directions trivial at the fixed support. At the two $`p`$-places the unchanged local lines are Kummer complements. Conjugate duality as in the mixed calculation gives a skew minimal differential. Its linear block vanishes on equal-sign arguments by conjugating the obstruction pairing. On $`A`$ the only positive-rank factor has dimensions $`(r,a)`$, and all other factors have zero-dimensional central point space. The linear rank is at most $`2a`$. The least possible determinant order is therefore at least $`2(r+a)-2a=2r`$.

It is attained. For $`a=1`$ the first-order commutators give a nonzero cross block, of rank two. For $`a=0`$ start with an arbitrary nonzero fresh direction. In either case the kernel of the first form is an even-dimensional subspace of the plus space. The mixed commutator pairing restricts to twice an arbitrary alternating form on this kernel. The radical argument of §5 of the mixed note gives a nonsingular second block. The only change to that proof is that both local $`p`$-lines are Kummer, so the scalar primitive uses Kummer orthogonality and the local logarithm of each new direction vanishes there.

On $`B`$ every positive-rank factor instead has dimensions $`(1,1)`$. Each has a nonsingular first form on some slice. Take all the finite lists together, and avoid the zeros of the product of the finitely many leading polynomials. Repeated factors contribute their multiplicities. The minimal orders on the two sides are
```math
\operatorname{ord}_{\min} A=2r,\qquad
                \operatorname{ord}_{\min} B=r+a .
```
The first orders already differ in rank two. Passing to strict at one $`p`$-place and full at the other does not remove this difference by giving two nonzero determinants. Each positive-rank factor has even point rank and a strict kernel of odd dimension at zero. Its alternating minimal differential then has identically zero determinant on the anticyclotomic slice.

**A common cyclotomic-type tangent.** Instead use tame characters of $`\mathbb Q`$ and restrict them to $`F`$. In ordinary, unconjugated duality the linear Bockstein on a rational factor is symmetric. More explicitly, let $`V=V_p E`$; split all the rational twists over the common multiquadratic field $`L'`$. The rational free bases of the distinct twists become independent over $`L'`$ by their different sign characters. On the kernel of the Tate action over $`L'`$ their Kummer evaluations span the full direct sum of copies of $`V`$. This uses restriction and corestriction, the central scalar argument and absolute simplicity over $`L'`$, just as in §3 of the mixed note.

In a test over $`\mathbb Q`$ choose the auxiliary Frobenius to split $`L'`$, with determinant-one Tate limit and without eigenvalue 1. Require zero logarithm at all fixed places. Its change by a commutator of two elements in the joint kernel preserves the radical, splitting and Tate data. The change in the obstruction form is
```math
-e(x(\alpha),y(\beta))+e(x(\beta),y(\alpha)).
```
There is just one place, with no conjugate subtraction. The finite local cup terms vanish because the logarithm is zero there and the local lines are Kummer. The evaluation span gives arbitrary symmetric forms on all distinct rational factors simultaneously by taking linear combinations, since individual pairs of slots can be selected in that span. Diagonal entries have the nonzero factor 2. Clear one common denominator to get an integral direction giving the same nonzero scalar $`c`$ times the identity on every full rational point basis. All the repeated copies then have the same matrix as their original factor.

Over $`F`$, the Bockstein has zero cross-sign blocks by conjugation invariance. On each rational block restriction of both arguments multiplies the invariant by two, by corestriction. The plus and minus rational bases together form a full basis after tensoring with $`\mathbb Z_p`$, since their index is a power of two. Hence in these bases with ordinary dual targets the leading matrices on both products are $`2c\,\mathrm{Id}_{r+a}`$, and both determinant orders are $`r+a`$. This is a simultaneous choice of tangents, with no assertion that any single auxiliary prime already works. The arithmetic linear terms can therefore be matched. It remains to relate their normalized period coordinates to the same real coefficient on the two sides.

## 7. A real quadratic base for arbitrary conductor

Take all $`D_i<0`$ with $`k`$ even, split at $`6N`$ and at the chosen good prime $`\ell`$. This is possible even when $`N`$ is square. Now $`D=M>0`$ and $`F`$ is real quadratic. The extension $`L/F`$ is still unramified at finite places and split above the conductor. Use the narrow class group for its Artin map. Complex conjugation gives $`\kappa`$ at each real place. The characters and induction formulas are unchanged. We give an explicit integral for this case so the class group calculation does not depend on an odd weight-one character.

Fix $`S`$ modulo complement with $`S^c\ne\varnothing`$, put $`\alpha=\chi_S,\ \beta=\chi_{S^c}`$, and $`q=|D_{S^c}|`$. The product character is even and $`\alpha,\beta`$ have the same parity. For $`\Re w>1`$ form
```math
T_{\alpha,\beta}(z,w)
       =\frac{q}{4\tau(\beta)}
         \sum_{(m,n)\ne(0,0)}\alpha(m)\beta(n)
                   \frac{y^w}{|qmz+n|^{2w}},
```
where $`\tau(\beta)`$ is the Gauss sum with positive exponential. The trivial character takes value one also at zero. The change of row under $`\Gamma_0(M)`$ preserves the lattice of pairs, multiplying the summand character by $`\chi_D(d)`$ for lower-right matrix entry $`d`$. Thus this is a weight-zero Eisenstein series.

Take $`\widehat\Theta(\psi_S)=T_{\alpha,\beta}(z,1/2)`$ by continuation. Its positive Fourier terms are
```math
\sqrt y\sum_{n>0}(\alpha*\beta)(n)K_0(2\pi n y)e^{2\pi inx}.
```
The negative terms use the same coefficients multiplied by $`\beta(-1)`$. For the calculation combine the two signs of $`m`$, then apply Poisson summation in $`n`$ separately on residue classes modulo $`q`$. The positive frequency $`j`$ of that summation contributes $`\tau(\beta)\beta(j)/q`$ times the transform at $`j/q`$, with $`x`$-frequency $`jm`$. At $`w=1/2`$ the transform of $`y^{1/2}((qmy)^2+t^2)^{-1/2}`$ is $`2\sqrt y K_0(2\pi|j|my)`$ at this nonzero frequency. The zero frequency is absent since $`\beta`$ is nontrivial. The $`m=0`$ term is $`q\alpha(0)y^w L(2w,\beta)/(2\tau(\beta))`$, regular at $`1/2`$. The nonconstant Bessel series converges locally uniformly near this parameter by exponential decay, giving the asserted continuation. At the other cusps the usual Eisenstein continuation has polynomial and logarithmic growth. The formula is independent of the allowed representative of the subset pair. Inverting the finite Fourier transform gives the usual ideal norm counts in the positive modes of $`\Theta_g`$, with the negative modes coming from genus $`\kappa g`$.

In the definition of $`I(u)`$ replace $`H(Nz,u)`$ by
```math
\frac{\sqrt{NM}}{2\pi^{3/2}}\left(\frac M\pi\right)^u
       \Gamma(3/2+u) A_2(Nz,u-1/2),\qquad
 A_2(z,t)=\frac12\sum_{\substack{(c,d)\ne(0,0)\\M\mid c}}
       \frac{\chi_D(d)y^t}{(cz+d)^2|cz+d|^{2t}}.
```
The weight-two series continues at $`t=-1/2`$ by applying $`2i\partial_z/(t+1)`$ to the weight-zero all-pairs series with exponent $`t+1`$, the case $`\alpha=1,\beta=\chi_D`$ above with the constant prefactor adjusted. The level correction works as in §2 with exponent $`2+2t`$ for the common divisor and $`N^t`$ from dilation. Upon unfolding the required integral is
```math
\int_0^\infty y^u K_0(2\pi ny)e^{-2\pi ny}\,dy
       =\frac{\sqrt\pi\,\Gamma(1+u)^2}
                    {(4\pi n)^{1+u}\Gamma(3/2+u)} .
```
For example insert $`K_0(x)=\int_0^\infty e^{-x\cosh t}\,dt`$ and use $`1+\cosh t=2\cosh^2(t/2)`$. Multiplication by the prefactor and $`N^{u-1/2}`$ gives exactly $`U(u)n^{-1-u}`$. The finite factor $`L^{(N)}(1+2u,\chi_D)`$ cancels as before. Thus (1) holds without any change to $`U`$.

The local period product may now depend on the character. Put $`V_{\rm loc}(\psi_S)`$ equal to the actual period and component product of $`V_S/F`$. Its ratio to the trivial value is 1 on even $`S`$ and $`(\Omega^-/\Omega^+)^2`$ on odd $`S`$, with the periods of the relative note. Indeed all finite twists are unramified, so the finite scaling of the differential cancels the absolute norms of the twisting generator at infinity. The real subgroup switches to the anti-real subgroup at both real places exactly for negative $`D_S`$. In the convolution calculation simply multiply $`\widehat S_{\rm ar}(\psi_S)`$ by the corresponding $`V_{\rm loc}(\psi_S)`$ and omit the external common factor $`V_{\rm loc}`$.

## 8. The same test in arbitrary rank

Let $`r\ge2,\ a=r\bmod2,\ \eta=(-1)^r,\ d=r+a`$. The construction over a real quadratic base in §7 is available without any conductor restriction. Alternatively use §2 under its conductor and sign hypotheses. In either case choose the proper nonempty rational twists to have their smallest ranks by the density argument. Then
```math
d_\varnothing=d,\qquad
           d_S=1-\eta(-1)^{|S|}\quad(S\ne\varnothing\text{ modulo complement}).
```
For the trivial component the rational factors are $`E`$ and the full twist of rank $`a`$. Every other component is covered by the low-rank formula for both rational factors. Define three mutually orthogonal convolution idempotents
```math
P_*=\mathbf1/h,\qquad
        P_2=(\delta_e-\eta\delta_\kappa)/2-aP_*,
        \qquad P_0=\delta_e-P_2-P_* .
```
Their Fourier supports are the trivial character, the other rank-two characters and the rank-zero characters, respectively. When $`d=2`$ keep the two rank-two projectors separate.

Take $`d`$ point columns as in §4, using a full basis on each character component and zero for missing basis entries. Form the same $`d\times d`$ matrix $`b`$ of polarized height correlations. Add to its $`j`$-th diagonal entry the projector with Fourier values $`\mathbf1_{d_S<j}`$. Denote the resulting matrix by $`b'`$. Each Fourier matrix is now the full regulator pairing with an identity matrix on its missing coordinates. Thus
```math
A' = S'_{\rm ar} *\det_*(b'),\qquad
  \widehat S'_{\rm ar}(\psi_S)
       =V_{\rm loc}(\psi_S)\frac{\#\mathrm{Ш}(V_S/F)}{|V_S(F)_{\rm tors}|^2}
```
has exactly the predicted leading coefficients in every component, where the determinant uses convolution multiplication. In particular
```math
P_0*I_0 + P_2*I_2 + P_* * I_d - U(0) A'
             = U(0)\bigl(C_{E/F}-\widehat A'(1)\bigr)P_* .
```
Replace the kernel $`K(u)`$ in §5 by
```math
K(u)=\frac{U(0)}{U(u)}
          A' * (P_0+u^2P_2+u^d P_*) *\mathcal D(u) .
```
Formula (4) follows without change by taking the finite Fourier transform. In particular the fixed-prime coefficient in (5) and the sufficient denominator bound there hold **in all ranks $`r\ge2`$ and for every conductor**. The test is an implication. No rationality or denominator estimate for these coefficients is known from the preceding arguments.

## 9. Realizing a finite Euler product with common profiles

Use the conditional section-count formulas of §§4–6 of

[`modes.md`](modes.md)

Section 9 there gives a common real profile for the first power of the completed-function ratio at two positive shifts. Here we vary the profile to retain selected Euler coefficients. For each subset $`T`$ use the signed ordinates $`\gamma`$ of $`E_T`$, repeated with their multiplicities, including the center. Write
```math
{\cal T}_T(v)=\sum_\gamma\widehat v(\gamma),\qquad
 \widehat v(u)=\int_{\mathbb R}v(t)e^{iut}\,dt .
```
For a common even nonnegative target $`q(u)`$ of rapid decay, put
```math
P_{T,b}=\sum_\gamma q(\gamma)^b,\qquad
 {\cal V}_T=\prod_\gamma(1+q(\gamma)).
```
In the real prescription use $`q/n`$ on each forward edge and effective widths $`1+P_{T,1}/n`$. Then $`{\cal V}_T`$ is the limit as $`n`$ increases. The rank at fixed $`n`$, after the profile limits, is the sum of $`e_b`$ with weights $`(n)_b/n^b`$ for $`0\le b\le n`$, with $`(n)_b`$ the falling factorial. In particular it depends only on $`P_{T,1},\ldots,P_{T,n}`$.

Fix any integer $`m\ge1`$, any finite set of primes $`{\cal P}`$ and any $`J\ge1`$. Write $`A_T(p^j)`$ for the sum of the $`j`$-th powers of the local parameters of $`E_T`$, using the actual Euler polynomial also at bad primes. **There is one family of targets, depending real analytically on the real variables $`x_p`$ near zero, for which $`q(0)`$ and all $`P_{T,b}`$ through $`b=m`$ stay fixed, and**
```math
\frac{{\cal V}_T(x)}{{\cal V}_T(0)}
   =\exp\left(\sum_{p\in{\cal P}}\sum_{j=1}^J
                      A_T(p^j)\frac{x_p^j}{j}\right) .              \tag{6}
```
Fixed here means independent of $`x`$. The widths can depend on $`T`$. Neither the size of the neighborhood nor the profile parameters are required to be uniform in $`k,m,J`$.

For smooth even compactly supported $`v`$ vanishing near zero the explicit formula in this normalization is
```math
{\cal T}_T(v)=\mathfrak a(v)-
       2\sum_{p,j\ge1}\frac{\log p}{p^j}A_T(p^j)v(j\log p),
 \qquad
 \mathfrak a(v)=-2\int_0^\infty\frac{v(t)}{e^t-1}\,dt .             \tag{7}
```
Indeed integrate the logarithmic derivative of the completion against $`\int v(t)e^{(z-1)t}dt`$, shifting between reflected lines of absolute convergence and using the functional equation. The test decays rapidly in vertical strips, so the usual horizontal segments avoiding zeros tend to zero. The two sides give equal contributions. The conductor term vanishes since $`v(0)=0`$. For the gamma term move back to $`\Re z=1`$ and apply Fourier inversion to
$`\Gamma'/\Gamma(1+iu)=-\gamma_{\rm Euler}+\int_0^\infty(1-e^{-iut})/(e^t-1)\,dt`$.

Retain the good split prime $`\ell`$ of (5). For each $`\sigma\in\operatorname{Gal}(L/\mathbb Q)=\{\pm1\}^k`$ choose a distinct good prime $`p_\sigma`$ outside $`{\cal P}`$ and $`D\ell`$ with Frobenius $`\sigma`$ and $`a_{p_\sigma}(E)\ne0`$. Indeed $`L\cap\mathbb Q(E[\ell])=\mathbb Q`$. Any nontrivial intersection would contain a quadratic subfield of $`L`$, ramified at a prime outside $`N\ell`$ where the torsion field is unramified by good reduction. Apply Chebotarev with the identity in the torsion factor, giving trace $`2\bmod\ell`$. In particular the matrix
```math
\big(a_{p_\sigma}(E_T)\big)_{T,\sigma}
       =\left(a_{p_\sigma}(E)\prod_{i\in T}\sigma_i\right)_{T,\sigma}
```
is invertible by character orthogonality.

Choose $`\epsilon>0`$ so small that the intervals of radius $`(2m+3)\epsilon`$ about the selected $`j\log p`$ and $`\log p_\sigma`$ are disjoint, avoid zero and contain no other prime-power logarithms. Take $`\rho=f*\widetilde f`$ for a smooth nonnegative real bump $`f`$, positive on $`(-\epsilon/2,\epsilon/2)`$, zero outside it, of $`L^2`$ norm one, with $`\widetilde f(t)=f(-t)`$. In §§9–10 this star on functions of a real variable denotes ordinary convolution. Thus $`\rho(0)=1`$, $`\widehat\rho=|\widehat f|^2`$, and $`\rho`$ is positive precisely on $`(-\epsilon,\epsilon)`$. Set $`B_s(t)=\rho(t-s)+\rho(t+s)`$.

For each center $`s`$ used below, correct $`B_s`$ by adding a linear combination of $`m+2`$ fixed $`B_c`$ with
```math
(m+1)\epsilon<c<\log2-(m+1)\epsilon .
```
Shrink $`\epsilon`$ first to make this interval nonempty. Choose the combination so the corrected pulse $`C_s`$ satisfies
```math
\widehat C_s(0)=0,\qquad
 \mathfrak a(\rho^{*b}*C_s)=0 \quad(0\le b\le m),                \tag{8}
```
where convolution power zero is the point mass at zero. To prove solvability let $`M_n=\int\rho(t)e^{nt}dt`$. The first functional on $`B_c`$ is constant and nonzero. The others are
```math
-2\sum_{n\ge1}e^{-nc}M_n^{b+1}.
```
These functions of $`c`$ are linearly independent together with the constant. A relation of power series in $`e^{-c}`$ would give a polynomial vanishing at every $`M_n`$, which are strictly increasing by evenness and positivity. Thus one can select $`m+2`$ centers with invertible evaluation matrix. The corrections affect no prime-power samples even after convolution with $`\rho^{*b}`$ for $`b\le m`$.

For $`1\le j\le m`$ set
```math
v_{\sigma,j}=C_{\log p_\sigma+(j+1/2)\epsilon},\qquad
 H_{(T,b),(\sigma,j)}={\cal T}_T(\rho^{*b}*v_{\sigma,j}).
```
All the convolutions for $`0\le b\le m`$ vanish near zero, so (7) and (8) apply. We have $`H=0`$ in blocks $`b<j`$, including $`b=0`$. At $`b=j`$ the entries are
```math
-2\rho^{*(j+1)}((j+1/2)\epsilon)
             \frac{\log p_\sigma}{p_\sigma}a_{p_\sigma}(E_T).
```
Every diagonal block is invertible since the convolution is positive in the interior of its support. Thus $`H`$ restricted to $`1\le b\le m`$ is invertible.

With $`A>0`$ small define
```math
\varphi_{x,y}= A\rho
       -\sum_{p\in{\cal P}}\sum_{j=1}^J
           \frac{(p x_p)^j}{2j\log p}\, C_{j\log p}
       +\sum_{\sigma,j}y_{\sigma,j}v_{\sigma,j},
 \qquad q=e^{\widehat\varphi_{x,y}}-1 .
```
For small $`x,y`$ the transform is nonnegative. It is $`\widehat\rho`$ times a trigonometric polynomial $`A+2\sum c_s\cos(su)`$ with $`2\sum|c_s|<A`$. Equation (8) fixes its value at frequency zero. By (7) the difference $`{\cal T}_T(\varphi_{x,y}-A\rho)`$ equals the exponent in (6), independently of $`y`$. This proves the volume formula.

It remains to hold the moments fixed. At $`x=y=0`$ the derivative of $`P_{T,b}/b`$ with respect to $`y_{\sigma,j}`$ is
```math
\sum_\gamma e^{A\widehat\rho(\gamma)}
       (e^{A\widehat\rho(\gamma)}-1)^{b-1}\widehat v_{\sigma,j}(\gamma)
 =\sum_{l=1}^m c_{bl}A^l H_{(T,l),(\sigma,j)}+O(A^{m+1}),
```
where $`c_{bl}=[z^l] e^z(e^z-1)^{b-1}`$. The omitted constant term pairs with the zero block $`l=0`$. Rapid decay and the ordinary zero count justify the Taylor expansion and analytic dependence. The square matrix $`(c_{bl})_{1\le b,l\le m}`$ is invertible. The functions for $`b=1,\ldots,m`$ form a triangular basis of the span of $`e^z,\ldots,e^{mz}`$, whose coefficients in degrees $`1,\ldots,m`$ give a rescaled Vandermonde matrix. Apply the inverse row transformation for each $`T`$, then divide row $`l`$ by $`A^l`$. The derivative tends to the invertible matrix $`H`$. Fix a sufficiently small $`A>0`$ and apply the real analytic implicit function theorem to choose $`y(x)`$, $`y(0)=0`$, keeping all the required moments fixed.

For the passage to the geometric prescription, $`\widehat\varphi`$ is a finite sum of squares of absolute values of transforms of smooth functions of compact support. Indeed write the trigonometric factor as
```math
A-2\sum|c_s|+\sum|c_s|\big|1+\operatorname{sgn}(c_s)e^{isu}\big|^2 .
```
The same holds for each positive power by convolution. The finite partial sums of the exponential minus one therefore give trace measurements by the degree formula for $`{\cal N}`$ in §5 of the modes note. Approximate each smooth compact function by steps converging in $`L^1`$ with bounded variation, so transforms converge in the weighted spectral norm by reciprocal-square summability. The exponential truncations converge both in that norm and in trace by rapid decay. Use the same shifts on all curves by minimizing the sum of their squared errors as in §9 of the modes note. In this argument the implicit parameters may depend on all the traces. The section-count interpretation is conditional on the limiting determinant rule there.

## 10. Which normalization gives integral coefficients

Multiply (6) for $`T=S,S^c`$ and take the inverse finite Fourier transform over $`G`$. Modulo the ideal $`(x_p^{J+1}:p\in{\cal P})`$ the result belongs to $`\mathbb Z[G][x_p:p\in{\cal P}]`$ in the quotient. Indeed the exponential recovers the Euler factors through those powers. For each prime their product is the Fourier transform of
```math
\left(\sum_{j\ge0} a_{p^j} x_p^j
      \sum_{\mathrm N\mathfrak a=p^j}\delta_{\operatorname{Art}(\mathfrak a)}\right)
 \begin{cases}
    (1-p\chi_D(p)x_p^2)^{-1}, & p\nmid N,\\
    1,&p\mid N,
 \end{cases}
```
by the local calculation in §2, also valid for the narrow class version. In particular for $`\ell\in{\cal P}`$ and $`J\ge2`$ the pure $`x_\ell^2`$ coefficient is $`(3a_\ell^2-2\ell)\delta_e`$.

There is a flexibility result in the other direction. Even with a **compact smooth common template** for the target, fixed central value, fixed first $`m`$ moments and fixed template samples at every prime-power logarithm, the ratios $`{\cal V}_T(y)/{\cal V}_T(0)`$ can take arbitrary independent values near 1. To see this keep only the witness pulses and use
```math
q=\widehat\varphi_{0,y}
```
directly, without exponentiation. The first moments are fixed by the zero block of $`H`$. At $`y=0`$ the derivatives of $`P_{T,b}/b`$, $`2\le b\le m`$, are the rows $`A^{b-1}H_{(T,b-1),\cdot}`$. For $`\log{\cal V}_T`$ the derivative is the row
```math
\sum_{l=1}^m(-A)^l H_{(T,l),\cdot}+O(A^{m+1}),
```
by expanding $`1/(1+A\widehat\rho)`$. Eliminate the first $`m-1`$ terms using the other rows and rescale. Invertibility for small positive $`A`$ follows as before, including for $`m=1`$. The inverse function theorem proves the assertion. For instance one can make just the ratio for the empty subset equal $`1+\beta x^2`$, the others 1, giving coefficient $`\beta/h`$ at every genus for arbitrary real $`\beta`$. This example concerns general common profiles. It does not preserve (6).

The integral answer above compares each volume to its own base value. In (4) the normalization instead uses the arithmetic leading coefficient at the trivial character. Multiplication of that component throughout by any constant cancels from all shift ratios in §9 of the modes note, for every pair of shifts. A common change at the central mode alone would multiply the pair components by $`t^{d_S}`$ for some $`t>0`$. When $`k\ge4`$ preserving the known nontrivial rank-two components forces $`t=1`$. The constructions prove integrality for the Euler normalization and show that finitely many fixed ranks and common support alone do not force it. They leave the coefficient of $`K`$ in (5) undetermined.

## 11. Perturbations at the prescribed profiles

We now start from the actual profiles in §§8–10 of

[`modes.md`](modes.md)

Let $`\mathscr D`$ be the real vector space of even smooth compactly supported functions whose supports avoid zero and all signed prime-power logarithms. Write $`D_t=-\partial_t^2`$, and
```math
Y_{T,l}(v)=\sum_{\nu>0}m_{T,\nu}\nu^{-2l}\widehat v(\nu),
 \qquad m_{T,\nu}=\text{multiplicity of }1+i\nu\text{ for }E_T .
```
Here and below the sum is over distinct positive ordinates for that curve. The center is excluded.

**Independence lemma.** For every $`m\ge1`$ we have linear independence on $`\mathscr D`$ of
```math
\widehat v(0),\quad \mathfrak a(v),\quad \mathfrak a(D_tv),\quad
 Y_{T,l}(v)\quad(1\le l<m,\ T\subseteq\{1,\ldots,k\}).              \tag{9}
```
Indeed each $`Y_{T,l}`$ for $`l\ge1`$ is represented by the continuous even function $`\sum_{\nu>0}m_{T,\nu}\cos(\nu t)/\nu^{2l}`$. A relation between the functionals thus holds as an equality of continuous functions away from zero, even across the omitted prime logarithms. The first three terms are smooth there. Apply $`D_t^{m-1}`$ distributionally near $`\log p_\sigma`$ for the witnesses of §9. Since
```math
D_t^l Y_{T,l}=\tfrac12({\cal T}_T-r_T\,{\bf 1}),\qquad
 r_T=\operatorname{ord}_{z=1}L(E_T,z),
```
with $`{\bf 1}`$ the constant function, (7) gives a derivative of a point mass of order $`2(m-1-l)`$ with coefficient proportional to $`a_{p_\sigma}(E_T)`$ for each $`l`$. The orders are distinct, and the matrix in §9 is invertible. Hence all coefficients of the $`Y_{T,l}`$ vanish. The remaining three functionals are independent already on $`0<|t|<\log2`$, by the expansion of $`(e^t-1)^{-1}`$ there and the distinct weights $`1,n^2`$ of its exponential terms. This proves (9). In particular the joint map to the corresponding finite-dimensional real space is surjective.

For either first-power prescription at $`0<a<s`$ the noncentral scalar target is one of
```math
q(u)=\frac{s^2-a^2}{u^2+a^2},
        \qquad q(u)=\sqrt{\frac{u^2+s^2}{u^2+a^2}}-1 .
```
Perturb it by $`\widehat v`$ for $`v\in\mathscr D`$ with $`\widehat v(0)=\mathfrak a(v)=\mathfrak a(D_tv)=0`$. Keep the central mode fixed. These conditions fix the first moments by (7). For all twists simultaneously one can keep the first $`m`$ moments fixed and vary the log volumes independently near their original values.

To verify the claim, the derivatives for moments $`2,\ldots,m`$ divided by their degree and for the log volume, after subtracting the fixed first moment, are positive-ordinate sums against $`\widehat v`$ with respective weights
```math
q,\ldots,q^{m-1},\qquad (1+q)^{-1}-1 .
```
The real prescription has an additional factor of two. In the variable $`u^{-2}`$ the first $`m`$ Taylor coefficients of positive degree form an invertible matrix. Indeed $`q`$ has a nonzero linear term and the last weight contributes $`(-q)^m`$ after elimination. Replace each weight by its expansion through $`u^{-2m}`$. The remainders give continuous functions even after $`D_t^m`$, by summability of $`\nu^{-2}`$. The same point-mass argument as in (9), now with $`D_t^m`$, proves independence of the derivatives modulo the three imposed functionals. Choose finitely many directions giving an invertible derivative and apply the inverse function theorem. Small perturbations in these directions preserve positivity because the transforms decay rapidly and $`q`$ decays only quadratically. This construction preserves the prime samples of the scalar template before the projection of §8 of the modes note. The perturbed profiles need not evaluate to completed-function ratios.

## 12. The top coefficient and a sufficient condition for a maximum

Take the projected profile of §10 of the modes note with zero center. For $`v\in\mathscr D`$ put
```math
q_v(\nu)=\nu^{-2}+\widehat v(\nu),\qquad
 P_{T,n}(v)=n!\,e_n\big((q_v(\nu))_{\nu>0}\big),
```
where the entries have multiplicities $`m_{T,\nu}`$. The notation $`P_{T,n}(v)`$ in §§12–13 refers to the top coefficient, in place of the powers used in §§9–10. Assume $`q_v>0`$ on the positive ordinates. The projected section-count interpretation uses effective width $`\sum_{\nu>0}m_{T,\nu}q_v(\nu)`$. One may add the smooth scalar template before the projection in §8 of the modes note and correct the center there. The determinant computations below are ordinary statements about summable positive sequences.

There is a relative top asymptotic
```math
R_T(v):=\lim_{n\to\infty}\frac{P_{T,n}(v)}{P_{T,n}(0)}
       =\prod_{\nu>0}\big(1+\nu^2\widehat v(\nu)\big)^{m_{T,\nu}}.    \tag{10}
```
Indeed give size-$`n`$ subsets of the repeated indices probability proportional to the product of their unperturbed entries. For a fixed index of weight $`w`$ let $`e_j^-`$ omit it. The probability of missing this index is at most
```math
\frac{e_n^-}{w e_{n-1}^-}
          \le \frac{\sum_{\nu>0}m_{T,\nu}\nu^{-2}}{nw},
```
by expanding the product of $`e_{n-1}^-`$ with the sum of the remaining weights. Each fixed finite set is thus included with probability tending to one. The ratio in (10) is the expected product of the perturbation factors on the chosen subset. Their logarithms are absolutely summable by rapid decay. Uniform control of the omitted tail proves (10).

Consequently
```math
\log R_T(v)\le
         \sum_{\nu>0}m_{T,\nu}\nu^2\widehat v(\nu)
           =\tfrac12\mathfrak a(D_tv).                             \tag{11}
```
Equality implies $`\widehat v(\nu)=0`$ on the entire noncentral spectrum of that twist, by the strict scalar logarithm inequality. In fact this implies $`v=0`$. For clarity, the ordinary zero count through height $`X`$ is of order $`X\log X`$ with multiplicities. Each multiplicity at height $`x`$ is $`o(\log x)`$ under the real-ordinate hypothesis. To see the latter use the nonnegative test
```math
\big(\widehat\rho(B(u-x))+\widehat\rho(B(u+x))\big)/\widehat\rho(0)
```
on the spectrum with $`B\ge1`$ fixed and $`\rho`$ as in §9. The inverse transform has compact support and the test dominates the weight one at $`x`$. In the full explicit formula its finite prime sum is bounded independently of $`x`$ at fixed $`B`$, and its gamma and conductor integrals are $`O_T(\log(2+x)/B)+O_{T,B}(1)`$ by the logarithmic growth of the digamma function. Sending $`B`$ to infinity after $`x`$ proves the multiplicity bound. Thus the number of distinct ordinates through $`X`$ divided by $`X`$ tends to infinity. A nonzero entire transform of compact support has only $`O_v(X)`$ zeros in the disk of radius $`X`$ by Jensen's formula, removing any zero at the origin first.

In particular if $`\mathfrak a(D_tv)\le0`$ the original profile is the unique maximizer in this class. Equality of the top normalization at even one known twist would then force equality everywhere. In contrast, fixing the widths only forces $`\mathfrak a(v)=0`$ when $`\widehat v(0)=0`$. By (9) one can still arrange $`\mathfrak a(D_tv)>0`$, increasing every top asymptotic to first order. The next calculation imposes all the known normalizations too.

## 13. Preserving the calibrated top asymptotics

**Claim.** Fix $`m\ge1`$ and any real vector $`b_T`$ indexed by all rational twists in the construction. For sufficiently small real $`\tau`$ there is a common $`v_\tau\in\mathscr D`$, varying real analytically in a finite-dimensional space and zero at $`\tau=0`$, such that
```math
\widehat v_\tau(0)=\mathfrak a(v_\tau)=0,\qquad
 P_{T,n}(v_\tau)=P_{T,n}(0)\quad(1\le n\le m),\qquad
 \log R_T(v_\tau)=\tau^2 b_T .                                    \tag{12}
```
This includes either sign for the empty subset while all the other $`b_T`$ vanish. Thus even the calibrated top limits and finitely many ranks do not yield a maximum without a further restriction. These are perturbed spectral targets, with no assertion that the perturbations arise from arithmetic lattices.

For the prime supply we use ordinary Sato–Tate in the non-CM case and Hecke equidistribution in the CM case, as in the discussion at lines 1282–1284 of

[rh-sym / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex)

At good primes unramified in $`L`$ write $`\lambda_p=a_p(E)\log p/p`$. For every $`\sigma\in\operatorname{Gal}(L/\mathbb Q)`$,
```math
\sum_{\operatorname{Frob}_p=\sigma}\lambda_p^2=\infty .
```
Indeed the torsion-field argument of §9 supplies a positive density subset with $`a_p\ne0`$. The upper density of $`0<|a_p|/\sqrt p<\eta`$ tends to zero as $`\eta\downarrow0`$. In the CM case the atom at zero is accounted for by the inert primes of density $`1/2`$, where the trace is exactly zero. Hence a subset of positive lower density has $`|a_p|/\sqrt p`$ bounded below. Partial summation proves the divergence. This avoids requiring a conditional trace distribution within a Frobenius class.

Use $`\xi_\sigma(T)=\prod_{i\in T}\sigma_i`$ as the character basis for functions of $`T`$. For each $`\sigma\ne1`$ select a finite set of such primes with that Frobenius, with
```math
G_\sigma=\sum_{p\ {\rm selected\ at}\ \sigma}\lambda_p^2
```
arbitrarily large. Take centers $`c_0=t_0>0`$, $`c_p=t_0+\log p`$ for these primes. Choose $`t_0`$ so no center or sum of two centers is a prime-power logarithm. The differences of distinct prime centers are $`\log(p/q)`$, never signed prime-power logarithms. Choose a common support radius so small that all these exclusions persist for the translated bumps and their convolutions. In particular the translates at all signed centers have disjoint supports.

For a real even smooth function $`w`$ supported within this radius let $`B_c=w(\cdot-c)+w(\cdot+c)`$ in this section. Choose $`w\ne0`$ so every $`B_c`$ at the selected centers, including $`c_0`$, is killed by **all** the functionals in (9). There are only finitely many linear constraints on an infinite-dimensional space. Scale $`w`$ so $`\int(w'')^2=1`$. For real variables $`x_\sigma`$ set
```math
d_p=x_\sigma\lambda_p/G_\sigma\quad
       (\operatorname{Frob}_p=\sigma),\qquad
  v_x=B_{c_0}+\sum_p d_p B_{c_p},\qquad
  H(x)=1+\sum_{\sigma\ne1} x_\sigma^2/G_\sigma .
```
Then $`u_x=v_x''*v_x''`$ satisfies $`u_x(0)=2H(x)`$, $`u_x(\log p)=2d_p`$ at the selected primes, and vanishes at all other prime-power logarithms. At a selected $`\log p`$ the only contributing pair is $`c_p,-c_0`$, in both orders.

For $`\alpha_T=\sqrt{N_{E_T}}/(2\pi)`$, the full explicit formula now gives
```math
\begin{aligned}
 Q_T(x)&=\sum_{\nu>0}m_{T,\nu}\nu^4\widehat v_x(\nu)^2
           =\tfrac12{\cal T}_T(u_x)\\
       &=2H(x)\log\alpha_T+J(x)
              -2\sum_{\sigma\ne1}x_\sigma\xi_\sigma(T).              \tag{13}
 \end{aligned}
```
Here $`J(x)`$ is the common gamma integral, since all rational curves have the same gamma factor. The full formula has conductor term $`2u_x(0)\log\alpha_T`$ before division by two, and $`\widehat u_x(0)=0`$, so there is no central contribution. The integral in (7) by itself would be invalid at $`u_x(0)\ne0`$.

By (9) take a linear family $`z_{c,y}\in\mathscr D`$ with
```math
\widehat z_{c,y}(0)=\mathfrak a(z_{c,y})=0,\quad
 \tfrac12\mathfrak a(D_t z_{c,y})=c,\qquad
 Y_{T,l}(z_{c,y})=y_{T,l}\quad(1\le l<m).
```
Set $`v=\tau v_x+\tau^2 z_{c,y}`$. For bounded parameters and sufficiently small $`\tau`$ all $`q_v`$ remain positive, since $`\sup_{\nu>0}\nu^2|\widehat v(\nu)|=O(|\tau|)`$. The first moments are fixed by (7). Divide the logarithms in (10) and the changes in power sums of orders $`2,\ldots,m`$ by $`\tau^2`$, dividing each power sum also by its degree. These functions extend real analytically to $`\tau=0`$ by the vanishing conditions on $`v_x`$, rapid decay and (10). At zero their values respectively are
```math
c-Q_T(x)/2,\qquad
      y_{T,l}+F_{T,l}(x)\quad(1\le l<m),
```
where $`F_{T,l}(x)=\tfrac l2\sum_{\nu>0}m_{T,\nu}\nu^{-2(l-1)}\widehat v_x(\nu)^2`$ comes from the quadratic term of power $`l+1`$.

Write $`L_\sigma,b_\sigma^*`$ for the coefficients of $`\log\alpha_T,b_T`$ in the basis $`\xi_\sigma(T)`$. By (13) the nonconstant equations for the log limits at $`\tau=0`$ are
```math
x_\sigma-H(x)L_\sigma=b_\sigma^*
                      \qquad(\sigma\ne1).
```
They have a solution with invertible derivative for all sufficiently large $`G_\sigma`$. Indeed at $`1/G_\sigma=0`$ they are translations with identity derivative. The required lower bound depends on the conductors and $`b_T`$, so one can choose the prime sets first. Now $`c`$ sets the constant coefficient and the $`y_{T,l}`$ set the power-sum changes to zero. This triangular system has invertible derivative. The implicit function theorem adjusts all parameters analytically for small $`\tau`$. Newton's identities convert the fixed power sums to the asserted $`P_{T,n}`$, proving (12).

The construction identifies the role of the archimedean constraint in (11). When the known twists are calibrated, (11) forces $`\mathfrak a(D_tv)\ge0`$. The opposite bound would suffice for rigidity, but it does not follow from preserving the widths, finitely many section counts, the prime samples and the known top ratios. No representation of the arithmetic discrepancy by these perturbations is inferred.

## 14. A rigidity bound when the support is controlled

The prime sets in §13 may require large translates and the bumps may require very small support radii. In fact controlling the support of the perturbation restores a rigidity result even without the extra sign condition in §12.

Let $`0<\delta<S`$, $`v\in\mathscr D`$ be supported in $`\delta\le |t|\le S`$, and suppose two twists $`T,U`$ have positive perturbed entries and $`R_T(v)=R_U(v)=1`$ individually. Then either $`v=0`$ or
```math
\boxed{\displaystyle
   \left|\log\frac{\alpha_T}{\alpha_U}\right|
     \le 4\sqrt{2S/\delta}
        +\sum_{p^j\le e^{2S}}
           |A_T(p^j)-A_U(p^j)|\,\frac{\log p}{p^j}.}                 \tag{14}
```
No width equality or smallness of $`v`$ is needed.

Put $`g=D_tv`$, $`F=\|g\|_2`$, $`M=\|g\|_1`$ and $`A=\mathfrak a(g)/2`$. On either positive spectrum let $`x_\nu=\widehat g(\nu)=\nu^2\widehat v(\nu)`$. By (7) the sum of $`x_\nu`$ with multiplicities is $`A`$, since $`\widehat g(0)=0`$. Write $`f(x)=x-\log(1+x)`$. For each calibrated twist (10) gives $`\sum m_{T,\nu}f(x_\nu)=A`$, hence $`A\ge0`$. For $`x>-1`$,
```math
f(x)=x^2\int_0^1\frac{t}{1+tx}\,dt,\qquad
 |x^2-2f(x)|\le 2|x| f(x).
```
The inequality follows by subtracting the integrands and using $`t^2\le t`$. Therefore with $`Q_T=\sum m_{T,\nu}x_\nu^2`$,
```math
|Q_T-2A|\le 2MA,\qquad
   |Q_T-Q_U|\le4MA\le4\sqrt{2S/\delta}\,F^2 .
```
Indeed $`M\le\sqrt{2S}F`$, and $`A\le F/\sqrt{\delta}`$ by Cauchy–Schwarz against $`(e^t-1)^{-1}\le1/t`$ on $`t\ge\delta`$.

On the other hand the full explicit formula for $`g*g`$ gives
```math
Q_T-Q_U=F^2\log(\alpha_T/\alpha_U)
    -\sum_{p^j\le e^{2S}}(A_T(p^j)-A_U(p^j))
                 \frac{\log p}{p^j}(g*g)(j\log p).
```
The gamma integrals cancel, and $`(g*g)(0)=F^2`$ since $`g`$ is real even. Bound every sample by $`F^2`$ and divide if $`F>0`$, proving (14). If $`F=0`$, compact support implies $`v=0`$.

For example, let $`T`$ be the full twist and $`U`$ a singleton with smallest $`|D_i|`$. Both are known low-rank twists. The left side is at least $`(1-1/k)\log|D|`$. The prime sum on the right is at most $`4\sum_{n\le e^{2S}}\Lambda_{\rm vM}(n)/\sqrt n=O(e^S)`$ by the local parameter bounds and the elementary Chebyshev estimate for the von Mangoldt function. Thus a family of common perturbations calibrated on the two twists is eventually zero whenever
```math
e^S+\sqrt{S/\delta}=o(\log|D|).
```
The perturbations may vary with the discriminants. The prime sum vanishes altogether if the two twists agree locally up to $`e^{2S}`$, which one can arrange for any fixed $`S`$ in the split progressions of §7.

The individual calibrations matter. Products over complementary subsets all have the same conductor, so (14) gives no such growing gap by comparing just those products. To infer the desired arithmetic equality by this route one would need to realize the arithmetic normalizations by one perturbation of controlled support on the rational factors. The comparison of the arithmetic lattice with such a profile is open.

## 15. A single growing conductor and uniformly regular perturbations

There is a limiting version requiring neither compact support nor restrictions at prime-power logarithms. Let $`T`$ run through low-rank twists with $`H_T=\log\alpha_T\to\infty`$. At each stage use one real even Schwartz function $`v_T`$ for the growing twist and the fixed curve $`E`$. Put $`g_T=D_tv_T`$, $`F_T=\|g_T\|_2`$, and assume

* $`g_T(0)\le0`$.
* On the indices where $`F_T>0`$, the functions $`g_T/F_T`$ are bounded in Schwartz space, meaning that each Schwartz seminorm is bounded uniformly in $`T`$.
* The entries $`1+\widehat g_T(\nu)`$ are positive on the positive spectra of both curves.

Equation (10) still holds, since its proof uses only summability of the logarithms. Then
```math
\liminf_{T}\frac{\log R_T(v_T)}{H_T}\ge0
            \quad\Longrightarrow\quad
       F_T\longrightarrow0,\qquad R_\varnothing(v_T)\longrightarrow1 . \tag{15}
```
In particular the left condition holds for exact calibration on the growing twist.

To prove this, for real even tests $`\phi`$ write
```math
\mu_T(\phi)=\frac1{H_T}
           \sum_{\nu>0}m_{T,\nu}\phi(\nu).
```
For any bounded family of even Schwartz functions we have uniformly
```math
\mu_T(\phi)=\frac1{2\pi}\int_{\mathbb R}\phi(u)\,du+o(1).     \tag{16}
```
First suppose $`\phi`$ has a fixed smooth compactly supported inverse transform $`h`$. The full explicit formula gives the main term $`2H_T h(0)`$ on the signed spectrum. The gamma integral and the finitely many prime terms are bounded uniformly in the twist by the local parameter bounds. Removing the bounded central multiplicity and dividing by $`2H_T`$ gives (16). To pass to general tests, take a nonnegative even Schwartz test with compactly supported inverse transform which dominates one on $`[-1,1]`$, obtained by rescaling $`\widehat\rho`$ of §9. Sum its translates by $`y,-y`$. The prime terms remain bounded since translation only modulates the inverse transform. The gamma integrals are $`O(1+\log(2+y))`$. Hence the mass of $`[y,y+1]`$ on the positive spectrum divided by $`H_T`$ is $`O(1+\log(2+y))`$ for $`y\ge0,\ H_T\ge1`$, where the mass counts multiplicities. Thus the functionals are uniformly bounded for the norm $`\sup_u(1+|u|)^2|\phi(u)|`$. Smooth truncation of the inverse transform gives density among Schwartz tests for that norm. A bounded Schwartz family is precompact for this norm by uniform decay and equicontinuity, so finite approximation proves the uniform statement.

Restrict to $`F_T>0`$ and put $`\phi_T=\widehat g_T/F_T`$. Fourier inversion, Plancherel and (16) give
```math
\mu_T(\phi_T)=g_T(0)/F_T+o(1)\le o(1),\qquad
     \mu_T(\phi_T^2)=1+o(1).
```
Write $`B`$ for a uniform bound on $`\|\phi_T\|_\infty`$. By the integral formula for $`f`$ in §14, for $`-1<x\le B F_T`$ we have $`f(x)\ge x^2/(2(1+B F_T))`$. Thus
```math
\frac{\log R_T(v_T)}{H_T}
         \le F_T\,o(1)-
              \frac{F_T^2}{2(1+B F_T)}(1+o(1)).
```
On any subsequence with $`F_T`$ bounded below by a positive constant, the right side is eventually bounded above by a strictly negative constant. This proves $`F_T\to0`$. On the fixed curve, $`\sum_{\nu>0}m_{\varnothing,\nu}|\phi_T(\nu)|`$ is uniformly bounded by rapid decay and the fixed zero count. Applying (10) again proves $`R_\varnothing(v_T)\to1`$. Terms with $`F_T=0`$ have $`v_T=0`$ and cause no exception.

If one could obtain such common perturbations with the fixed-curve ratio tending to its arithmetic discrepancy and the growing twist calibrated, (15) would settle that discrepancy. The argument supplies neither this realization nor a regularity bound for it. In particular it does not permit replacing a different, independently chosen profile on each curve by a common one.

## Checks

I checked the projector, idempotence and determinant of a test height convolution at all 170 characters for $`k=2,4,6,8`$. For $`y^2+y=x^3+x^2-2x`$, $`D_1=-7,D_2=29`$, I also checked 1,422 coefficients in the two local identities in §2, by direct point counts and exact integer recurrences for every prime through 401 and every exponent from 0 through 8. This includes 7, 29 and the conductor prime 389. The general projectors agreed with the ranks in 4,930 character tests for $`2\le r\le30`$ and the same choices of $`k`$. After substituting the integral representation of $`K_0`$, numerical integration of the remaining $`(1+\cosh t)^{-1-u}`$ kernel at integers $`0\le u\le6`$ agreed with the gamma evaluation to relative error below $`2\cdot10^{-14}`$. These calculations test individual identities only.

For §§9–10 I checked 69,904 entries of the character orthogonality matrices for the full sign groups at the same $`k`$, and $`\det(l!c_{bl})=\prod_{l=1}^m l!`$ by exact arithmetic for $`1\le m\le12`$. At primes $`5\le p<100`$ and every integer trace in the Hasse interval, the exponential recurrence through degree 10 agreed with the square of the inverse Euler polynomial in all 5,890 coefficients. I also checked 210 individual bounds for the probability of missing an index in §12 by enumerating finite subsets, and tested the scalar inequality of §14 at 2,701 real inputs. These computations do not verify the analytic or geometric inputs.
