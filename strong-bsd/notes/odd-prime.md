# An odd-prime unit argument and a prescribed point direction

> The [odd-prime extension](odd-prime.md) proposes a parity adjustment. Its use of the October argument in higher rank is conditional.

The following is a proposed extension of the October theorem, conditional on its component arguments. In particular, (B) is a proposed dependency check through the changed rank hypothesis. The marked two-parameter construction in §3 also needs independent verification. Neither the arithmetic minimum nor the real reconstruction establishes (J).

I checked the fourteen relevant arguments and normalizations described below against the pinned sources. I verified the Git object identities of the thirteen principal source files I used against commit `da599f2cecbc41da346df8a6f7af76ef37f27771`. The extensions below are my mathematical deductions, without formal verification.

## 1. Removing the odd-prime unit hypothesis

Use the notation of [`selmer.md`](selmer.md). Write $`a=r\bmod 2`$, and choose the three auxiliary twists with ranks $`1-a,1-a,a`$. Thus
```math
n=\operatorname{rank}E(K)=r+1-a,\qquad
 \operatorname{rank}E^{D'}(K)=1.
```
In particular $`n`$ is odd. The auxiliary field proof in October §2, Lemma 2.6, lines 115–184, uses the original analytic rank only to determine these parities and the final simple-zero assertion. The other field conditions survive unchanged.

Here and below the numbered October references are to the October 7 exact-formula paper. Full source paths are collected in §6.

### The necessary parity replacement

The assertion of generic acyclicity in the proof of Lemma 4.4, lines 256–267, cannot be obtained by the paper's central specialization when $`n>1`$. Its use in that lemma can nevertheless be eliminated.

Put $`R_0=\mathbb Z_p[[\mathbf u]]`$, setting the genuine anticyclotomic parameter to zero. Let $`C_w`$ be the one-sided complex. At the characteristic-zero origin, the two triangles proving (3.4) give
```math
H^1(C_w(0))=X,\qquad
 H^2(C_w(0))=X^\vee,\qquad
 X=\ker(\log_w:E(K)\otimes\mathbb Q_p\longrightarrow\mathbb Q_p).
```
Indeed the first triangle cuts out the kernel of the surjective localization, and the second takes the quotient by its injective adjoint. Thus $`\dim X=n-1`$ is even.

Localize $`R_0`$ at $`(\mathbf u)`$. All non-$`p`$ local complexes are contractible there, since they are perfect and their residue fibers are acyclic. The moving-place assertion follows from the prescribed invertibility of $`\gamma_j-1`$.

The conjugate pairing (4.1) and its chain identity in §4, lines 269–296, give an alternating minimal differential of size $`n-1`$. Consequently its generic nullity is even, whether or not it is zero.

Now localize the original model at $`(p)`$. The residual non-$`p`$ acyclicity is proved at lines 206–213. Apply the same alternating argument over this DVR. Its fraction field is the same fraction field as in the previous paragraph. The residual nullity therefore has the same even parity as the generic nullity.

This proves exactly the parity needed in Proposition 4.2. Lemma 4.6 supplies the alternating tangent matrices, so lines 501–537 kill the residual strict spaces as before. Character constituents retain their separate unrestricted matrix test.

We recover (1)(b), including both sides and the companion,
```math
L_w,L'_w\not\equiv0\pmod{(p,t)}.
 \tag{A}
```

### Why the remaining unit proof applies

I checked the later dependencies individually.

| October source | Required input in the proof | Higher-rank disposition |
|---|---|---|
| §6, (9)–(13) | Modular parametrization, CM disks, Hecke distribution and marked specialization | Unchanged. Equation (12) is allowed to be zero. |
| Proposition 6.5, (14) | Ordinary-locus independence and the nonzero genuine exponent in (13) | The proof of primitivity at lines 416–622 uses no nonzero central trace. |
| Proposition 6.6, (15)–(16) | Generic Kummer rank one at high characters | Follows from (A), (14), and the strict-versus-finite triangle. |
| Lemma 6.8 and lines 962–1045 | Independence of opposite scalar twists, square switching at high characters | The high inertia character distinguishes the two twists. They need not be distinguished at the origin. |
| Corollary 6.9 | Integral division and norm compatibility | Follows from (A), (15), Lemma 3.9, and (13). |
| §§7–8, Proposition 8.1 | A horizontal zero of $`b_w^0`$, local separation, and auxiliary theta content | The auxiliary hypotheses concern the fields, representations and local test data. |
| §9, (17), Proposition 9.5 | Generic acyclicity of one-sided determinants, opposite twists at divisor fields | Now follows from (A) and old inertia. |

Two details are particularly important.

First, §6, lines 820–843, proves generic rank one **after** specializing to sufficiently high $`\theta`$, keeping the tame variables. Nonvanishing of both $`B_w(\theta,\mathbf u)`$ and $`L_w(\theta,\mathbf u)`$ is sufficient. This proof does not import the rank of $`E(K)`$ at the origin.

Second, the theta implication does not divide by a central elliptic $`L`$-value. Section 7, lines 882–895, explicitly uses the cross-multiplied global value identity. Proposition 7.8 requires the first toric limit to vanish and the second to remain bounded. The nonconstant coefficient in §8 comes from a compact torus period and two unary tests, independently of the central Mordell–Weil rank.

Here is the resulting divisor argument, to make the conclusion precise. Define $`U_w=B_w/L_w`$. The preceding steps give integral $`U_w`$ with $`p\nmid U_w`$. At any horizontal divisor, the primitive determinant $`M_{0,w}`$ satisfies
```math
U_w=\text{unit}\cdot (b_w^0)^2/M_{0,w}.
```
A quotient divisor is therefore a zero of $`b_w^0`$. Proposition 8.1 implies that this divisor divides one of the four determinants in (A). Each quotient consequently has nonzero reduction modulo $`(p,t)`$. Division from high characters proves (17), the association of the two quotient ideals.

In the enlargement of Proposition 9.5, every one-sided jump has even dimension because the generic determinant is now known to be nonzero by (A). At an old horizontal divisor the existence of an infinite-order old inertia scalar follows from the presence of two independent tame variables. The four coefficient planes used in the simultaneous test are pairwise nonisomorphic by the same argument as at §9, lines 356–367. The two simultaneous jump loci have codimension at least two.

Finally any enlarged quotient divisor specializes to a nonzero nonunit dividing an old quotient, by (13). It survives at one of the old localized tests. Association (17) and the two theta implications would put it in one of those codimension-two loci. This is impossible.

Thus the proof of Theorem 9.6 yields
```math
\boxed{B_w=U_w L_w=V_w(b_w^0)^2D_{\rm loc},
             \qquad U_w,V_w\text{ integral units}.}
 \tag{B}
```
This deduction accepts the component constructions of the supplied paper. It does not assume the higher-rank conclusion of its unit theorem.

## 2. Consequence for the arithmetic determinant

The rank-one volume formula (3.7) has an immediate exterior-basis version. The torsion lengths in degrees one, two and three are still $`\tau_g,s_K,\tau_g`$, and the free parts are perfectly paired. A full basis and its dual therefore give valuation $`2\tau_g-s_K`$.

With
```math
F=\prod_j(\operatorname{tr}\gamma_j-2),
 \quad h=v_p(\log_w Q_1),
```
the two localization triangles and the singular Euler triangles give
```math
d_0=2\tau_g-s_K-2(h-l+\tau_p)
      -2\sum_{q\in S^\circ}\tau_q-2v_p(F).
```
This calculation uses the adjoint boundary of (3.4) on the removed coordinate. The remaining $`n-1`$ coordinates survive.

Let $`H(z)`$ be the resulting minimal differential on a line with nonzero determinant, let $`\Delta`$ be the first nonzero coefficient of $`\det H(z)`$, and let $`b`$ be the first nonzero coefficient of $`b_w^0(z)`$. Equation (3.3) and cancellation of the invertible blocks give the leading coefficient valuation $`v_p(\Delta)-d_0`$ of $`L_w`$.

Using (B), (11), and the two Haar identities (3.6), I obtain
```math
\boxed{
 v_p(T_K)=
 2v_p\!\left(\frac{c_E b}{F P_p(1)\log_w Q_1}\right)
 -v_p(\Delta).
 }
 \tag{C}
```
Here $`T_K=c_E^2\prod_\ell c_\ell(E)^2|\mathrm{Ш}(E/K)|/t_K^2`$.

This verifies the arithmetic formula (*) in [`selmer.md`](selmer.md) subject to the supplied paper inputs, with the extra unit assumption discharged by §1 above.

The mixed construction in [`mixed.md`](mixed.md) consequently yields an admissible enlarged tuple with
```math
\operatorname{ord}_z\det H=2r-2,\qquad
 \operatorname{ord}_z b_w^0=r-1.
```
This assertion is about an enlarged tame family. It does not assert nondegeneracy on the genuine anticyclotomic line.

## 3. A stronger derived-point calculation

The following is my extension of the mixed calculation. It produces a coefficient in a **specified rational point direction**, which is useful for seeking a real comparison.

Choose a full rational free basis $`P_1,\ldots,P_r`$. When $`r`$ is even append a generator $`P_-`$ from the rank-one twist. Together these give a $`\mathbb Z_p`$-basis of the free $`K`$-point lattice, since $`p`$ is odd. Write $`P=P_1`$.

Use active tame directions trivial at the fixed support, including both $`p`$-places. Auxiliary directions supplying (A) can be retained until the unit proof and then removed using (13).

For clarity, start with a tuple satisfying (A) and the independent exponent rows needed for the theta construction. Preserve its auxiliary variables when adding each new pair. Both test primes of the pair must have a common nonzero Frobenius exponent in an old auxiliary variable, as required by §4, lines 555–577. Changes by the commutators below preserve the old abelian exponents. After proving the unit identity, set the unused variables to zero in the integral series ring. By (13) the two sides acquire the same removal factors squared up to integral units. Cancel the nonzero factors there, then complete at the characteristic-zero origin. A factor may be divisible by $`p`$, so a unit claim based solely on completion would be insufficient.

Over $`A=\mathbb Q_p[[\mathbf z]]`$, impose Kummer conditions at both $`p`$-places. Non-$`p`$ local complexes are contractible in this completion. The minimal all-Kummer differential is an alternating matrix $`D(\mathbf z)`$ of odd size $`n`$, with $`D(0)=0`$, by the same conjugate duality calculation used for (4.1). Let $`W`$ be its vector of signed principal Pfaffians, so $`DW=0`$.

The unnormalized weighted conductor-$`s`$ Heegner classes give a class $`Z`$ in this model. Here one uses the marked cochain construction of §3 at fixed Artin precisions. At $`p`$ the active character is trivial, so localization is the ordinary Kummer trace on every finite quotient. Equation (9), evaluated at $`t=0`$, gives
```math
\log_w Z=(c_E/P_p(1))\,b_w^0
 \tag{D}
```
up to the fixed orientation and character conventions.

The two localization triangles present the strict differential, after cancellation, as a bordered matrix with upper-left block $`D`$, bottom row the localization functional $`\ell`$, and last column its adjoint modulo columns of $`D`$. Its determinant is, up to a unit, $`(\ell W)^2`$. This follows from $`\operatorname{adj}(D)=WW^t`$ and $`\det D=0`$.

When $`\ell W\ne0`$, the generic kernel of $`D`$ is one-dimensional. Write $`Z=\alpha W`$ over the fraction field. Equations (B) and (D) show that $`\alpha^2\in A^\times`$. Normality gives $`\alpha\in A^\times`$.

### Isolating a squarefree coefficient

Let $`J`$ be the kernel of the Tate action over $`L`$. The Kummer evaluations of the chosen basis give an additive subgroup of $`T_p(E)^n`$ whose rational span is full. Indeed restriction is injective by the scalar homothety argument, and a proper span would give a relation by absolute simplicity. Compactness makes this subgroup a lattice. Fix $`h_0`$ such that it contains $`p^{h_0}T_p(E)^n`$.

Use evaluation tuples supported in individual slots, with symplectic coordinates $`p^{h_0}e_1,p^{h_0}e_2`$. The normalization of (4.3) then gives elementary entries of valuation $`2h_0`$, because the conjugate factor two is a unit.

For even rank choose one difference of Frobenius tests producing the sole linear skew block on $`P_r,P_-`$, with variable $`z_0`$. For odd rank omit this block.

Partition the remaining basis vectors other than $`P_1`$ into pairs. For each pair introduce two difference directions $`u_i,v_i`$.

* Make $`u_i`$ a difference of two tests with equal old evaluation data. Its first derivative is zero.
* Choose inertia $`\sigma_i`$ with $`u_i(\sigma_i)=1`$. For the second difference use the Frobenius change
```math
[[\sigma_i,\xi_i],\eta_i],
```
  where $`\xi_i,\eta_i\in J`$ have the two specified single-slot evaluations and have been adjusted by moving inertia to kill the old tame exponents.

Over the dual numbers for $`u_i`$, putting $`\kappa=[\sigma_i,\xi_i]`$ gives
```math
x(\kappa)=u_i x_0(\xi_i),\qquad
 d(\kappa)=-u_i d_0(\xi_i).
```
Equation (4.3) now changes the primitive by
```math
-u_i\{e(x_0(\xi_i),d_0(\eta_i))
           +e(x_0(\eta_i),d_0(\xi_i))\}.
```
The conjugate difference doubles the plus-plus entry. This gives precisely an elementary mixed alternating block.

The calculation of the actual Bockstein pairing in [`mixed.md`](mixed.md), §2, applies to the all-Kummer problem as well. The old logarithm is zero at the $`p`$-places, and there the two Kummer conditions are orthogonal. The scalar primitive therefore exists, and the old local corrections vanish. This is where equality of pairings is needed, beyond the necessary lift implication of Lemma 4.5.

Make these choices successively. For any earlier direction $`u_j,v_j`$, inertia $`\sigma_i`$ has logarithm zero in that direction. The same computation makes the mixed entry involving $`v_i`$ and either earlier direction zero. The commutators preserve all radical conditions. The increasing-precision realization is the one in §4, lines 310–417, with two square-zero parameters retained.

Set
```math
\mathfrak m_*=
 \begin{cases}
 \prod_i u_i v_i,&r\ {\rm odd},\\
 z_0\prod_i u_i v_i,&r\ {\rm even}.
 \end{cases}
```
Its degree is $`r-1`$. In the coefficient of this monomial in the Pfaffian vector, the last $`v_i`$ must pair with its own $`u_i`$. Descending induction forces every such pairing. For even rank the sole linear block must supply $`z_0`$. Thus no uncontrolled pure quadratic term contributes. The only nonzero vector coordinate is the one omitting $`P_1`$.

Consequently
```math
[\mathfrak m_*]W=\epsilon p^{h_0(n-1)}P,
 \qquad \epsilon\in\mathbb Z_p^\times.
```
In particular $`\ell W\ne0`$, as required above. All lower-degree vector coefficients vanish.

The proposed formula for the derived point follows by applying the determinant calculation of §2 to this leading homogeneous identity.
```math
\boxed{
 [\mathfrak m_*]Z=\beta_p P,\qquad
 2v_p\!\left(\frac{\beta_p}{p^{h_0(n-1)}F}\right)
       =v_p(T_K).
 }
 \tag{E}
```
The Pfaffian calculation avoids an unknown first nonzero determinant coefficient. It also avoids factorial denominators. All variables in $`\mathfrak m_*`$ occur once.

This is a proposed additional deduction from the marked-model hypotheses. Its use of two-parameter cochains and weighted point classes deserves independent checking.

Here is the valuation step in detail. Choose an integral line on which the homogeneous degree $`r-1`$ part of $`\ell W`$ is nonzero. Such a line exists by the displayed coefficient and $`\log_w P\ne0`$. With a full basis adapted to localization, the canceled two-dimensional pivot has determinant $`\pm(\log_w Q_1)^2`$, as in (4) of [`heegner.md`](heegner.md). Hence $`v_p(\Delta)=2v_p(\operatorname{lc}(\ell W)/\log_w Q_1)`$. By (D), $`c_E b/P_p(1)=\alpha(0)\operatorname{lc}(\ell W)`$ up to a unit. Substitution in (C) gives $`v_p(T_K)=2v_p(\alpha(0)/F)`$. Only then use the squarefree coefficient of the vector to obtain (E). This avoids identifying a coefficient of a square with the square of a particular multivariate coefficient.

## 4. An actual archimedean height consequence

There is a useful obstruction to direct archimedean interpolation, and a way to recover an arithmetic height despite that obstruction.

Let $`H_s`$ denote the ring-class field at an active stage and $`Y_s`$ the integral weighted sum of Heegner points obtained by extracting $`\mathfrak m_*`$ with integer lifts of the finite tame exponents. At any fixed $`p^b`$ the lifts are immaterial modulo $`p^b`$ at sufficiently deep stages.

The lower-degree vanishings above give, in the truncated ring $`z_j^2=0`$, the class of $`\beta_pP\mathfrak m_*`$. Clear one fixed denominator in the marked model and pass to sufficiently deep stages. Restrict to $`H_s`$, where the scalar character becomes trivial. The unnormalized corestriction convention in October §3, lines 14–20, and Kummer injectivity give
```math
Y_s\equiv \beta_p P
 \pmod{p^b\Lambda_s},\qquad
 \Lambda_s=E(H_s)/E(H_s)_{\rm tors}.
 \tag{F}
```
One can increase $`h_0`$ to make $`\beta_p`$ integral. Fixed denominator losses are absorbed by starting the comparison at a correspondingly greater precision.

More precisely, take $`h_0`$ initially large enough that $`h_0(n-1)+v_p(c_E)-v_p(t_K)\ge0`$. For the transfer in (F) use $`S_0=\mathbb Z_p[\mathbf z]/(z_j^2:j)`$. Multiplication by the top monomial $`\mathfrak m_*`$ embeds the untwisted coefficient module equivariantly since every $`z_j`$ kills that monomial. This inclusion splits as a map of underlying $`\mathbb Z_p`$-modules. Forget local conditions and compare the two classes over $`S_0`$ in the unrestricted global complex. After inverting $`p`$, their equality follows from the lower-degree vanishings and the single top coefficient. The difference in the fixed finitely generated integral cohomology module is therefore killed by some fixed $`p^C`$. Transfer the cleared identity at precision $`b+C`$ using the marked cochain input. Restrict to $`H_s`$, where the character is trivial, and extract the top coefficient. Kummer injectivity gives divisibility by $`p^{b+C}`$ after multiplication by $`p^C`$. Passing to the free lattice cancels the fixed loss and gives (F).

On the other hand, (2.4) gives $`H_{\rm abs}(P_K)=0`$ because $`n\ge3`$. The Hecke norm relation (13) shows that the trace of each conductor-$`s`$ point to $`K`$ is torsion. Hence every such weighted point satisfies
```math
B_{\rm abs}(Y_s,P)=0.
 \tag{G}
```
This rules out obtaining the derived point by ordinary real orthogonal projection. That projection vanishes at every stage.

The $`p`$-divisibility of $`P`$ in $`\Lambda_s`$ is uniformly bounded. To see this, choose a scalar homothety $`g`$ in the image over $`L`$, of scalar $`a\ne1`$. Each $`[g,v]`$, $`v\in J`$, fixes $`H_s`$, since $`H_s/K`$ is abelian. Its Kummer evaluation on $`P`$ is $`(a-1)x_P(v)`$. Taking an evaluation of exact content $`p^{h_0}`$ bounds the divisibility by $`h_0+v_p(a-1)`$, uniformly in $`s`$.

Define the real minimum
```math
D_{s,b}=
 \min_{\substack{A\in\Lambda_s,\ t\in\mathbb Z\\
          0\ne p^b A-tY_s\in\mathbb ZP}}
       \{p^{2b}H_{\rm abs}(A)-t^2H_{\rm abs}(Y_s)\}.
```
If $`p^bA-tY_s=kP`$, (G) makes the expression exactly $`k^2H(P)`$. By (F) and the uniform divisibility bound, for sufficiently large $`b`$ the attainable integers $`k`$ form the ideal $`p^{v_p(\beta_p)}\mathbb Z`$, at sufficiently deep retained stages. Therefore
```math
\boxed{D_{s,b}=p^{2v_p(\beta_p)}H(P).}
 \tag{H}
```

In particular (E) recovers the odd-primary arithmetic factor through an archimedean minimum involving actual CM points and division in their point groups. For odd $`p`$, the restriction-of-scalars isogeny gives
```math
v_p|\mathrm{Ш}(E/\mathbb Q)|
 =v_p(T_K)-2v_p\!\left(\frac{c_E\prod_\ell c_\ell(E)}{t_K}\right)
          -v_p|\mathrm{Ш}(E^D/\mathbb Q)|.
```
The last term is available from the low-rank formula. The resulting valuation is independent of the auxiliary choices.

## 5. Recovering the complex coefficient from those same CM orbits

I obtained a separate real recovery formula which can be compared directly with (H).

Use an oriented CM lift
```math
\tau=\frac{-B+\sqrt D}{2N},\qquad B^2\equiv D\pmod{4N}.
```
Choose $`|D|`$ sufficiently large in the permissible positive-density classes. Put
```math
\mathcal F(z)=\sum_{m\ge1}\frac{a_m}{m}e^{2\pi imz},
 \qquad Q=\frac{\sqrt N}{2\pi},\qquad
 W_r(y)=\frac1{r!}\int_y^\infty e^{-u}\log^r(u/y)\,du .
```
For a squarefree stage conductor $`s`$, let $`\mathcal R_s`$ be the affine descending-isogeny labels $`a\bmod s`$. At each split prime dividing $`s`$, remove the at most two horizontal labels. The points
```math
P_{s,a}=\phi((\tau+a)/s),\qquad a\in\mathcal R_s,
```
belong to the conductor-$`s`$ CM orbit.

The number of prime factors of $`s`$ is bounded. One may use the $`2(r-1)`$ active prime sequences of the construction above, restoring inactive factors by (13). If this number is $`d`$, consecutive allowed labels have gaps at most $`2d+1`$ once all primes exceed $`2d+1`$.

The complex logarithm lift of $`\phi`$ is $`c_E\mathcal F`$. The boundedness of $`y|f(x+iy)|`$ gives
```math
|c_E(\mathcal F((\tau+a')/s)-\mathcal F((\tau+a)/s))|
 \le \frac{2\pi |c_E|\,\sup y|f|}{\Im\tau}|a'-a|.
```
Choose $`|D|`$ so that the right side for these consecutive gaps is smaller than half the shortest nonzero elliptic period. The differences are then the unique shortest complex logarithms of $`P_{s,a'}-P_{s,a}`$.

Summing successive differences and subtracting their mean constructs centered lifts $`l_{s,a}`$ using the actual CM points, with
```math
l_{s,a}=c_E\left(\mathcal F((\tau+a)/s)
       -\frac1{|\mathcal R_s|}\sum_{b\in\mathcal R_s}\mathcal F((\tau+b)/s)\right).
```
Define
```math
A_s(m)=\frac{1}{c_E|\mathcal R_s|}
       \sum_{a\in\mathcal R_s} l_{s,a}e^{-2\pi ima/s}.
```
Then
```math
\boxed{
 2\Re\sum_{m\ge1}W_r(m/Q)A_s(m)
    =\frac{L^{(r)}(E,1)}{r!}
          +O_{E,D,r,\epsilon}(s^{-1/2+\epsilon}).
 }
 \tag{I}
```

For the proof, Fourier summation over all affine labels selects $`n\equiv m\bmod s`$ in the expansion of $`\mathcal F`$. Inclusion-exclusion for omitted labels replaces the modulus by $`s/g`$, with multiplier $`1/g`$, for divisors $`g\mid s`$ and boundedly many residue choices. The $`n=m`$ terms combine exactly into the density of allowed labels. Using $`|a_n|\ll_\epsilon n^{1/2+\epsilon}`$, the positive alias terms are bounded by
```math
\frac1g\sum_{j\ge1}
        (js/g)^{-1/2+\epsilon}
           \exp(-2\pi j\Im\tau/g)
 \ll_{\tau,\epsilon}s^{-1/2+\epsilon}.
```
The terms $`n<m`$ contribute $`O_\epsilon(m/s)`$. The same argument at frequency zero bounds the subtracted mean. Finally replace $`e^{2\pi im\tau/s}`$ by $`1`$ and sum against the exponentially decreasing kernel. The functional equation and rank vanishing give
```math
\frac{L^{(r)}(E,1)}{r!}
      =2\sum_{m\ge1}\frac{a_m}{m}W_r(m/Q).
```
This proves (I). It is the CM-orbit version of the additive recovery idea in [`symbols.md`](symbols.md), equation (1).

### The residual gap

Equations (H) and (I) are two different real operations on the same family of points. The former measures divisibility and canonical heights. The latter measures ordered complex logarithmic differences.

For clarity, let $`d_E=|E(\mathbb Q)_{\rm tors}|`$. Form the positive integer $`J_{\rm odd}`$ by multiplying the odd-prime powers recovered from (E)–(H), including the indicated local and twist corrections. Let
```math
J_2=\lim_{b\to\infty}
 \frac{|\operatorname{Sel}_{2^b}(E)|}
      {|E(\mathbb Q)/2^b E(\mathbb Q)|}.
```
This limit stabilizes by the supplied finiteness theorem and Kummer exactness.

The outstanding identity, in the normalization of (I), is
```math
\boxed{
 \lim_s 2\Re\sum_{m\ge1}W_r(m/Q)A_s(m)
 =
 \frac{\Omega_E\prod_\ell c_\ell(E)}{d_E^2}
 \,\frac{\operatorname{Reg}_E}{H(P)}
 \bigl(J_2J_{\rm odd}H(P)\bigr).
 }
 \tag{J}
```
I do not have an independent proof of (J).

The precise October failure is now identifiable. In §10, lines 56–66, the asserted rational acyclicity at the center fails in positive higher rank. The determinant calculation can accommodate that failure. The irreplaceable step comes next, in (23)–(24) and (2.4)–(2.6), where the nonzero Heegner trace supplies a finite index and its actual real height. In higher rank the trace is torsion. Equation (G) further shows why ordinary projection of the higher-conductor CM sums cannot supply that missing height. A new comparison must control their divisibility or their derived classes together with the archimedean logarithmic functional.

## 6. Source locations

The principal October 7 sources and equation references are as follows.

- [exact-low / build/sections/01-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/01-introduction.tex) — height, period, regulator and exact-formula conventions.
- [exact-low / build/sections/02-classical.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/02-classical.tex) — Lemma 2.6, (2.2)–(2.6), especially lines 115–194 and 228–310.
- [exact-low / build/sections/03-models.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/03-models.tex) — Lemmas 3.1–3.3 and 3.5–3.9, equations (3.1)–(3.7).
- [exact-low / build/sections/04-vertical.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/04-vertical.tex) — (1)(b), (4.1)–(4.3), Lemmas 4.4–4.8.
- [exact-low / build/sections/06-pair.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/06-pair.tex) — (9)–(16), especially lines 196–367, 606–685, 806–845 and 962–1082.
- [exact-low / build/sections/07-theta.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/07-theta.tex) — (18)–(19), Propositions 7.8–7.9, lines 760–816 and 882–895.
- [exact-low / build/sections/08-extraction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/08-extraction.tex) — Proposition 8.1, (20)–(21), and lines 946–1033.
- [exact-low / build/sections/09-unit.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/09-unit.tex) — (17), Lemmas 9.1–9.4, Proposition 9.5 and Theorem 9.6.
- [exact-low / build/sections/10-center.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/10-center.tex) — (22)–(24), especially lines 12–140.

The rank and finiteness hypotheses use these two sources.

- [bsd-rank / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex) — lines 257–296 and 62033–62066.
- [sha-finite / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex) — Theorem 1.1, lines 176–179.
