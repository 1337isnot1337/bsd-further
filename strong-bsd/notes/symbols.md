# Tame moments and the real leading coefficient of one modular symbol

Calculation, unrefereed. Equation (1) recovers the real leading term by additive Fourier summation. Equations (8)–(9) give a common finite regulator tensor at all primes, and (13) evaluates a mixed difference of its square exactly. The proposed comparison with genuine Manin cycles in (14) uses the October determinant arguments beyond their original low-rank applications. Equation (15) describes how freely the individual terms of these cycles can vary.

Equations (16)–(21) concern the ordinary $`K_2`$ class of the companion Manin calculation. They give a proposed comparison with a Selmer determinant for a quadratic twist at two and three. The two curves and the two specializations must be distinguished. The real leading coefficient at one is still missing from this comparison.

## Two operations on the same period data

Let $`f(z)=\sum_{n\ge1}a_n e(nz)`$ be the normalized weight-two newform of $`E/\mathbb Q`$, with $`e(x)=\exp(2\pi i x)`$, conductor $`N`$, full real period $`\Omega_E`$ and analytic rank $`r`$. Write
```math
F(z)=2\pi i\int_{i\infty}^z f(w)\,dw,
 \qquad S(x)=\frac{F(x)+F(-x)}{2\Omega_E}\quad(x\in\mathbb Q/\mathbb Z)
```
using limits at cusps. These are real rational symbols $`S`$ with a bounded common denominator. Indeed the modular parametrization converts the integrals, up to its fixed rational differential multiplier, into elliptic logarithms of images of cusps. Cusp differences are torsion by Manin–Drinfeld, with bounded order because there are finitely many cusps modulo $`\Gamma_0(N)`$. Adding the conjugate paths gives a real period after multiplication by this bounded order. The connected real period differs from the full one by a factor of at most two.

For $`M`$ prime to $`N`$, let $`G_M=(\mathbb Z/M\mathbb Z)^\times`$ and form
```math
\Theta_M=\sum_{a\in G_M} S(a/M)[a].
```
One operation sends $`[a]`$ to $`(1+v)^{\lambda(a)}`$ for a cyclic prime-power residue character, with the appropriate group-ring relation at each finite stage. Its low-order terms are multiplicative moments. At a primitive nontrivial even character $`\chi`$ of prime conductor $`q`$, direct Gauss summation gives
```math
\chi(\Theta_q)=\tau(\chi)L(f,\bar\chi,1)/\Omega_E.
```
This follows first with a positive imaginary cutoff and then by Abel convergence. Thus these symbols are related to the finite-character values behind the period law (K4) in
[The / build/sections/04-siegel.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-two-primary-Birch-Swinnerton-Dyer-formula-in-Selmer-corank-at-most-one-October-6-2026/build/sections/04-siegel.tex).
A Gauss factor is present here. The symbols are not being identified with the local dual-exponential measure without that factor.

A different operation recovers the complex leading term. For primes $`q\nmid N`$, define
```math
A_q(m)=\frac1q\sum_{a\in G_q}S(a/q)e(-ma/q),\qquad
 W_r(y)=\frac1{r!}\int_y^\infty e^{-u}\log^r(u/y)\,du,
 \qquad Q=\frac{\sqrt N}{2\pi}.
```
Then for every fixed $`\epsilon>0`$
```math
\mathcal L_q(\Theta_q):=4\sum_{m\ge1}W_r(m/Q)A_q(m)
 =\frac{L^{(r)}(E,1)}{r!\Omega_E}+O_{E,r,\epsilon}(q^{-1/4+\epsilon}). \tag{1}
```
All coefficients in this real linear functional are explicit. For rank two the left side uses precisely the second logarithmic moment in the integral defining $`W_2`$.

## Proof of (1)

For each invertible $`a\bmod q`$, choose integers $`A,C`$ with $`Aq-NaC=1`$. The matrix $`\left(\begin{smallmatrix}A&a\\NC&q\end{smallmatrix}\right)`$ followed on the right by the Fricke matrix sends $`\infty`$ to $`a/q`$, and sends $`C/q+i/(Nq^2Y)`$ to $`a/q+iY`$. Hence
```math
F(a/q)=F(a/q+iY)-\varepsilon_N F(C/q+i/(Nq^2Y)),
 \qquad C\equiv-\overline{Na}\pmod q,
```
where $`\varepsilon_N`$ is the Fricke eigenvalue. In particular $`F(a/q)\ll_E\log(2q)`$ by taking $`Y=1/q`$ and using boundedness of $`y|f(x+iy)|`$ and exponential decay at infinity. The same bound holds at all reduced denominators prime to $`N`$.

Now take $`Y=q^{-3/2}`$ and $`1\le m\le q/2`$. In the first term, additive Fourier summation over the nonzero residues selects the frequencies $`n\equiv m\pmod q`$ and subtracts $`F(iY)/q`$. The main term is $`a_m e^{-2\pi mY}/m`$. By the Hasse–Hecke estimate $`|a_n|\le d(n)\sqrt n`$, the other terms are bounded by
```math
\ll_\epsilon \sum_{h\ge1}(hq)^{-1/2+\epsilon}e^{-c h/\sqrt q}
 \ll_\epsilon q^{-1/4+2\epsilon}.
```
For frequency $`-m`$ the same bound applies without a main term. For the Fricke contribution the inner sum is a Kloosterman sum divided by $`q`$, of size at most $`2/\sqrt q`$ by the Weil bound, since $`m\ne0\pmod q`$. Thus the total is
```math
\ll_{E,\epsilon} q^{-1/2}\sum_{n\ge1} n^{-1/2+\epsilon}
                         e^{-2\pi n/(N\sqrt q)}
 \ll_{E,\epsilon} q^{-1/4+\epsilon}.
```
Replacing $`e^{-2\pi mY}`$ by 1 is harmless in this range. Averaging the two signs, then renaming the small exponent, gives uniformly for $`1\le |m|\le q/2`$
```math
A_q(m)=\frac{a_{|m|}}{2|m|\Omega_E}+O_{E,\epsilon}(q^{-1/4+\epsilon}). \tag{2}
```

Write $`\Lambda(s)=Q^s\Gamma(s)L(E,s)`$. Shift the integral of $`\Lambda(1+z)z^{-r-1}`$ from $`\Re z=2`$ to $`\Re z=-2`$. The functional sign is $`(-1)^r`$, so the shifted integral is minus the original. The residue at zero is $`Q L^{(r)}(E,1)/r!`$ since all lower derivatives vanish. Mellin inversion or integration of the gamma kernel gives
```math
\frac{L^{(r)}(E,1)}{r!}=2\sum_{m\ge1}\frac{a_m}m W_r(m/Q).
```
Equation (2) proves (1), since $`W_r`$ decays exponentially and the remaining symbols are bounded by $`O_E(\log(2q))`$.

## A kernel of multiplicative tests

Fix any nonnegative integer $`R`$ and any finite set of primes $`S_0`$, including primes where a genuine cyclotomic variable is to be retained. There is a coherent family of integral group-ring operators $`D_M`$ with the following properties.

* The operators commute with all natural projections between conductors, multiplication by group-ring elements, and inversion. They therefore preserve all linear distribution identities made from these operations, including the good-prime Hecke norm relations and inversion with a translating group element.
* For every $`M`$, $`D_M\Theta_M`$ lies in the $`(R+1)`$st augmentation power after clearing the common fixed denominator. Perturbing $`\Theta_M`$ by this term changes none of its multiplicative jets through order $`R`$ in the integral augmentation quotient.
* For any fixed finite abelian quotient order bound, this perturbation projects to **zero exactly** once all conductor primes outside $`S_0`$ tend to infinity. The conductor supported on $`S_0`$ can be arbitrary. Consequently all fixed finite-group tests and all fixed Artin reductions of the usual moving tame group-ring towers are eventually unchanged.
* The perturbed arrays retain bounded denominators, evenness and logarithmic growth. Yet for an integer $`h>R/2`$,
```math
\mathcal L_q(D_q\Theta_q)=
 \binom{2h}{h}\frac{L^{(r)}(E,1)}{r!\Omega_E}
 +O_{E,h,r,\epsilon}(q^{-1/4+\epsilon}). \tag{3}
```
Here $`D_q`$ denotes the group-ring operator at conductor $`q`$, unrelated to the local Euler factors in the twist note. Thus the same finite tests, and even the same entire limits on the indicated tame towers, admit different real extractions among these arrays.

**Construction.** Choose a profinite unit $`g`$ with $`g_p=1`$ for $`p\in S_0`$. At each sufficiently large remaining prime $`q`$, put $`b_q=\lfloor\log\log q\rfloor!`$, and choose $`g_q`$ to be a $`b_q`$th power in $`\mathbb Z_q^\times`$ such that
```math
|m g_q^j|_q\ge\sqrt q
   \qquad(1\le m\le q^{1/4},\quad 1\le |j|\le h). \tag{4}
```
Here $`|u|_q`$ denotes the absolute value of the least signed residue modulo $`q`$, not a valuation. This is possible because the subgroup of powers in the residue field has at least $`(q-1)/b_q=q^{1-o(1)}`$ elements. For each $`m,j`$ the number of residues violating the inequality is at most $`2|j|\lceil\sqrt q\rceil`$, by the degree bound for each target value. The total excluded is $`O_h(q^{3/4})`$. Lift a chosen root before taking the power to obtain the local unit. At exceptional small primes take one. Now set
```math
D_M=(2-[g]-[g]^{-1})^h
     =(-1)^h[g]^{-h}([g]-1)^{2h}\quad\text{in }\mathbb Z[G_M].
```
The projection, symmetry and augmentation assertions follow directly. Every fixed integer eventually divides $`b_q`$, so the image of $`g`$ in any quotient of bounded order on the indicated conductors is trivial. For a fixed prime $`p`$ and a fixed Artin reduction of a power series over $`\mathbb Z_p`$ at the augmentation, each group-like generator $`1+v`$ has bounded $`p`$-power order in that reduction. This proves the statement on moving tame limits. The number and size of the coefficients of the operator are bounded in terms of $`h`$ alone.

For (3), the coefficient of the identity in the Laurent polynomial $`(2-X-X^{-1})^h`$ is $`\binom{2h}{h}`$. Each other monomial replaces $`A_q(m)`$ by $`A_q(mg_q^j)`$. For $`m\le q^{1/4}`$, (2), (4) and the coefficient bound for $`a_n`$ give $`O_{E,\epsilon}(q^{-1/4+\epsilon})`$ for each such replacement. All larger $`m`$ give exponentially small tails. This proves (3).

## Scope of the obstruction

The perturbation keeps exactly the group-ring information specified above. This statement does not include division by unbounded Gauss sums, nor does it assert an invariance of Galois classes under arbitrary changes of the input. Even characters of any fixed bounded order, where the Gauss factor is applied **after** evaluation, receive exactly the same values on the moving levels. For unbounded order, the unmodified array and its perturbation need not have equal character values.

In particular the perturbed array is not asserted to come from a single weight-two modular form, or to satisfy the Manin relations linking rational fractions at different denominators. These relations are stronger than the projection and inversion laws. A proof using only the latter laws and tame moment congruences cannot read off (1) by continuity on this class of arrays. A proof exploiting the common modular parametrization and additional geometric identities remains possible. The real leading coefficient still has to be compared with the full Mordell–Weil regulator and the finite arithmetic factors.

## Which further compatibilities matter?

The same change can be made to both sides of linear reciprocity laws. Suppose $`z_M`$ is a family of classes with a $`G_M`$ action and a norm relation from $`M'`$ to $`M`$ given by a polynomial in group elements. Then $`(1+D_M)z_M`$ obeys that relation, since corestriction commutes with the projected action. If a characterwise linear period law identifies the evaluation at $`\chi`$ with a fixed factor times the symbol evaluation at $`\chi^{-1}`$, changing both families multiplies both sides by the same number. This uses $`D_M(\chi)=D_M(\chi^{-1})`$ and does not require a bound on the period factor. The new classes need not arise from the original fixed geometric symbol. This is a statement about the linear identities alone.

One can see explicitly where the construction fails to preserve genuine modular symbols. On the orbit of $`0`$ the function $`S`$ has the property
```math
S(\gamma x)-S(x)=P(\gamma)\quad(\gamma\in\Gamma_0(N)),
```
independent of $`x`$. This follows by invariance of the differential and taking real parts. The orbit consists of all reduced fractions of denominator prime to $`N`$, by the matrix construction above. Take a finite generating list $`\gamma_j`$ for $`\Gamma_0(N)`$, and include in $`S_0`$ all primes supporting the denominators of $`\gamma_j0`$. The perturbation vanishes there and at zero. If it satisfied the displayed property, its period homomorphism would vanish on the generators, so the perturbation would be zero throughout that orbit. Equation (3) rules this out.

There is another exact rigidity test under the first-moment assumptions of
[`twists.md`](twists.md). Take finitely many distinct normalized rational newforms $`f_i`$ of the same level and even sign. On the span of their plus symbols, exact evaluations at primitive quadratic characters of all sufficiently rough positive fundamental conductors determine the symbol. To prove this let a linear combination with coefficients $`b_i`$ have all those evaluations zero. Divide out the common Gauss factor. For any finite set $`P`$ of good odd primes beyond the roughness threshold, impose either local sign $`s_p=\pm1`$ at each $`p\in P`$ by a single invertible residue class. Impose class one at $`24N`$ and at all smaller primes. Apply the fixed-progression even first moment separately to each form. At primes dividing the modulus the Euler factor is twisted by the prescribed sign, since the character is constant there on the progression. All other factors are independent of the signs. Thus for every sign vector
```math
\sum_i b_i C_i\prod_{p\in P}(1-s_p a_{i,p}/p+1/p)^{-1}=0
```
with $`C_i>0`$ independent of the signs, absorbing the periods. To isolate index $`i`$, choose a distinct prime $`p_j`$ for each $`j\ne i`$ where $`a_{i,p_j}\ne a_{j,p_j}`$, possible by multiplicity one. In the two-entry sign coordinate at $`p_j`$ the corresponding vectors for $`i,j`$ are nonproportional. Apply a linear functional killing the vector for $`j`$ but not for $`i`$. Their tensor product isolates $`b_i`$, which must therefore vanish. This uses exact evaluations, not just their congruences.

## A direction-independent dyadic leading moment

Here is a further proposed deduction under the arithmetic inputs and marked determinant comparisons of §6 of
[`selmer.md`](selmer.md). Use the non-CM quotient specified there with $`r>0`$, a fixed minimal differential, fixed omitted support, square symbols of evaluation one, real invariant basis $`a`$, and fixed smoothing. All references below to the October 6 paper are in
[The / build/sections](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-two-primary-Birch-Swinnerton-Dyer-formula-in-Selmer-corank-at-most-one-October-6-2026/build/sections).

Take a prescribed prime sequence $`q_i`$ satisfying the splitting, residue-exponent and Frobenius conditions of §5, lines 34–39, with even cyclic characters $`\lambda_i`$ of orders $`2^{m_i}\to\infty`$ killing the fixed support and smoothing primes. Use the marked limits in the paper. Write $`e_*=2-\operatorname{tr}(g)\ne0`$ for the limiting Euler factor. In the chosen direction let $`B_1`$ be the rational Selmer Bockstein on the full point basis and paired dual basis. Denote by $`\Theta(v)`$ the coefficientwise limit of the $`\Theta_{q_i}`$ mapped by $`[a']\mapsto (1+v)^{\lambda_i(a')}`$, passing to a subsequence or ultrafilter as in the paper. There is a **single** scalar $`\xi_2\in\mathbb Q_2^\times`$, for the fixed data, such that
```math
[v^j]\Theta=0\quad(0\le j<r),\qquad
 [v^r]\Theta=\pm e_*\,\xi_2\det B_1,qquad
 v_2(\xi_2)=v_2\left(\frac{|\mathrm{Ш}(E)|\prod_q c_q(E)}{|E(\mathbb Q)_{\rm tors}|^2}\right). \tag{5}
```
Signs allow the orientation conventions of the source. This comparison holds even if $`\det B_1=0`$. The nonsingular-direction argument of §6 of the Selmer note ensures the scalar is detected. Only the valuation statement uses the integral volume calculation there.

**Passage to rational symbols.** Let $`Z_i`$ be the dual exponential of the smoothed Kato class after removing supplementary primes. Set $`G_i=\sum_{a'\ne0\bmod q_i}\zeta_{q_i}^{a'}(1+v)^{\lambda_i(a')}`$. Choose the character orientation in the paper's §6, lines 95–118. By the Gauss evaluation and (K4), at every character of order greater than two one has
```math
G_i Z_i=\pm d_0 c_\infty\Theta_{q_i}(v),\qquad
 d_0=\Delta_0\prod_{q\in S_f} P_q(1),\qquad c_\infty=\Omega_E/\Omega_0.
```
This identity uses only the period law, with trivial character at fixed omitted and smoothing primes. It needs no opposite-sign quadratic companion. To pass to the whole finite group ring multiply both sides by $`(1+v)^2-1`$, which kills the excluded characters. Bounded denominators hold for the symbols and dual exponential, and $`G_i`$ is integral over the unramified coefficient ring. Taking the simultaneous limits and canceling the common nonzero polynomial gives the power-series identity. Here $`G(0)=-1`$ exactly. Thus the first nonzero coefficient of one series determines that of the other with the indicated factor, without dividing any finite-character projector by an unbounded denominator.

**Fixing a scalar before choosing the direction.** Use the determinant line itself instead of a chosen free generator. On the fixed-support true cyclotomic line, the rational positive class tensor $`a\wedge z_{\rm fix}`$ is defined generically by §5, lines 432–436. Complete a prescribed tuple by the positive construction. In its completed characteristic-zero local ring at augmentation, the tensor $`a\wedge z_{\rm all}`$ is regular and nowhere zero in a neighborhood of the center. Indeed (L1) multiplies its coordinate by factors regular and nonzero there, and §7, lines 87–105, gives a unit on the non-CM branch using a positive low-rank twist.

Setting all tame variables zero retains the generic dimensions on the true cyclotomic line. The specialization statement of §3, lines 364–365, thus applies. On this line the moving singular complexes are contractible even at the characteristic-zero origin, since each limiting Frobenius-minus-one is invertible. Unramified inflation identifies determinant lines using the acyclic tensors. Under this identification the preceding tensor restricts to
```math
\pm \left(\prod_j e_j\right)(a\wedge z_{\rm fix}),\qquad
 e_j=2-\operatorname{tr}(g_j).
```
This uses the actual norm identity at §5, line 434. No generator of an integral determinant ideal is compared here. The equality on the generic line gives a nonzero regular extension of the fixed-support tensor to zero, unique because the line is torsion free.

At this origin use the determinant tensor $`Y`$ formed from the real basis, a full free point basis and its dual, and the singular vector with dual-exponential coordinate one via the Selmer triangle, exactly as in the proof of (**) of the Selmer note. Define $`\lambda`$ by the central extension $`(a\wedge z_{\rm fix})(0)=\lambda Y`$. This definition precedes the choice of any particular direction for evaluating it. With moving primes restored the same basis tensor is carried by inflation to $`Y_{\rm all}`$, because the additional local complexes are acyclic over the coefficient field at zero. The coordinate of the big central tensor in it is $`\pm\lambda\prod_j e_j`$.

**Specialization at a rank jump.** Split off the real invariant line after inverting two. At the origin the ordinary global complex has cohomology dimensions $`r,r-1`$ in degrees one and two. Indeed the singular line maps injectively to the dual point space by the nonzero logarithm, as in the Selmer note. Over the full completed rational parameter ring take a minimal model $`d`$ of size $`(r-1)\times r`$ for this ordinary complex. If $`w`$ is the coordinate of the class tensor in its determinant basis, the representing column of the ordinary class equals $`w`$ times the column of signed maximal minors of $`d`$, up to a single convention sign. This equality holds generically by exterior algebra and hence over the full ring by regularity. It survives specialization even when all those minors vanish.

On the one-variable germ append to $`d`$ the singular dual-exponential row. Such a row represents the local map because the local coefficient at two is constant on that germ. The resulting square matrix presents the Selmer fiber and vanishes at zero. Indeed the ordinary degree-one space there is compact Kummer. The cofactor identity now says the dual exponential equals $`\pm w`$ times this determinant. In central bases compatible with $`Y_{\rm all}`$ its degree-$`r`$ coefficient is $`\pm\lambda(\prod_j e_j)\det B_1`$. Equivalently any change of bases on the two sides changes the determinant and its tensor coordinate by reciprocal factors. Lower coefficients vanish. Each supplementary prime can be removed by a norm whose constant is $`e_j`$ as in §7, lines 378–388. The one-prime exponential therefore has degree-$`r`$ coefficient $`\pm e_*\lambda\det B_1`$. The Gauss comparison above proves (5) with $`\xi_2=\lambda/(d_0 c_\infty)`$. Formula (**) of the Selmer note supplies its valuation.

In rank two this gives a direction-independent scalar multiplying $`\det B_1`$ in the second multiplicative moment of rational symbols. For the real formula (1) to follow from this calculation in the intended arithmetic sense one would still need to prove rationality of the real quotient $`L^{(r)}(E,1)/(r!\Omega_E\operatorname{Reg}_E)`$ and to compare that rational number with the dyadic scalar, at least at the level of valuation, with analogous comparisons at the remaining primes. The cofactor argument does not provide such a comparison.

## Joint rigidity of leading dyadic moments

Under the hypotheses of (5), take a finite list of pairwise nonisogenous over $`\mathbb Q`$, non-CM elliptic curves in the designated quotient models, all of rank $`r>0`$. The moving order-$`r`$ dyadic moment functionals separate their $`\mathbb Q_2`$-linear span. More precisely, for every nonzero coefficient tuple $`(c_i)`$ in $`\mathbb Q_2`$ there is a single admissible prime sequence for the entire list such that
```math
\sum_i c_i [v^r]\Theta_i(v)\ne0. \tag{6}
```
Lists of newforms of different positive ranks can also be separated by the collection of orders up to the largest rank, by taking the smallest rank with a nonzero coefficient. This is a rigidity claim for a specified finite span, rather than for arbitrary arrays.

**Actual obstruction matrix.** Fix cocycles $`x_a`$ for a basis of points on one curve, let $`\beta_a`$ be their polarizations and fix primitives $`\partial k_{ab}=-\beta_a\cup x_b`$ as in §6 of the Selmer note. At a limiting Frobenius $`g`$ with Tate matrix $`T_g`$ the Bockstein entries, in the fixed duality convention, are
```math
B_{ab}(g)=\pm\left(k_{ab}(g)-\beta_a(g)T_g(T_g-1)^{-1}x_b(g)\right). \tag{7}
```
The common sign depends on the reciprocity and cup conventions. The same root basis is used for the residue exponents and the invariant map. To verify equality, use the cup with $`x_b`$ to evaluate the actual degree-two obstruction $`\lambda\cup\beta_a`$, for the tame logarithm $`\lambda`$. The undeformed lift has no changing local condition at two because $`\lambda`$ vanishes there. Use the compact cone differential $`(u,v)\mapsto(\partial u,\operatorname{res}u-\partial v)`$. At a moving prime where $`x_b=\partial w_b`$ the paired compact three-cocycle has global entry $`\lambda\cup\beta_a\cup x_b`$ and local entry $`\lambda\cup\beta_a\cup w_b`$. Subtract the boundary of $`(\lambda\cup k_{ab},0)`$. The global entry vanishes and the local entry becomes $`\lambda\cup(\beta_a\cup w_b-k_{ab})`$. At fixed places all entries are zero since the logarithm vanishes there. At supplementary primes the two remaining factors are unramified. At the prescribed prime the unramified primitive is $`w_b=(T_g-1)^{-1}x_b(g)`$, and local reciprocity evaluates the remaining term exactly as in (7). This applies to the marked limits: clear common denominators on the finite list of global cochains and local inverse Frobenius matrices, compute at growing finite precision, and use the fixed root bases as in lines 249–341 of the October paper's §7. The real term is zero rationally. This proves the actual obstruction formula rather than using only a necessary test for a lift.

**Independent variations.** Fix a normal finite splitting field containing all the residual and positive-twist data for the list. Require the candidate $`g`$ to fix this field, the cyclotomic tower and the radicals for all prescribed zero residue exponents. It can be chosen with no eigenvalue one on any Tate plane. Indeed the compact joint image projects on each individual non-CM plane onto a group containing a deep special linear subgroup, by §6, lines 188–192, of the October paper. The locus of trace two has empty interior on each such group, and the projection onto its image is open. Avoiding trace minus two and the finitely many traces of roots of unity of local degree at most two works in the same way.

Let $`J`$ be the kernel of all Tate actions intersected with the finite splitting subgroup. The simultaneous evaluations of the point bases on $`J`$ span the full direct sum of the corresponding copies of the Tate planes. The argument is §2 of [`heights.md`](heights.md), independent of its period-orbit hypothesis. The common homothety on the product kills the first cohomology of the joint image, and simplicity, scalar endomorphisms and pairwise nonisomorphism over $`G_{\mathbb Q}`$ follow from Faltings. Restricting additive evaluations to a finite-index subgroup does not change the rational span, by taking powers.

Multiplying $`g`$ by a commutator of two elements $`v,w\in J`$ preserves all the splitting, radical and Tate data. On the cyclotomic kernel the radical actions are translations. The additive evaluations vanish on the commutator, so the second term of (7) is unchanged. The first term changes, up to a common sign, by
```math
e_i(x_{ia}(v),x_{ib}(w))-e_i(x_{ia}(w),x_{ib}(v))
```
in the block for curve $`i`$, where $`e_i`$ is its Weil pairing. These shifts jointly span $`\bigoplus_i\operatorname{Sym}_r(\mathbb Q_2)`$. Indeed bilinearity allows arbitrary tuples in the span of the evaluations, and using vectors in just one or two slots extracts a diagonal or a symmetric off-diagonal elementary matrix. The diagonal factor two is retained. Choose a finite spanning list. Products of arbitrary nonnegative integral powers of these commutators realize sums of their shifts, since their degree-one evaluations vanish and their scalar evaluations add. This set of shifts is Zariski dense in the indicated direct sum, since a polynomial vanishing on every nonnegative integer tuple is zero.

For each variation Chebotarev at successively higher finite precision supplies one common sequence, with the supplementary tuples for each curve allowed to differ. The desired residue exponents are those obtained from the compatible root bases by the power-residue construction in §6, lines 225–238, of the October paper. The common sequence suffices since supplementary primes have already been removed from (5).

If (6) failed for every such sequence, the polynomial
```math
\prod_{\sigma\in\{\pm1\}^{\#\text{curves}}}
 \left(\sum_i\sigma_i c_i e_{*,i}\xi_{2,i}
                \det(B_i(g)+S_i)\right)
```
would vanish on this dense set. Here $`S_i`$ are independent symmetric matrix variables, and each $`e_{*,i}\ne0`$ is fixed since the Tate actions did not change. Taking the product permits all sign choices in (5). A polynomial ring over a field is a domain, so one factor vanishes identically. Its coefficient of the product of the $`r`$ diagonal variables of block $`i`$ is $`\sigma_i c_i e_{*,i}\xi_{2,i}`$. Every $`c_i`$ must be zero. This proves (6).

The separation argument recovers uniqueness on a known modular span. It supplies no map sending its dyadic determinant coordinate to the real height-normalized value in (1).

## The integral tensor that appears at every good prime

There is a single finite-group construction of the right side of (5) before taking the dyadic limit. Fix an integral basis $`P_1,\ldots,P_r`$ modulo torsion and rational lifts of that basis to
```math
G=\prod_E G_{\operatorname{pol}(P_i)},\qquad
 0\longrightarrow \mathbb G_m^r\longrightarrow G\longrightarrow E\longrightarrow0.
```
Here the product is over the common base $`E`$ and $`G_y`$ is the Poincaré extension of §6, lines 246–269, of the October 6 paper. Write $`Z_j\in G(\mathbb Q)`$ for the lifts, which exist by Hilbert 90. Enlarge the fixed support to include all primes of nonintegrality. These choices define the 1-motive $`[\mathbb Z^r\to G]`$ sending the $`j`$th basis vector to $`Z_j`$.

At an unexcluded prime $`q`$ let $`C=\mathbb F_q^\times`$, in additive notation, and $`H=E(\mathbb F_q)`$. The sequence
```math
0\longrightarrow C^r\longrightarrow G(\mathbb F_q)\longrightarrow H\longrightarrow0
```
is exact by Hilbert 90. Choose two cyclic direct summands of $`H`$, allowing trivial summands, with generators of orders $`d_1,d_2`$. Lift the generators to $`b_j\in G(\mathbb F_q)`$. Write
```math
d_jb_j=c_j\in C^r,\qquad
 \overline Z_i=\sum_{j=1}^2 t_{ji}b_j+u_i,\qquad u_i\in C^r.
```
Put $`d=\operatorname{diag}(d_1,d_2)`$ and use columns for $`c,u`$. The two tensors of interest are
```math
\mathcal R_q=\det\begin{pmatrix}d&t\\-c&u\end{pmatrix},
 \qquad
 \mathcal S_q=\sum_{a\in C} D S(a/q)\, a^{\otimes r}
 \qquad\text{in }C^{\otimes_{\mathbb Z}r}, \tag{8}
```
where $`D>0`$ is a common denominator. In the determinant use ordinary integer multiplication on the first two row entries and a tensor product in row order on the last $`r`$ entries in each summand. Permuting factors acts trivially on the tensor power of a cyclic group. In rank two, if $`d_1=d_2=1`$, this gives $`u_{11}\otimes u_{22}-u_{12}\otimes u_{21}`$. The full formula retains the point relations when $`H`$ is nontrivial.

**Independence and normalization.** The first tensor is independent of the finite-field presentations, for fixed original lifts $`Z_j`$. Check at each prime $`\ell\mid q-1`$ over $`\mathbb Z_\ell`$, identifying the $`\ell`$-primary part of $`C`$ with a cyclic scalar module by a chosen generator. Use any two generators of $`H_\ell`$, any two lifts, and a basis of relations whose matrix in these generators has determinant exactly $`\#H`$ in $`\mathbb Z_\ell`$. This normalization includes the prime-to-$`\ell`$ unit. It holds for $`d`$. The bottom entries are read modulo $`q-1`$.

Any two surjections $`\mathbb Z_\ell^2\to H_\ell`$ differ by a change of basis of the source. Indeed lift the columns for the second surjection through the first and adjust them by its kernel to get an invertible change modulo $`\ell`$. This is possible because the image of the kernel modulo $`\ell`$ equals the kernel of the induced surjection modulo $`\ell`$, by right exactness. For the resulting change $`U`$ of generators and change $`V`$ of relation basis the determinant is multiplied by $`\det(U)^{-1}\det(V)=1`$ by the normalization. Changing generator lifts is a bottom row shear and changing representatives of the point coordinates adds relation columns. All these operations preserve (8).

**Frobenius interpretation.** In chosen splittings the $`\ell`$-adic realization of the 1-motive has matrix
```math
\begin{pmatrix}
   \chi_\ell(g) I_r&L(g)&K(g)\\
   0&T_g&X(g)\\
   0&0&I_r
 \end{pmatrix}.
```
Here $`X`$ has the point Kummer columns, the rows of $`L`$ are $`\beta_i(g)T_g`$ and $`K`$ consists of the primitives from the chosen lift Kummer cocycles. These follow by applying the construction at §6, lines 246–269, to each extension and each lift. For arithmetic Frobenius $`g=\mathrm{Fr}_q`$, the component of $`\mathcal R_q`$ at $`\ell`$ is the reduction modulo $`q-1`$ of
```math
\det\begin{pmatrix}T_g-1&X(g)\\ L(g)&K(g)\end{pmatrix}. \tag{9}
```
The final $`r`$ rows have coefficients in $`\mathbb Z_\ell(1)`$. Use the isomorphism $`C_\ell\to\mathbb Z_\ell(1)/(q-1)`$ given by toric Kummer evaluation at arithmetic Frobenius.

Indeed finite-field Kummer gives $`G(\mathbb F_q)_\ell\simeq T_\ell G/(\mathrm{Fr}_q-1)T_\ell G`$, and likewise for $`E`$ and the torus. At finite level this follows by Lang's theorem and evaluation of a cocycle on the procyclic generator. Taking inverse limits gives the stated presentation, with the same Kummer classes by reduction. In the order elliptic plane, torus, its first two relation columns are $`\binom{T_g-1}{L(g)}`$, its other columns $`\binom0{(q-1)I_r}`$, and the point columns are $`\binom{X(g)}{K(g)}`$. Thus the first two columns already have the bottom entries with the sign of $`-c`$ in (8). The equality $`\det(T_g-1)=q+1-a_q=\#H`$ fixes precisely the unit required above. This proves (9) without an invertibility hypothesis modulo $`\ell`$.

At $`\ell^m\mid q-1`$, the toric Kummer coordinate of $`a\in C`$ is $`a^{(q-1)/\ell^m}`$, by applying Frobenius to an $`\ell^m`$th root. This is exactly the residue exponent convention in the chosen root bases. Changing the original lifts by fixed rational units has no effect after projecting by characters killing their supporting primes and the sign.

**Consequences in the marked limit.** Take the sequences in (5), using the preceding Kummer representatives. Then
```math
\lim_i\lambda_i^{\otimes r}\mathcal S_{q_i}
       =\pm D\,r!\,\xi_2\, \lim_i\lambda_i^{\otimes r}\mathcal R_{q_i}. \tag{10}
```
All limits use the marked subsequence or ultrafilter of (5). Indeed (9) is an integral polynomial in the matrices and its limiting Schur complement gives $`\pm e_*\det B_1`$ by (7). On the symbol side use $`x^r=r!\binom xr+\sum_{j<r}b_j\binom xj`$ with integral $`b_j`$, and (5). In particular the factor $`r!`$ is required for the ordinary tensor moment. Formula (9) works at every $`\ell\mid q-1`$. The analytic comparison in (10) uses the dyadic determinant argument, so (9) alone gives no assertion about the analytic comparison at other primes.

## An integral test for the rationality problem

The common tensor group in (8) does not by itself force the scalars obtained at different primes to arise from one rational number. The ambiguity persists even for integral arrays satisfying all good-prime norm relations, as follows.

Fix any $`\widehat z\in\widehat{\mathbb Z}`$, and take **arbitrary** tensors $`\mathcal R_q\in(\mathbb F_q^\times)^{\otimes r}`$ at good primes, for example (8) with zero at excluded primes. There are integral $`B_M\in\mathbb Z[G_M]`$ for all $`M`$ prime to $`N`$ such that

* $`B_M`$ lies in the $`r`$th augmentation power, is even, and satisfies the translated inversion relation $`B_M=w[-N^{-1}]B_M^\iota`$, where $`w=(-1)^r`$ and $`\iota`$ sends each group element to its inverse.
* Writing $`\pi`$ for projection to the smaller modulus and $`\nu`$ for the sum of all lifts to the larger modulus,
```math
\pi_{pM,M} B_{pM}=
 \begin{cases}
 (a_p-[p]-[p]^{-1})B_M & p\nmid M,\\
 a_pB_M-\nu_{M/p,M}B_{M/p}& p\mid M
 \end{cases}
 \quad(p\nmid N).
```
* At every prime $`q\nmid N`$,
```math
\sum_{a\in G_q} B_q(a)\,a^{\otimes r}
      =4r!\,\widehat z\,\mathcal R_q. \tag{11}
```
* The maximum coefficient is $`O_{r,\epsilon}(M^\epsilon)`$ for every $`\epsilon>0`$, uniformly bounded at prime powers. For squarefree $`M`$, the mean absolute coefficient is $`O_{r,\epsilon}(M^{-1/2+\epsilon})`$, and at primes it is $`O_r(1/q)`$.

The two symmetries and norms are those of a positive-rank plus symbol. To check the inversion sign take $`\gamma=\left(\begin{smallmatrix}A&a\\NC&M\end{smallmatrix}\right)`$ of determinant one. The period identity gives $`S(\gamma^{-1}\infty)=-S(a/M)`$ since $`S(0)=0`$. Applying the Fricke involution gives $`S(C/M)=wS(a/M)`$, with $`C\equiv-(Na)^{-1}\bmod M`$. The norms follow by summing $`S((x+j)/p)`$ over $`0\le j<p`$ and subtracting the nonunit lift when $`p\nmid M`$.

**Construction at squarefree levels.** For each $`q`$ choose a generator $`g_q`$ of $`G_q`$, write $`\mathcal R_q=z_q g_q^{\otimes r}`$, and put $`h_q=g_q^{\widehat z z_q}`$. Use compatible lifts to $`\mathbb Z_q^\times`$, with component one at all other primes. Put
```math
J_q=([h_q]-1)([g_q]-1)^{r-1}.
```
It projects to zero when $`q`$ is omitted. At any larger modulus view $`J_q`$ via its specified local units. The $`r`$th ordinary moment of $`J_q`$ at $`q`$ is $`r!\widehat z\mathcal R_q`$ by expanding the $`r`$th finite difference. Equivalently all monomials cancel except those containing each of the $`r`$ increments exactly once.

For $`p\mid M`$ let $`\widetilde p`$ be the profinite unit equal to $`p`$ away from $`p`$ and to one at $`p`$. Choose an integral group-ring element $`D_p'`$ supported on the $`p`$-coordinate, of augmentation $`a_p`$, with all coefficients of the same weak sign and differing by at most one on $`G_p`$. Its coefficients are uniformly bounded by Hasse's bound. Use the factor
```math
A_{p,1}=D_p'-[\widetilde p]-[\widetilde p]^{-1}.
```
Before symmetrization take the array
```math
B'_M=\sum_{q\mid M}J_q\prod_{\substack{p\mid M\\p\ne q}} A_{p,1}.
```
Removing a prime kills its summand and supplies exactly the required Hecke factor on all others. The $`\ell^1`$-norm is bounded by $`2^r\sum_{q\mid M}\prod_{p\mid M,\,p\ne q} (|a_p|+2)`$. This gives the squarefree mean bound since a constant to the number of distinct prime divisors is $`O_\epsilon(M^\epsilon)`$ and $`\varphi(M)=M^{1-o(1)}`$. For the maximum coefficient expand according to the three choices at each $`p`$. In each term the remaining $`D_p'`$ have disjoint coordinates and the other factors act by translation. This bounds the coefficients by $`\omega(M)C_r^{\omega(M)}`$, where $`\omega`$ counts distinct prime divisors.

**Extension to prime powers.** Regard $`A_{p,1}`$ first as a Laurent polynomial in $`X=[\widetilde p]`$ of degrees $`-1,0,1`$ with local arrays as coefficients, with $`A_{p,0}=1`$. For a distinguished prime $`q`$ in its own summand use instead $`A^\circ_{q,1}=[1]`$, $`A^\circ_{q,0}=0`$. For either choice extend each Laurent coefficient $`v_k`$ at level $`p^k`$ to the next levels by requiring for $`k\ge2`$
```math
\sum_{x\mapsto y}v_k(x)
      =a_p v_{k-1}(y)-v_{k-2}(\bar y),
       \qquad y\in G_{p^{k-1}},\quad \bar y\in G_{p^{k-2}}.
```
Here $`G_1`$ is trivial. Divide the integer on the right among the $`p`$ lifts as evenly as possible. All coefficients remain uniformly bounded. Indeed along each branch the scalar recurrence has homogeneous coefficients $`a_p/p,-1/p`$ and a rounding error of absolute value at most one. Both characteristic roots have modulus $`p^{-1/2}`$, so the impulse coefficient after $`j`$ steps has modulus at most $`(j+1)p^{-j/2}`$, uniformly summable.

Now at $`M`$ replace each factor by $`A_{p,v_p(M)}`$, multiply the $`q`$th summand by $`A^\circ_{q,v_q(M)}`$, and evaluate the Laurent variables at the specified translating units. This preserves the maximum coefficient estimate. The repeated-prime norm follows from the recurrence, since for the transfer of an array $`V`$ and any group-ring element $`U`$ one has $`U\nu(V)=\nu(\pi(U)V)`$. All other factors in a given summand project compatibly when the exponent at $`p`$ changes. The factor $`J_q`$ is retained throughout, so membership in the $`r`$th augmentation power holds at every level.

Finally apply $`(1+[-1])(1+wI_M)`$ to $`B'_M`$, where $`I_M(U)=[-N^{-1}]U^\iota`$. These operators commute with the norms since the new-prime Euler factor is invariant under inversion. Translations preserve the $`r`$th tensor moment on the $`r`$th augmentation power and inversion multiplies it by $`(-1)^r`$, proving (11).

Choosing $`\widehat z`$ with a nonrational dyadic component already gives an ambiguity detected by any sequence with a nonzero limiting determinant. The arrays can have zero real extraction by (1) at the same time, since the sum of their absolute coefficients at prime levels is bounded. In fact they cannot be a nonzero symbol of a fixed cusp form by (2) and the vanishing of every fixed additive Fourier limit. Thus this construction leaves the rationality question open **for genuine symbols**. It pinpoints why the common integral finite groups and linear norm relations are insufficient.

## Genuine Manin cycles and simultaneous integral translations

The following construction uses the actual homology of $`X=X_0(N)`$, for one non-CM elliptic curve of rank $`r>0`$ as in (5). It eliminates the varying finite regulator from a test for a common rational scalar.

Choose the symplectic basis of the full adelic Tate module using a basis of complex homology and the compatible root bases for the Weil pairings. There exist positive integers $`b,n`$ and Galois elements $`g_{\mathbf t}`$ indexed by $`\mathbf t\in\{0,1,2\}^r`$ with these properties.

1. All elements fix the required fixed finite splitting field in (5), all roots of unity and all radicals of rational numbers.
2. Their common elliptic Tate action at every prime is the same ordinary integer matrix
```math
T=\left[\begin{pmatrix}1&b\\0&1\end{pmatrix},
         \begin{pmatrix}1&0\\ b&1\end{pmatrix}\right],
 \qquad e=\det(T-1)=-b^4.
```
The brackets denote the group commutator.
3. At each coefficient prime the value of (9) on $`g_{\mathbf t}`$ has the form
```math
e\det\big(B+\delta\,2n^2\operatorname{diag}(\mathbf t)\big),
       \qquad \delta\in\{1,-1\}. \tag{12}
```
Here $`B`$ may be different at each prime. The coefficient of $`\prod t_j^2`$ in the **square** of (12) is the same integer $`e^2(2n^2)^{2r}`$ everywhere.

**Proof.** Let $`F`$ be the fixed finite normal splitting field. Serre's adelic open image theorem supplies lifts in $`G_F`$ of the two displayed unipotents for a suitable common $`b`$. The lifts fix the roots of unity by the Weil pairing. Their commutator $`g_{\mathbf 0}`$ fixes every rational radical because those radical actions are translations on the cyclotomic kernel. Its trace is $`2+b^4`$.

Let $`J`$ be the kernel of the full adelic elliptic Tate action in $`G_\mathbb Q`$. The image of the simultaneous Kummer evaluations on $`J\cap G_F`$ contains $`n(\widehat{\mathbb Z}^{\,2})^r`$ for some $`n>0`$. Here are details to ensure the integer $`n`$ works at all primes. On $`J`$ the evaluations are additive, their image is compact and stable under the full Tate image. At each prime $`\ell`$ the rational span is full. Indeed a central homothety in the adelic image acting nontrivially at $`\ell`$ kills $`H^1`$ with rational Tate coefficients, by the central scalar argument. Restriction to $`J`$ therefore detects the independent Kummer classes of the point basis. A proper invariant span would give a scalar linear relation, by simplicity and scalar endomorphisms of the plane under an open subgroup. For all sufficiently large $`\ell`$, the same proof works modulo $`\ell`$ using the independent central element $`-1`$ at $`\ell`$, the full residual image, and Kummer injection of $`E(\mathbb Q)/\ell E(\mathbb Q)`$. Thus at these primes the integral projection is full by Nakayama. A closed additive subgroup is stable under $`\widehat{\mathbb Z}`$ by continuity, and hence equals the product of its projections, by the coordinate idempotents and closedness. Restricting to $`J\cap G_F`$ costs only a finite index.

For each slot $`j`$ take $`v_j,w_j\in J\cap G_F`$ whose evaluations vanish off that slot and are $`n`$ times the first and second symplectic vector there. On their commutator $`h_j`$ the blocks $`X,L`$ vanish. The upper-right block $`K`$ has a single entry $`\delta\,2n^2`$ at $`(j,j)`$, by the Weil commutator calculation after (7). Products of these commutators add the upper-right blocks. Put $`g_{\mathbf t}=g_{\mathbf0}\prod_j h_j^{t_j}`$. This changes only $`K`$ in (9), and the Schur complement gives (12). In particular the offset $`B`$ requires no rationality assumption.

**Finite realization.** Let $`m_i=i!`$. At each tuple choose a prime $`q_{i,\mathbf t}\to\infty`$ by Chebotarev, with a Frobenius lift agreeing with $`g_{\mathbf t}`$ on the 1-motive modulo $`m_i`$, the fixed splitting field, $`\mu_{2m_i}`$, and the $`m_i`$th roots of the first $`i`$ primes and all fixed rational data. This uses only finite normal extensions at each step. Define $`\lambda_{i,\mathbf t}`$ by the residue power $`(q_{i,\mathbf t}-1)/m_i`$ in the compatible root basis. These are even surjections to $`\mathbb Z/m_i`$. In the following sums write simply $`q,\lambda`$ for the prime and exponent at that index. Let
```math
R_{i,\mathbf t}=\lambda^{\otimes r}\mathcal R_q,\qquad
  C_{i,\mathbf t}=\sum_{a\in G_q} \lambda(a)^r\,\{0,a/q\}
              \in H_1(X,\mathbb Z)\otimes\mathbb Z/m_i.
```
Each path is a loop on $`X`$ because the two cusps belong to the same orbit. The cycles can be evaluated by ordinary Manin symbols, decomposing each path by the Euclidean algorithm. Enlarge $`D`$ once so the functional
```math
\sigma(\gamma)=\frac{D}{\Omega_E}\operatorname{Re}
                               \int_\gamma 2\pi i f(z)\,dz
```
is integral on homology. Such a denominator exists by the modular parametrization. Then $`\sigma(C_{i,\mathbf t})=\lambda^{\otimes r}\mathcal S_q`$, using $`S(0)=0`$.

Put $`\epsilon(\mathbf t)=(-2)^{\#\{j:t_j=1\}}`$ and form the genuine integral cycle test
```math
H_i=\sum_{\mathbf t}\epsilon(\mathbf t)\, C_{i,\mathbf t}\otimes C_{i,\mathbf t},
 \qquad U_i=(\sigma\otimes\sigma)(H_i)\in\mathbb Z/m_i.
```
The corresponding regulator test obeys the exact congruence
```math
\sum_{\mathbf t}\epsilon(\mathbf t) R_{i,\mathbf t}^2
      =2^r e^2 (2n^2)^{2r}\pmod {m_i}. \tag{13}
```
Indeed by (9) the finite values are the reductions of an integral determinant at each coefficient prime, even when a Schur complement involves denominators. The mixed second difference extracts $`2^r`$ times the coefficient of $`\prod t_j^2`$ in the square, since each individual degree is at most two. Equation (13) works before taking any limit.

Pass to a cofinal subsequence along which the residues $`U_i`$ stabilize at each finite modulus, giving $`U\in\widehat{\mathbb Z}`$. By (10) the dyadic component satisfies
```math
U_{(2)}=A\,\xi_2^2,\qquad
        A=2^r e^2(2n^2)^{2r}(D\,r!)^2\in\mathbb Z_{>0}. \tag{14}
```
Here $`U_{(2)}`$ denotes the dyadic component of $`U`$. Squaring removes every orientation sign. A comparison of type (10) at any other prime gives (14) for its component, with precisely the same integer $`A`$.

## An exact alternative for the resulting residues

For any $`U\in\widehat{\mathbb Z}`$, consider all limit points on $`\mathbb R/\mathbb Z`$ of
```math
\frac{U\bmod m}{m}
```
along sequences of positive integers $`m`$ eventually divisible by every fixed integer. Either $`U\in\mathbb Z`$ and the limit set is $`\{0\}`$, or the limit set is the entire circle.

To prove this let $`K`$ be that limit set, a nonempty compact set by intersecting the closures for all multiples of $`j!`$. It is stable under multiplication by every positive integer $`d`$, by passing from $`m`$ to $`m/d`$. If it is proper, it contains no irrational point by density of irrational rotations, and no rational points with unbounded denominators since their multiples give arbitrarily fine grids. Thus some $`d`$ kills $`K`$. It follows that the least signed residue of $`dU`$ has absolute value $`<m/3`$ at every multiple $`m`$ of some fixed $`M`$. Otherwise a sequence of violating multiples of $`j!`$ contradicts $`dK=0`$. At $`m`$ and $`2m`$ these signed residues must agree, since their difference is divisible by $`m`$ and has absolute value $`<m`$. For each $`u\ge1`$ the residues at $`Mu2^j`$ are therefore a constant ordinary integer. All these constants agree in $`\mathbb Z_2`$ and hence in $`\mathbb Z`$. This proves $`dU\in\mathbb Z`$, and the integrality of $`U`$ at every prime gives $`U\in\mathbb Z`$.

This alternative is a genuine-symbol test. Every limiting fraction above is obtained along reductions of the $`H_i`$, by choosing $`i`$ sufficiently large for each $`m`$ that $`m\mid m_i`$ and $`U_i\equiv U\bmod m`$. The reductions of the exponents are exactly the order-$`m`$ residue exponents. Thus excluding **any one open arc** uniformly on these cofinal reductions would force $`U\in\mathbb Z`$.

If (14) holds at every prime and such an arc is excluded, then $`U/A`$ is a nonzero rational number square in every $`\mathbb Q_p`$. All its valuations are even, and a negative rational with all valuations even fails to be a square at three. Hence $`U/A`$ is the square of a positive rational, and all the $`\xi_p`$ agree with that rational up to sign. This conclusion concerns the arithmetic scalars. It would still require an independent evaluation of the archimedean leading term. I have no proof of the arc exclusion for the genuine cycles.

## Scope of the odd-prime component of (14)

Here is a proposed extension using the generic line comparison in the October 7 paper. The paper imposes a low-rank hypothesis at the start of §5. I am using the arguments of the indicated sublemmas under changed hypotheses, without assuming that its stated theorem covers higher rank. The source files in this section are in
[exact-low / build/sections](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections).

Assume the marked complexes and the generic line arguments of §5 for the non-CM quotient, plus finite Sha and the stated positive rank $`r`$. The quotient of §5, lines 31–39, is the same quotient by geometric cusp images used above. For each fixed odd $`p`$ there is a scalar $`\xi_p\in\mathbb Q_p`$, possibly zero, giving (10) and (14) at $`p`$. This calculation needs no unit assertion.

* Add the prescribed sequence to an auxiliary rational tuple of §4, lines 42–79. Its exponents at the finite list of fixed places are zero and the other entries can supply the independent vectors. Its Tate trace $`2+b^4`$ avoids two. The extra character conditions referring to the imaginary base are absent over $`\mathbb Q`$. For each fixed $`p`$ only a finite list of support primes, smoothing integers and model exceptions has to be killed, which holds eventually by construction.
* In §5, lines 428–635, only the first two settings of the line comparison are needed. Their local invariant check uses the independent exponents and trace condition. The detection and switching proof uses irreducibility, bounded torsion over the abelian layers, the opposite local conditions and $`h=1+h^*`$ for the unrestricted global problem. This Euler characteristic is independent of the dimension of the compact group of points. The nonzero generic class on the fixed true cyclotomic line is supplied by finite-character nonvanishing at lines 645–654. Adding the tame support preserves the generic line and gives the norm multiple $`\prod_j e_j`$ of that class by lines 655–662. None of these steps calls for a nonzero class at augmentation.
* The resulting generic tensor has no pole at a height-one prime contained in the characteristic-zero augmentation ideal. Indeed $`p,\Delta,D_q,P_q`$ all have nonzero constant term in characteristic zero, so the first setting treats every such prime. The localization there is regular and factorial, hence the tensor is regular at the origin, including after completion. This avoids the vertical and fixed-divisor steps. Restriction to the true cyclotomic line gives a unique central tensor independent of the prescribed direction after cancelling the norm multiples, by the generic identification and acyclic moving local complexes. This tensor can be zero.
* Use the ordinary Selmer basis and dual bases and the same singular coordinate as before. There is no positive real basis factor at odd $`p`$. The central ordinary complex has cohomology dimensions $`r,r-1`$ because the singular line maps injectively to the dual of the compact points by the local logarithm. Thus the same cofactor proof applies, including at singular directions. Equation (7) uses the local cup calculation at §5, lines 936–956, entry by entry, with the cone proof above replacing the one-dimensional logarithm ratio. The split local dual-exponential lattice and finite-character identity are at lines 910–922. Gauss multiplication and passage to the power series therefore give (10) with $`\xi_p`$ equal to the central tensor coordinate divided by $`d_0 c_\infty`$, where $`c_\infty=\Omega_E/\Omega_0`$ is retained even at odd primes. If period signs are fixed only characterwise, square the finite identity before killing the excluded characters and passing to the limit. Equality of squares in the resulting power-series domain implies equality up to one sign, at two as well.

On these assumptions (14) holds simultaneously, since the argument applies for each fixed coefficient prime to the same factorial sequence. In particular all accumulation points of $`U_i`$ agree and the projected sequence converges in the profinite sense. The height-one argument alone gives neither nonvanishing at odd primes nor a comparison with the real leading term.

## Simultaneously prescribing genuine summands

The following result concerns the individual terms in the actual Manin cycle $`C_{i,\mathbf t}`$. It is independent of the October determinant arguments. Fix a stage, $`m=m_i`$, a tuple $`\mathbf t`$, and the finite normal field $`F_i`$ used in its Chebotarev prescription. We may include $`\mu_N`$ in $`F_i`$. Write $`\Gamma=\Gamma_0(N)`$, $`P(\gamma)=\{0,\gamma0\}`$, and
```math
L=P(\Gamma_1(N))\subset H_1(X,\mathbb Z).
```
This lattice contains $`\varphi(N)H_1(X,\mathbb Z)`$. It is also a necessary restriction on the individual loops when $`q\equiv1\bmod N`$, by the second column of the matrix taking $`0`$ to $`A/q`$.

Choose **any finite list** $`Y_1,\ldots,Y_k\in L`$ and **any** exponents $`u_1,\ldots,u_k\in\mathbb Z/m`$. There are arbitrarily large primes $`q`$ satisfying the prescribed action of $`g_{\mathbf t}`$ on $`F_i`$, with pairwise distinct numerators $`A_j\bmod q`$, such that
```math
\{0,A_j/q\}=Y_j,\qquad
             \lambda(A_j)=u_j\pmod m \qquad (1\le j\le k). \tag{15}
```
The homology equality is integral. The list can change at each stage. In particular the weighted summands can have arbitrary profinite limits in $`L\otimes\widehat{\mathbb Z}`$ by choosing exponents one and suitable integral representatives. The primes can be far larger than the prescribed lists. No conclusion about the sum over *all* residues follows from (15).

**Congruence control of a loop.** The map $`P`$ is a surjective homomorphism to compact homology. Concatenation proves additivity, and any loop can be moved off the cusps and elliptic points, lifted from an interior base point and then connected to the cusp on both sides by cancelling paths. Parabolics map to zero, as is also seen by changing base point to the fixed cusp. Taking $`\varphi(N)`$th powers in $`\Gamma`$ proves the asserted containment in $`L`$.

For every $`M`$ divisible by $`N`$ and $`Y\in L`$, one may take $`\gamma\equiv1\bmod M`$ with $`P(\gamma)=Y`$. Indeed the inverse modulo $`M`$ of a preimage in $`\Gamma_1(N)`$ is a product of upper unipotents and lower unipotents with lower entry divisible by $`N`$. Check this at each prime power using the Chinese remainder theorem for the entries. Away from $`N`$ use elementary generation. At a prime dividing $`N`$ eliminate the off-diagonal entries with the upper-left unit as pivot. For the remaining diagonal use, with upper and lower unipotents denoted by $`U,V`$,
```math
\operatorname{diag}(a,a^{-1})
       =U(1)V(a-1)U(-a^{-1})V(-a(a-1)),
       \qquad a\equiv1\bmod N
```
in the corresponding local quotient. Lifting this product to parabolics does not change the homology class.

**Parity control.** Take $`M`$ divisible by $`8mN`$ and by the conductor of $`F_i\cap\mathbb Q^{\rm ab}`$. Write
```math
\gamma_j=\begin{pmatrix}a_j&b_j\\c_j&d_j\end{pmatrix}
          \equiv1\bmod M,\qquad P(\gamma_j)=Y_j.
```
We may change the entries by left multiplication by $`U(Mt),V(Mt)`$ with arbitrary integers $`t`$. Dropping the subscript, first arrange $`a,c>0`$. When $`m`$ is even, we can arrange in addition that the Kronecker symbol
```math
J(a,c)=\left(\frac{a}{|c|}\right)
                             =(-1)^{u_j}.
```
Indeed for $`a\equiv1\bmod 8`$ and $`c\ne0`$, quadratic reciprocity gives $`J(a,c)=(|c|/|a|)`$, including negative $`a`$. The factor at two is one. Changing $`a`$ by a multiple of $`Mc`$ preserves $`J`$. Changing $`c`$ by a multiple of $`Ma`$ preserves it when $`a>0`$. When $`a<0`$ it flips the sign exactly when $`c`$ changes sign, since then $`|a|\equiv3\bmod4`$. To flip once and return to positive entries, successively change the signs of $`c,a,c,a`$ by these four permitted operations.

**Independent prime divisors.** Work successively through the list. Choose a fresh prime $`s_j\equiv-1\bmod 2m`$ unramified in $`F_i`$ and prime to $`Ma_j`$ and the earlier $`c_\ell`$, by Dirichlet's theorem. Using $`V(Mt)`$ arrange $`c_j>0`$ with $`v_{s_j}(c_j)=1`$ and
```math
(c_j/M,M\prod_{\ell< j}c_\ell)=1 .
```
Indeed $`c_j/M`$ changes by $`ta_j`$. At any prime dividing $`a_j`$ the required nondivisibility already holds, and the other conditions are ordinary congruences or exclusions at distinct primes. Since $`a_j>0`$ the parity sign is unchanged. In particular $`(c_j,c_\ell)=M`$ for distinct indices.

**Choosing the common denominator.** Let $`C`$ be the least common multiple of the $`c_j`$. There is a unit $`d\bmod C`$ equal to $`d_j\bmod c_j`$ for every $`j`$, since all $`d_j\equiv1\bmod M`$. The action of $`g_{\mathbf t}`$ on $`F_i`$ extends to $`B=F_i\mathbb Q(\zeta_C)`$ with exponent $`d`$ on $`\zeta_C`$. The actions agree on the intersection because $`g_{\mathbf t}`$ is a product of commutators.

Put $`B'=B(c_1^{1/m},\ldots,c_k^{1/m})`$. On the radicals, the image of $`\operatorname{Gal}(B'/B)`$ in $`(\mathbb Z/m)^k`$ contains $`2(\mathbb Z/m)^k`$. Indeed at $`s_j`$ the ramification index of $`B`$ is $`s_j-1`$, and adjoining the other radicals is unramified there because their radicands and $`m`$ are units. The valuation of $`c_j^{1/m}`$ forces the inertia order at $`s_j`$ over $`B`$ to be divisible by $`m/\gcd(m,s_j-1)`$. This inertia acts only in slot $`j`$, and $`\gcd(m,s_j-1)\le2`$.

For even $`m`$, the parity of the exponent on $`c_j^{1/m}`$ of any extension of the prescribed action to $`B'`$ is determined by $`J(a_j,c_j)`$. To see this realize the extension by a Frobenius lift at a prime $`q`$ by Chebotarev. Then $`q\equiv1\bmod8`$, $`q\equiv d_j\bmod c_j`$, and the sign on $`\sqrt{c_j}`$ is
```math
\left(\frac{c_j}{q}\right)
           =\left(\frac{q}{c_j}\right)
           =\left(\frac{d_j}{c_j}\right)
           =\left(\frac{a_j}{c_j}\right),
```
using $`a_jd_j\equiv1\bmod c_j`$. This is the desired parity. For odd $`m`$ the relative image is already full. Thus in either case we can prescribe exponents $`-u_j`$ on all radicals.

Chebotarev gives arbitrarily large primes $`q`$ and Frobenius lifts realizing this action. Put $`t_j=(q-d_j)/c_j\in\mathbb Z`$. The matrix $`\gamma_j U(t_j)`$ has second column $`(A_j,q)^t`$ where $`A_j=a_jt_j+b_j`$, and retains its loop class. Since $`c_jA_j=a_jq-1`$ and the residue exponent is even, $`\lambda(A_j)=-\lambda(c_j)=u_j`$. Taking $`q>\max c_j`$ gives distinct numerators modulo $`q`$ by the same identity and the distinct prime divisors. Reducing each numerator by an upper parabolic does not change its homology class. This proves (15).

Thus the full genuine test may have restrictions arising from cancellation among paths or from the distribution of the entire list. No such restriction follows from the allowed values of any prescribed finite set of individual summands at unspecified numerators.

## The precise Kato specialization of a fixed Manin pair

This calculation concerns the fixed Siegel-unit classes in
[`sharifi.md`](sharifi.md)
and the real regulator in
[`symbol-regulator.md`](symbol-regulator.md).
Use the modular parametrization through $`X_0(N)`$, pulled back to $`X_1(N)`$. Multiply the map to the elliptic quotient by a fixed integer so that all cusps map to zero. We use unnormalized transfers throughout this calculation. Fixed rational multiples for the parametrization and diamond descent can be restored at the end.

Let $`R`$ be the universal point of order $`N`$ on a variable elliptic curve $`A`$. Fix $`u,v`$ both nonzero modulo $`N`$ with $`(u,v,N)=1`$, and $`P=uR,\ Q=vR`$. Use smoothed units $`{}_cg_P,{}_dg_Q`$ with $`c,d\equiv1\bmod N`$, prime to $`6Np`$. Denote by $`b_{p}(u,v)`$ the elliptic projection of their ordinary étale cup. Its coefficient group is
```math
H^1(\mathbb Q,T_p E(1)),\qquad
              T_p E=H^1(\bar E,\mathbb Z_p)(1).
```
Indeed the cup has twist two. The affine open has zero geometric degree-two cohomology, so take the arithmetic edge and apply the relative map of the October 7 paper, §5, lines 44–72, or its dyadic counterpart. Projecting a compact symbol by this map agrees with ordinary elliptic pushforward by functoriality. Unsmoothing this fixed pair divides by $`(c^2-1)(d^2-1)`$ in the rationalization.

Here is an integral family realizing that cup. At depth $`j\ge1`$ take **all** $`p^j`$-division pairs $`P_j,Q_j`$ of $`P,Q`$ satisfying
```math
\eta_j=e_{Np^j}(P_j,Q_j)
                    \text{ has order exactly }p^j.
```
The order divides $`p^j`$ by compatibility and $`e_N(P,Q)=1`$. Take the trace of the cup of the two smoothed units at $`P_j,Q_j`$, with coefficient $`\eta_j^\vee`$ sending $`\eta_j`$ to one. Retain its root label in the group ring of $`(\mathbb Z/p^j)^\times`$. Call the projected limit $`Z^\parallel_{u,v}`$, with the coefficient at this stage reduced modulo $`p^j`$. At the next level every lift of an allowed pair is allowed because the root maps by the $`p`$th power. The fibers are Cartesian and distribution for the units gives compatibility. This is the inverse-limit cohomology convention of (K1) in the October 6 paper. All these operations can be performed before the elliptic push.

Evaluate by the cyclotomic character, meaning that the summand labelled by $`\eta_j=\zeta_{p^j}^{a}`$ receives $`a\zeta_{p^j}`$ in additive notation in the Tate line. This cancels $`\eta_j^\vee`$ exactly. Then
```math
\operatorname{ev}_{\rm cyc} Z^\parallel_{u,v}
     =
 \begin{cases}
   (1-a_p+p)b_p(u,v)& p\nmid N,\\
   (1-a_p)b_p(u,v)&p\mid N .
 \end{cases} \tag{16}
```
It suffices at every coefficient precision to trace the untwisted cup down to depth one, by the Cartesian compatibility. When $`p\nmid N`$, the allowed pairs have independent $`p`$-parts. Inclusion-exclusion on the lines of $`A[p]`$ gives the original cup minus the $`p+1`$ line terms plus $`p`$ times the double prime-to-$`p`$ lift. The sum of line terms acts by $`T_p`$, and the final diamond acts trivially on the elliptic projection. This is the ordinary-cup version of §4, lines 487–525, of the October 6 paper, with no inverse-root scalars left.

For $`p\mid N`$, choose $`pT=R`$ and write $`P_1=uT+X,\ Q_1=vT+Y`$ with $`X,Y\in A[p]`$. Then
```math
e_{Np}(P_1,Q_1)=e_p(NT,uY-vX)
```
since $`e_p(X,Y)^N=1`$. The excluded pairs have $`uY-vX\in\langle R\rangle[p]`$. On quotienting by this line, their images have the form $`uR',vR'`$ for a unique $`N`$-torsion point $`R'`$ mapping to $`R`$ under the dual isogeny. Indeed the images are killed by $`N`$, satisfy the linear relation, and $`u,v`$ generate the unit ideal modulo $`N`$. All preimages in these fibers occur. Distribution gives the ordinary cup on this quotient. In reverse these data are the degree-$`p`$ isogenies with kernel disjoint from the new marked cyclic subgroup. Thus the excluded sum acts by $`U_p`$ on the elliptic push, as in §4, lines 558–569. This proves (16), allowing zero at split multiplicative reduction.

**Conversion to the square Kato system.** In the source square-order construction take $`M=Np^j`$ and mark row $`l=(-v,u)\bmod N`$, lifted to a primitive row. Project the root to its $`p^j`$th-order coordinate by raising to $`N`$. Write $`Z^{\rm sq}_l`$ for this Kato family with both cyclotomic parity branches retained. In the convention weighting a root raised to $`\ell`$ by the group element $`[\ell]`$, the proposed comparison is
```math
Z^{\rm sq}_l
      =\varepsilon_N
       \prod_{\ell\mid N,\ \ell\ne p}
           \left(1-\frac{a_\ell[\ell]}{\ell}\right)
              Z^\parallel_{u,v},                                   \tag{17}
```
where $`\varepsilon_N`$ is the Fricke eigenvalue. Use the same ordering of the two cup factors and the same Weil pairing on each side. Equality is meant after rational elliptic projection. The trace proof gives integral diagrams before replacing correspondences by their eigenvalues.

To verify (17), put $`C=\langle R\rangle,\ B=A/C`$ and let $`\pi:B\to A`$ be the dual isogeny, with cyclic kernel $`D`$ of order $`N`$. For a pair at depth $`j`$, lift through $`\pi`$ to $`\widetilde P,\widetilde Q`$. Every such lift is killed by $`Np^j`$ since $`[N]=\pi^\vee\pi`$ on $`B`$ and $`\pi^\vee`$ kills $`C`$. Moreover
```math
e_{Np^j}(\widetilde P,\widetilde Q)^N=\eta_j.
```
Consequently the lifts are automatically independent at $`p`$, including when $`p\mid N`$. The unconstrained sum of their symbols equals the original one by isogeny distribution. For a full independent pair the point $`p^j(-v\widetilde P+u\widetilde Q)`$ generates $`D`$. Conversely given the full pair, quotient by this marked subgroup to recover $`A`$, recover $`P_j,Q_j`$ by projection, and recover $`R`$ uniquely by the primitive row condition. This is the square-order trace with mark $`l`$, followed at level $`N`$ by the Fricke correspondence. Its inverse-root coefficient really is $`\eta_j^\vee`$, since $`e_{p^j}(N\widetilde P,N\widetilde Q)=\eta_j`$. In (K1) this equality can also be read at a finer square level before projecting back to the requested root and coefficient precision.

For each squarefree $`s\mid N`$, $`(s,p)=1`$, consider the lifts failing independence at every prime of $`s`$. This is equivalent to
```math
p^j(-v\widetilde P+u\widetilde Q)\in D[N/s].
```
Locally at $`\ell\mid s`$ the two images generate the quotient of the $`\ell`$-power torsion by $`D_\ell`$ because $`(u,v)`$ is primitive. Thus the stated linear combination generates the missing direction exactly when it generates $`D_\ell`$. Quotient now by $`D[N/s]`$, obtaining $`B_s`$ with a degree-$`s`$ isogeny $`\pi_s:B_s\to A`$. The resulting pair has $`p^j`$-multiples $`uR_s,vR_s`$ for a unique point $`R_s`$ of order $`N`$ with $`\pi_s R_s=R`$. All lifts in the fibers occur, so their sum is the cup on $`B_s`$. Conversely any such degree-$`s`$ isogeny with kernel disjoint from the marked subgroup satisfies $`\pi_s^\vee R=sR_s`$. Its dual kernel is $`C[s]`$, recovering precisely this quotient diagram. Hence the correspondence acts as $`\prod_{\ell\mid s} U_\ell`$. The downstairs root is the upstairs root raised to $`s`$, contributing $`[s]/s`$ to the inverse-root trace. Inclusion-exclusion proves (17).

In particular, at cyclotomic evaluation the extra factors in (17) are $`1-a_\ell`$. One must retain them. If a split multiplicative prime occurs, direct evaluation of the square system loses the class. Dividing out its known factors as a family, or using $`Z^\parallel`$ itself, is different from dividing its zero special value. The bad coefficient prime with $`a_p=1`$ still has the zero in (16).

**Integral bound.** Every fixed finite rational combination of the ordinary Manin cups on $`X_1(N)`$, after elliptic push, has its étale images in $`D_0^{-1}H^1(\mathbb Q,T_pE(1))`$ inside rational cohomology, for a single integer $`D_0>0`$ independent of $`p`$. Use the direct unsmoothing above, taking a second pair of smoothing integers prime to all prime divisors of the first pair where necessary. Include all fixed rational transfer and parametrization factors in $`D_0`$. Consequently if the common-class identity $`B_q(a)=S(a/q)B`$ holds in rational motivic cohomology with such a fixed combination $`B`$, the entire family has this bound multiplied only by the common modular-symbol denominator. No divisor of $`q-1`$ from the initial mean subtraction survives this identity. This bound does not imply that the resulting integral class is primitive or nonzero.

**Parity.** Changing $`u`$ to $`-u`$ negates the first lift, preserving the smoothed Siegel unit and inverting the Weil root. Its dual changes sign. Thus
```math
Z^\parallel_{-u,v}=-[-1]Z^\parallel_{u,v}.
```
Complex conjugation sends the Manin edge $`[u:v]`$ to $`[-u:v]`$ with the usual orientation $`0\to\infty`$. Its plus combination therefore lies entirely on the **odd** cyclotomic branch after inverting two. This gives the $`V_p(E)(1)`$ specialization in (16). Every evaluation in the trivial branch is zero on that same combination, including its entire cyclotomic germ. The positive BSD determinant used in (5) is on the trivial branch with coefficient $`V_p(E)`$. Formula (17) supplies no normalization of that determinant by the ordinary real regulator.

## Moving the odd branch to a quadratic twist at two and three

There is one useful way to align the branches, at the price of changing the curve carrying the $`K_2`$ class. Here is a proposed deduction subject to the marked generic-line and regularity arguments used in (5) and its odd-prime version. We also use the October full-level differential before character projection. The result is a divisibility bound on an étale image. It gives no lower bound for its real regulator.

Take $`(p,D,m)=(2,-4,2)`$ or $`(3,-3,1)`$. Let $`F`$ be in the quadratic twist class $`E^D`$, and write $`\chi=\chi_D`$. Use the designated elliptic quotients from the October construction, with an isogeny between $`F^\chi`$ and $`E`$ if needed. The characters $`\chi`$ are exactly the finite parts of the respective $`p`$-adic cyclotomic characters. Write $`\Gamma=1+p^m\mathbb Z_p`$, $`\gamma=1+p^m`$ and $`\Lambda=\mathbb Z_p[[t]]`$ with $`[\gamma]=1+t`$. Project the parallel system of $`F`$ by the group-ring map $`[a]\mapsto\chi(a)[\langle a\rangle]`$, where $`\langle a\rangle=a/\chi(a)\in\Gamma`$. Write the resulting class $`z_F(t)`$. Its center has coefficient module $`T=T_pF\otimes\chi`$, rationally isomorphic to $`V_pE`$. Its value at $`t=p^m`$ is precisely (16) for $`F`$.

Choose the same smoothing integers for the two curves, congruent to one modulo both levels and $`|D|`$. The fixed sets of omitted primes agree, since the twist changes the conductor only at $`p`$, which is already omitted. Let $`p^b`$ annihilate
```math
(T\otimes\mathbb Q_p/\mathbb Z_p)^{G_{\mathbb Q^{\rm ab}}}.
```
Such a bound exists for a non-CM curve by the open-image argument in §4, lines 527–534, of the October 6 paper. If $`T/pT`$ has no global invariants, one can use $`b=0`$ in the conclusion by the filtration argument below. Put $`k=m(r-1)`$, with $`r=\operatorname{rank} E(\mathbb Q)>0`$. Then for every smoothed pair on $`F`$,
```math
\boxed{\displaystyle
 p^b\,e_p(F)\,b_p^F(u,v)\in
       p^k H^1(\mathbb Q,T_pF(1)),\qquad
 e_p(F)=
 \begin{cases}
 1-a_p(F)+p&p\nmid N_F,\\
 1-a_p(F)&p\mid N_F .
 \end{cases}}                                                     \tag{18}
```
The assertion is informative only after accounting for $`b`$, the smoothing and the explicit local factor. It is vacuous for $`a_p(F)=1`$ in the bad case. When $`E`$ has good reduction at $`p`$, its ramified quadratic twist has additive reduction there and $`e_p(F)=1`$.

**Identification on the generic line.** Use the square system for $`F`$, with mark $`l`$ of (17). For a sufficiently ramified finite character $`\mu`$ on $`\Gamma`$, the character $`\nu=\chi\mu`$ is odd. Repeat the calculation at §4, lines 593–690, of the October 6 paper. The before-projection formula (K2) has no character restriction. Relative to (K5), a reversal of the sign convention for a determinant root can give one common sign for odd $`\nu`$. On flipping the first row for negative determinants there is now the extra sign $`\nu(-1)=-1`$. The resulting archimedean term is the **sum** of the two $`\mathcal J`$'s. If $`I=\int_0^{i\infty}(f_F|_2\xi)(z)\,dz`$, the integrals entering this sum are $`\pi\bar I`$ and $`-\pi I`$. Thus the wedge pairing gives $`\pm2\Re(A_\Pi)`$ in place of $`\pm2i\Im(A_\Pi)`$, with $`A_\Pi=2\pi i c_F I`$. Write $`\delta_\xi=s\omega_F+\bar s\bar\omega_F`$ for the relative Poincaré dual in the source. Then
```math
2\Re A_\Pi=(\bar s-s)\int_F\omega_F\wedge\bar\omega_F .
```
The period coordinate is therefore, up to sign,
```math
\Delta_\nu L^{(N_Fp)}(f_F,\nu,1)
               \frac{\delta_\xi(a_F^-)}{\int_{a_F^-}\omega_F},      \tag{19}
```
where $`a_F^-`$ is a primitive anti-invariant cycle. This repeats the full-level pairing before taking the real invariant projection. It does not assert the even-character version of (K4) at an odd character.

Transport to $`E`$ by the twist isogeny $`\psi:F\to E`$ over the quadratic field, with $`\psi^*\omega_E=\kappa\omega_F`$ and $`\psi_*a_F^-=n a_E^+`$, $`n\ne0`$. The push on differential coordinates multiplies by $`\deg(\psi)/\kappa`$, since push after pull is multiplication by the degree. In the fixed algebraic realizations the transported coefficient in (19) is the even-character coordinate for $`E`$ with symbol evaluation one, multiplied by the rational constant
```math
\pm(\deg\psi/n)\delta_\xi(a_F^-).
```
Indeed $`\kappa\int_{a_F^-}\omega_F=n\int_{a_E^+}\omega_E`$, the omitted $`L`$-series agree by twisting away from $`p`$, and the smoothing factors agree. The same calculation allows zero as the rational constant.

Both transported systems now live on the true cyclotomic line for $`E`$. Generic global degree one is one dimensional by the line argument used above. The even system is generically nonzero with nonzero dual exponential at infinitely many finite characters, by finite-support twist nonvanishing. The rational ratio on the line is the indicated constant up to sign. To see this clear its power-series denominator, discard the finitely many pivot zeros, and use (19) at the nonzero evaluations. A nonzero bounded cyclotomic power series has only finitely many finite-character zeros by Weierstrass preparation. Squaring first handles a sign ambiguity. The elliptic comparison in (17) introduces only a factor regular and nonzero at $`t=0`$, because $`1-a_\ell(F)\chi(\ell)/\ell\ne0`$ for every $`\ell\mid N_F,\ \ell\ne p`$.

**Order and integral descent.** The regular determinant argument on the true cyclotomic line expresses the ordinary class by the signed maximal minors of a minimal $`(r-1)\times r`$ differential over $`\mathbb Q_p[[t]]`$, times a regular scalar. The matrix vanishes at zero. This shows that the generic class has a representative divisible by $`t^{r-1}`$ there. The cohomology of this minimal model in degree one is a submodule of its free degree-one term, so there is no torsion ambiguity on the completed rational line. The same conclusion holds for $`z_F(t)`$ by the identification just proved. No cyclotomic height nondegeneracy assumption is required.

Suppose $`r\ge2`$ and put $`M=T\otimes\Lambda/(t^{r-1})`$, with the induced cyclotomic group action. The class modulo $`t^{r-1}`$ is torsion in $`H^1(\mathbb Q,M)`$. Its torsion is a quotient of $`(M\otimes\mathbb Q_p/\mathbb Z_p)^{G_\mathbb Q}`$. On $`G_{\mathbb Q^{\rm ab}}`$ the cyclotomic factor is trivial, so $`p^b`$ kills this group uniformly in $`r`$. If $`(T/pT)^{G_\mathbb Q}=0`$, filtration by $`t`$ gives the same vanishing for $`M/pM`$, hence zero torsion. Finally evaluation at $`t=p^m`$ modulo $`p^k`$ factors through $`M`$. Therefore the indicated multiple of (16) vanishes in cohomology modulo $`p^k`$. The coefficient exact sequence gives (18). For $`r=1`$ the assertion is just integrality.

This comparison places the $`K_2`$ image of a different curve in the same connected cyclotomic family as the higher-rank system for $`E`$. It does not identify the value at $`t=p^m`$ with the leading coefficient at $`t=0`$. Higher terms of the cyclotomic family remain present, and the original real leading coefficient is still unevaluated by this argument.

## An unsmoothed version with a residual hypothesis

There is a strengthening of (18) when $`E(\mathbb Q)[p]=0`$. Use the designated non-CM quotient for $`E`$, and take $`F`$ to be its actual quadratic twist, so the twist identification is an integral isomorphism on the Tate lattices. For $`F`$ fix any modular parametrization killing the cusps, scaling it by an integer if necessary. Use this fixed push also in (19). Assume the integral normalized determinant for $`E`$ in October 6 §5, (L1), for $`p=2`$, or the corresponding October 7 §5, (3), for $`p=3`$. At three this requires the higher-rank applicability of the integral argument, a stronger input than regularity only at the characteristic-zero origin.

Write $`b_{p,0}^F`$ for the rational étale image of the **unsmoothed** pair after the indicated push from $`X_1(N_F)`$, without a diamond average. Under these hypotheses the proposed bound is
```math
e_p(F)b_{p,0}^F(u,v)
    \in p^{m(r-1)}\operatorname{im}\!\left(
       H^1(\mathbb Q,T_pF(1))\to H^1(\mathbb Q,V_pF(1))\right).     \tag{20}
```
This avoids the smoothing loss, which can be large at two. It still allows zero.

Here is the determinant calculation. Use fixed support exactly the primes of $`pN_E`$ and infinity. By the marked specialization and norm comparisons the normalized determinant remains integral on the fixed true cyclotomic line. Indeed setting the supplementary variables to zero, the inflation triangle adds two-term local singular complexes with determinants the constants $`e_j=2-\operatorname{tr}(g_j)\ne0`$ up to units. In the inverse determinant their generic trivializations contribute $`\prod_j e_j^{-1}`$ to the coordinate, cancelling the $`\prod_j e_j`$ on the class by the norm relation. This comparison uses the integral determinant lines of the triangles, so an $`e_j`$ divisible by $`p`$ is retained on both sides before cancellation.

Over $`\Lambda`$ use the unrestricted global complex, with the ordinary positive modification at two. It has a free model in degrees one and two. For odd $`p`$ this follows from the cohomological dimension bound and vanishing of the residual invariants. At two, the positive complex is the fiber of restriction to ordinary real cochains. In the residual problem the restriction in degree two is onto by Poitou–Tate, since the dual global invariants vanish by the Weil pairing and $`E(\mathbb Q)[2]=0`$. Higher restrictions are isomorphisms. This gives the asserted amplitude by the minimal free model. At two the real basis $`a`$ gives a primitive vector of the first term, since its reduction is nonzero in real invariants and the residual global invariants vanish.

Let $`d`$ be the differential of this integral model, and $`M_i`$ its maximal minors. Its generic kernel has dimension one, or two with the positive modification. At the characteristic-zero origin the rank of the differential drops by $`r-1`$ by the central cohomology calculation above. Thus all $`M_i`$ are divisible by $`t^{r-1}`$ in $`\Lambda`$.

There is further divisibility by $`\prod_{\ell\mid N_E,\ell\ne p}D_\ell`$. To see this use the map from degree two to the sum of the degree-two local modules at these primes. It is surjective by finite Poitou–Tate and inverse limits. At finite Artin precision the dual invariants vanish by a filtration with factors $`E[p]`$. At two one can prescribe the real component zero, so the same surjection holds for the positive complex. At every height-one prime away from $`p`$ the local module at $`\ell`$ has length the order of
```math
D_\ell=\det(1-\chi_t(\mathrm{Fr}_\ell)
                     \rho_{V_pE}(\mathrm{Fr}_\ell)/\ell\mid(V_pE)_{I_\ell}),
```
with the coefficient convention of (L1) or (3). Indeed the local unramified complex ends in degree one, and the singular quotient has this two-term determinant. The length of the global cokernel of $`d`$ at that prime is at least the sum of these orders. Hence every maximal minor has at least this combined valuation. The $`D_\ell`$ are primitive in $`\Lambda`$ by the nonconstant cyclotomic exponents, and have nonzero constant terms in characteristic zero. Unique factorization gives
```math
M_i\in t^{r-1}\left(\prod_\ell D_\ell\right)\Lambda
                    \quad\text{for every }i.
```

The integral normalized determinant writes the global class, or the wedge with $`a`$, as the signed minor vector multiplied by
```math
U\,\Delta\prod_\ell P_\ell/D_\ell,\qquad U\in\Lambda .
```
This is the maximal-minor identity, applied before cancelling any nonunit pivots. The preceding divisibilities show the vector is divisible by $`t^{r-1}\Delta\prod_\ell P_\ell`$. For the wedge, contract with any integral functional taking $`a`$ to one. The resulting cocycle projects to the ordinary class because multiples of the real boundary project to zero.

On the odd twist branch, the product of factors in (17) is exactly $`\prod_\ell P_\ell`$, with $`P_\ell`$ in the orientation of the period law. At a multiplicative prime this is $`1-a_\ell(E)[\langle\ell\rangle]/\ell`$, since $`a_\ell(F)\chi(\ell)=a_\ell(E)`$. At additive primes it is one. The identification by (19) has integral constant up to sign because $`\psi`$ is an isomorphism, $`n=\pm1`$, and the relative symbol evaluation is integral. Thus the parallel system of $`F`$, transported to $`E`$, is divisible by $`t^{r-1}\Delta`$ on the true line. Equality of the classes first holds generically and then integrally. Indeed the ordinary global $`H^1`$ has no $`\Lambda`$-torsion under the residual hypothesis: for any nonzero nonunit $`h`$, the module $`T\otimes\Lambda/h`$ has no global invariants by the same Artin filtration and separatedness. The multiplication-by-$`h`$ sequence proves the assertion.

Evaluate at $`t=p^m`$. The smoothing factors become $`(c^2-1)(d^2-1)`$ by the inverse-root convention, precisely the same scalars as on the smoothed cup at the original labels. They cancel in rational cohomology, proving (20). In the notation of (2) of
[`sharifi.md`](sharifi.md),
for an integral absolute edge combination $`x`$ at level $`N_F`$ with $`\lambda_F(x)\ne0`$, this bounds the image of
```math
e_p(F)\,d_{N_F}\lambda_F(x)\,\mathfrak z_F ,
```
using the same parametrization. Here $`d_{N_F}`$ restores the unnormalized transfer. The distinction between $`E`$ and $`F`$ is essential.

## Comparing the fixed class with a Selmer determinant

Keep the assumptions of (20). Write $`c_\varphi`$ for the differential multiplier of the chosen parametrization of $`F`$ through $`X_0(N_F)`$, and use the normalization of (1)–(2) of
[`sharifi.md`](sharifi.md)
to put
```math
B_F=-\frac{\varphi_{\rm Euler}(N_F)}
                        {N_F c_\varphi}\,\mathfrak z_F .
```
Here $`\varphi_{\rm Euler}`$ denotes Euler's totient. The absolute-cycle definition of $`\mathfrak z_F`$ makes sense irrespective of the rank of $`F`$. In the companion real-regulator comparison this is the normalization multiplying $`S_F(a/q)`$.

We can identify the exact integral complex controlling the index of its étale image, including the case where an old Euler determinant specializes to zero. Let $`C`$ be the integral unrestricted true-line complex for $`E`$ used above, positive at two. For $`\ell\mid N_E`$ with $`\ell\ne p`$, take
```math
L_\ell=R\Gamma\big(\mathbb F_\ell,
           (T_pE)_{I_\ell,\rm free}(-1)\otimes\Lambda(\chi_t)\big)[-1],
    \qquad C_0=\operatorname{fib}\big(C\longrightarrow\bigoplus_\ell L_\ell\big).
```
The subscript “free” means quotient by integral torsion. The map is localization, projection to inertia degree one, then quotient by that torsion. These local conditions are specified because replacing a lattice by an isogenous one can change the resulting index.

The complex $`C_0`$ is represented by two free terms in degrees one and two. Indeed the residue-field Frobenius complexes are in those degrees. At the maximal ideal, global degree two surjects onto the local targets by Poitou–Tate as above, since the degree-two map from full local cohomology to each reduced target is surjective. For the latter assertion use inertia of $`p`$-cohomological dimension one, its degree-one coinvariant formula, and right exactness of Frobenius coinvariants. Thus the degree-three term of the fiber cancels. Over $`\Lambda`$ each $`H^1(L_\ell)`$ is zero since its square differential has nonzero determinant $`D_\ell`$. In particular $`H^1(C_0)=H^1(C)`$. Generically the local complexes are acyclic with canonical inverse determinant coordinates $`D_\ell^{-1}`$. Use compatible bases under the determinant triangle. Then the raw class coordinate on $`C_0`$ is
```math
U\,\Delta\prod_\ell P_\ell .
```
Possible integral units from basis choices are absorbed in $`U`$. This form explains why dividing by the old Euler factors is legitimate **before** specialization even at a split prime.

Let $`W(t)`$ be the signed maximal-minor vector of the differential of $`C_0`$, contracted at two as above using a functional taking $`a`$ to one. For $`s\in p\mathbb Z_p`$ define
```math
\mathcal H(s)=
 \begin{cases}
 H^1(C_0|_{t=s})/\mathbb Z_p a &p=2,\\
 H^1(C_0|_{t=s})&p=3 .
 \end{cases}
```
It embeds in ordinary global $`H^1`$ at that coefficient, since $`H^0(L_\ell|_{t=s})=0`$ and the positive-to-ordinary kernel is exactly the real line. The basis $`a`$ is unchanged because the $`\Gamma`$-character is trivial on complex conjugation. The lattice includes the real restriction condition at two. Take $`s=p^m`$ and identify the coefficient with $`T_pF(1)`$.

The proposed exact comparison in this lattice is
```math
\boxed{\displaystyle
      \frac{N_F}{4}\,e_p(F)\,\operatorname{cl}_p(B_F)
                    =\pm U(s)\,W(s).}                           \tag{21}
```
The equality uses rational cohomology for the left side, and gives an integral lift in $`\mathcal H(s)`$. The global integral $`H^1`$ has no $`p`$-torsion by the residual hypothesis. The determinant basis used to define $`U`$ is also used for $`W`$, so changes of that basis cancel.

**Factor of four.** Take an absolute rational edge combination $`x`$ with $`\lambda_F(x)\ne0`$, and apply (19) to the entire combination with common root and cup conventions. The mark row $`(-v,u)`$ is obtained from $`(u,v)`$ by right multiplication reversing the Manin edge. On the elliptic quotient the resulting anti-cycle evaluation has absolute sign convention
```math
\sum_{[u:v]} x_{u,v}\delta_{\xi_{u,v}}(a_F^-)
       =\pm 2c_\varphi\lambda_F(x).
```
Indeed the real coordinate of the pushed cycle along $`a_F^+`$ is $`\pm c_\varphi\lambda_F(x)\Omega_F/\Omega_{F,0}`$. The intersection number of the two primitive eigenvectors has absolute value two for a connected real elliptic curve and one for a disconnected one, by the two possible complex period lattices. Multiplication by $`\Omega_F/\Omega_{F,0}`$ gives two in both cases. The twist isomorphism has degree one and carries the anti-invariant primitive cycle to a primitive real cycle. Equations (17) and (19) now identify the transported **parallel** combination with
```math
\pm 2c_\varphi\lambda_F(x)\,U(t)\Delta(t)W(t)
```
in ordinary global cohomology on the line. The common product of $`P_\ell`$'s was cancelled generically. Both sides are regular on the integral line up to the fixed rational scalar of the combination, so the identity specializes there. Equation (16) and cancellation of the smoothing give the other expression for its value at $`s`$,
```math
e_p(F)d_{N_F}\lambda_F(x)\operatorname{cl}_p(\mathfrak z_F),
                     \qquad d_{N_F}=\varphi_{\rm Euler}(N_F)/2.
```
Comparing the two expressions proves (21).

**Index and congruence consequences.** Suppose $`U(s)`$ is a unit. At two the positive unit transfer of October 6 §7, lines 87–105, is a candidate input as in (5). Extra fixed good primes in that transfer can be removed on the true line by their norm factors: the norm contributes $`P_\ell`$, the acyclic singular determinant contributes $`D_\ell^{-1}`$, and the normalization contributes $`D_\ell/P_\ell`$. For three we do not infer a unit from regularity or integrality.

With this unit input the class in (21) is nonzero exactly when $`H^2(C_0|_{t=s})`$ is finite. In that case $`\mathcal H(s)`$ has rank one and the index of the class in it is the order of that degree-two group. Indeed over $`\mathbb Z_p`$ Smith reduction identifies the maximal-minor vector with a primitive basis of the top kernel wedge multiplied by the product of the nonzero pivots. At two one first removes the primitive real vector. If the differential drops rank all maximal minors are zero. This is an index in the stated cohomological lattice. It is not an evaluation of $`\#\mathrm{Ш}(E)`$.

Independently of the unit input, $`W(t)`$ is divisible by $`t^{r-1}`$, because the local determinants at zero are nonzero in characteristic zero. Thus (21) gives a direct congruence to the leading cofactor. In a fixed free degree-one model, modulo the real line at two,
```math
\frac{U(s)W(s)}{p^{m(r-1)}}
                   \equiv U(0)[t^{r-1}]W(t)\pmod {p^m}.
```
Reduction modulo $`p^m`$ makes the two differentials agree. This congruence has fixed precision. It gives no identification over $`\mathbb Q_p`$ between the specialized value and the leading cofactor at zero.

## A fixed-prime Poincaré lift and its exact reduction kernel

The denominator approximations of §§4–6 of
[`cyclotomic.md`](cyclotomic.md)
can be replaced by an actual Poincaré biextension determinant. Both the finite and the real contraction can be computed before taking a limit. This gives a direct comparison with the cyclotomic units, including a decomposition of the kernel in which the remaining equality lies. The construction applies to CM curves as well and has no coefficient-prime exclusion.

Use (8) with rational point lifts $`Z_j`$ and write $`Z_{ij}\in G_i(\mathbb Q)`$ for their components. Choose the sign of the rigidified Poincaré extension
```math
G_i\longrightarrow E
```
corresponding to $`t_{P_i}^*\mathcal O(O)\otimes\mathcal O(O)^{-1}`$, with its fiber at $`O`$ rigidified. The rational global arithmetic degree in the fiber over $`P_j`$ is then $`B_{ij}`$, the Néron–Tate pairing with diagonal convention $`B(P,P)=2\widehat h(P)`$. Indeed pull back the canonically metrized symmetric bundle $`\mathcal O(O)`$ on $`E`$ by addition, subtract its two pullbacks by the projections, and evaluate at $`(P_i,P_j)`$. This gives $`\widehat h(P_i+P_j)-\widehat h(P_i)-\widehat h(P_j)`$. Dualizing a row changes the sign for that row in the determinant and in its finite extension.

Fix a prime $`q`$ of good reduction outside the finite support of these data, $`q\nmid6N`$, and a place of $`\bar{\mathbb Q}`$ above $`q`$. Put $`C=\mathbb F_q^\times`$, $`h=\#E(\mathbb F_q)`$. In this section $`h`$ is a point count. Let $`\mathcal G_i`$ consist of algebraic points of $`G_i`$ integral at the chosen place whose reduction lies in the torus $`C`$ above the origin. Let $`K_i`$ be the kernel of reduction to the identity. Then
```math
\mathcal G_i=K_i\oplus\omega_q(C),\qquad
        K_i\otimes_{\mathbb Z}C=0,                              \tag{22}
```
where $`\omega_q`$ is the Teichmüller lift in the torus. Indeed multiplication by $`q-1`$ is bijective on the kernel by the formal inverse function theorem, or by Hensel lifting with invertible linear term. Its inverse takes algebraic points to algebraic points because multiplication by $`q-1`$ is a finite isogeny. The same argument shows that any tensor containing both a kernel and a finite factor vanishes.

**Block tensor at the chosen presentation.** Retain the generators $`b_j\in G(\mathbb F_q)`$, their orders downstairs $`d_j`$, toric relations $`c_j`$ and integer matrix $`t`$ of (8). Lift $`b_j`$ to a torsion point $`\widetilde b_j`$ killed by $`d_j(q-1)`$. These lifts exist even when $`q\mid d_j`$. Over the good model the torsion of order dividing an integer $`n`$ is finite flat, by the exact fppf sequence with end terms $`\mu_n^r`$ and $`E[n]`$. Every geometric special-fiber point of a finite flat scheme over a discrete valuation ring lifts to a geometric generic point specializing to it, for instance by going down from its local ring. Applying this to the given algebraic model yields algebraic lifts at the chosen place. Since the $`(q-1)`$-torsion has injective reduction,
```math
d_j\widetilde b_j=\omega_q(c_j),\qquad
 U_a=Z_a-\sum_j t_{ja}\widetilde b_j,\qquad
 U_{ia}\in\mathcal G_i,\quad \overline{U_{ia}}=u_{ia}.
```
The Teichmüller lift in the first equation acts componentwise.

Define $`\mathcal D_q`$ by the row-ordered tensor determinant
```math
\mathcal D_q=
 \det\nolimits_\otimes
       \begin{pmatrix}d&t\\-\omega_q(c)&U\end{pmatrix}
             \in\bigotimes_{i=1}^r\mathcal G_i .
```
For each $`Z_{ia}`$, write $`\widehat Z_{ia}`$ for any torsion lift of its reduction killed by $`h(q-1)`$, and $`Z^0_{ia}=Z_{ia}-\widehat Z_{ia}\in K_i`$. Then
```math
\boxed{\displaystyle
       \mathcal D_q=h\det\nolimits_\otimes Z^0
                       +\omega_q^{\otimes r}\mathcal R_q.}        \tag{23}
```
In particular $`\mathcal D_q`$ is independent of the presentation, the torsion lifts and the coefficient representatives, for the fixed $`Z_j`$.

To verify the identity first take $`\widehat Z_{ia}`$ equal to the corresponding component of $`\sum_jt_{ja}\widetilde b_j+\omega_q(u_a)`$. This lift has the required order bound. Project the bottom rows of the block tensor by (22). On the kernel projection the bottom left block becomes zero and the bottom right becomes $`Z^0`$, giving $`h\det_\otimes Z^0`$. The pure finite projection is precisely (8). All mixed terms vanish by (22). Changing any $`\widehat Z_{ia}`$ adds a kernel point killed by $`h(q-1)`$, hence by $`h`$, since $`q-1`$ is invertible there. This proves (23) also at anomalous primes. There is no division by $`h`$.

**The cyclotomic tensor in the same group.** Include the units $`e_a=(1-\zeta_q^a)/(1-\zeta_q)`$ in each torus. In additive notation let $`e_a^0=e_a-\omega_q(a)`$, the multiplicative quotient of the two units. With the notation of §1 of the cyclotomic note, (22) gives the companion identity
```math
\mathcal T_q=
   \sum_{a=1}^{q-1}D S(a/q)(e_a^0)^{\otimes r}
       +\omega_q^{\otimes r}\mathcal S_q .                        \tag{24}
```
Each $`e_a^0`$ has norm one from the local cyclotomic extension to $`\mathbb Q_q`$: the cyclotomic numerator and denominator have the same norm, and $`\omega_q(a)^{q-1}=1`$. Its local logarithm has trace zero. In contrast, the formal point $`Z^0_{ia}`$ has local logarithm fixed by the local Galois group, because $`Z_{ia}`$ is rational and all changes of its chosen torsion part are torsion. This observation only concerns the formal logarithms.

**One real functional on both tensors.** For each row take the real weights $`w_j`$ of $`H_q^\ast`$ for row one and $`A_q^\ast`$ otherwise, as in §3 of the cyclotomic note. Add the same constant to the weights in that row so that $`\sum_{j=1}^{q-1}w_j=1`$. This preserves all evaluations on cyclotomic units by their absolute norm one. For $`Y\in\mathcal G_i`$ choose a number field $`L`$ containing $`Y`$ and $`\mathbb Q(\zeta_q)`$. Put
```math
\mathcal A_i(Y)=
   \sum_{j=1}^{q-1}\frac{w_j}{[L:\mathbb Q(\zeta_q)]}
       \sum_{\tau:L\hookrightarrow\mathbb C,\ \tau|\mathbb Q(\zeta_q)=\sigma_j}
                      \log\|\tau Y\|_\infty
       +\sum_{v\nmid\infty}\frac{[L_v:\mathbb Q_{p(v)}]}{[L:\mathbb Q]}
                      \log\|Y\|_v .
```
Here $`p(v)`$ is the rational prime below $`v`$ and the norms are the rigidified canonical local metrics. The expression is independent of $`L`$ by base change. The biextension laws are isometries, so this is a homomorphism and vanishes on torsion. The formula also defines a homomorphism on all algebraic points of the extension. On a cyclotomic unit the finite terms vanish and the infinite terms give exactly the original functional. On $`Z_{ia}`$, all infinite embeddings see the same norm and the result is $`-B_{ia}`$ by the global degree formula. Thus, writing $`\widetilde{\mathcal L}_q=\bigotimes_i\mathcal A_i`$ with real outputs multiplied,
```math
\boxed{\displaystyle
   \widetilde{\mathcal L}_q(\mathcal T_q)=\mathcal L_q(\mathcal T_q),
   \qquad
   \widetilde{\mathcal L}_q(\mathcal D_q)=(-1)^r h\,\operatorname{Reg}_E .} \tag{25}
```
This is exact at the fixed prime. In particular $`h/q=1+O(q^{-1/2})`$ by Hasse, and $`q\equiv1`$ at every modulus dividing $`q-1`$. The common scaling by $`q^{-1}`$ in the real comparison is compatible with finite reduction since $`q`$ is invertible there. To retain all finite information one must take the finite projection on the integral tensors, before any rationalization.

**A nonzero arithmetic direction in the kernel.** Map the $`i`$th factor to $`E(\bar{\mathbb Q})\otimes\mathbb Q`$ by the base projection and then wedge the $`r`$ outputs over $`\mathbb Q`$. Equations (23) and (24) give
```math
\mathcal T_q\longmapsto 0,\qquad
       h\det\nolimits_\otimes Z^0\longmapsto
                 h\,r!\,P_1\wedge\cdots\wedge P_r\ne0.           \tag{26}
```
Thus equality of the full formal-kernel tensors, even after rationalization, is impossible. One can also see the separation on the toric side by averaging over Galois in just one tensor factor after rationalization. The norm of a cyclotomic unit is one, so this kills (24). It fixes the rational point lifts in (23) modulo torsion.

In this model the remaining assertion in positive rank is that the real contraction of
```math
\frac1q\left(
     \frac1D\sum_{a=1}^{q-1}D S(a/q)(e_a^0)^{\otimes r}
           -(-1)^r g_E h\,\det\nolimits_\otimes Z^0\right)
```
tends to zero, with $`g_E`$ as in §4 of the cyclotomic note. The finite projections vanish on both terms identically. Formula (26) shows why an identity of the arithmetic tensors would be too strong. A scalar identity of the weighted real contractions would still suffice.
