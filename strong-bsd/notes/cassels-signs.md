# Detecting the original 2-Selmer pairing with prime twists

Derivation. This uses a governing field for the change of a Cassels–Tate pairing under quadratic twist. I make no claim of priority for the variation method. The aim is to retain arithmetic information about the original curve when using real twist averages. In particular the tests below recover more than the dimension of the original 2-Selmer group. They do not give the full order of Sha or prove strong BSD.

## 1. Setup and proposed conclusions

Let $`E/\mathbb Q`$ have conductor $`N`$, full real period $`\Omega`$, and mod-two image $`S_3`$. Put $`M=E[2]`$, identify $`\mu_2`$ additively with $`\mathbb F_2`$, and let
```math
V=\operatorname{Sel}_2(E/\mathbb Q),\qquad m=\dim V .
```
Write $`B`$ for the pullback to $`V`$ of the Cassels–Tate pairing on $`\mathrm{Ш}(E)[2]`$, valued in $`\mathbb F_2`$ by sending $`1/2`$ to 1. It is alternating. Fix an ordered basis of $`V`$ and cocycle representatives. The hyperplane construction also assumes an odd prime $`p_0`$ of multiplicative reduction with odd valuation of the minimal discriminant. The construction on all of $`V`$ needs no $`p_0`$.

Use positive primes $`q`$ outside a fixed set, $`q\equiv1\bmod8`$. There are two choices of subspace $`U`$:
* On $`U=V`$, choose $`q`$ acting as a three-cycle on $`M`$ and locally square at every prime dividing $`2N`$.
* For **any** hyperplane $`U\subset V`$, choose $`q`$ acting as a transposition with evaluation kernel $`U`$, locally square at every prime dividing $`2N`$ except $`p_0`$ and a nonsquare unit at $`p_0`$.

Then $`E_q=E^{(q)}`$ has $`\operatorname{Sel}_2(E_q)=U`$ in the common $`H^1(\mathbb Q,M)`$. There is a finite Galois field, independent of $`q`$, giving a matrix $`J(q)`$ on $`U`$ such that
```math
B_{E_q}=B|_U+J(q).                       \tag{1}
```
The construction of $`J`$ below does not take the entries of $`B`$ as input. **All** alternating matrices on $`U`$ occur with equal relative prime density, even after fixing a compatible cyclotomic class and the evaluations of all the original cocycles up to conjugation. In making this last statement the congruence modulus is fixed and $`q`$ ranges in the corresponding nonempty Frobenius condition.

For $`e=\dim U`$ even and $`P_q=\prod_\ell c_\ell(E_q)`$ define
```math
Z(q)=\frac{1}{2^e P_q}
       \sum_{a=1}^{q-1}\left(\frac aq\right)S_E(a/q)
     =\frac{\sqrt q\, L(E_q,1)}{2^e P_q\Omega}.                     \tag{2}
```
Use the full-period real symbols of [`symbols.md`](symbols.md). Under the low-corank input in §5,
```math
Z(q)\in\mathbb Z_{(2)},\qquad
                Z(q)\bmod2=\operatorname{Pf}(B|_U+J(q)).           \tag{3}
```
Thus a finite set of such rational evaluations recovers the **entries** of $`B`$, using $`U=V`$ when $`m`$ is even and three coordinate hyperplanes when $`m`$ is odd and at least three. In odd dimension the hyperplane hypothesis is required for this conclusion. For $`m\le1`$ the form is zero. Section 6 gives the recovery rule. Section 7 discusses the complementary odd-dimensional tests.

## 2. Local choices and the field

The pairing convention is the one in [`lattice-dual.md`](lattice-dual.md) §§2,4. I use local Tate duality with self-annihilating Kummer conditions, the global Brauer local-global injection, the cohomological Cassels–Tate formula and alternation for the elliptic principal polarization. The finite group argument uses Chebotarev. None of these steps requires the rank or order of Sha of the original curve.

For basis cocycles $`x_i`$, choose normalized $`\mathbb F_2`$-valued 1-cochains $`\epsilon_{ij}`$ for $`i<j`$ such that
```math
d\epsilon_{ij}=x_i\cup x_j                       \tag{4}
```
using the Weil pairing. The right side is locally trivial as a cohomology class by local self-duality. Global triviality follows by Kummer theory for $`\mu_2`$ and Brauer injectivity. All cochains are continuous and factor through a common finite quotient. Use a basis adapted to $`U`$, using the first $`e`$ entries there. For several hyperplanes one can make the choices separately.

Here are normalizations for ramification. At every good odd prime, the $`x_i`$ are unramified as cocycles, since inertia acts trivially and the local Kummer condition is unramified. At $`p_0`$, when used, first choose the representatives unramified on the decomposition group, with values on it in $`\mu_2\subset M`$ inside the Tate uniformization. Indeed the component index is odd and the formal kernel is uniquely 2-divisible, so the connected torus suffices for representatives modulo 2. Halves in the torus are defined over the maximal unramified extension, also for the nonsplit unramified form of the torus. Adjusting each global cocycle by the coboundary of an element of $`M`$ gives exactly this local representative at one chosen decomposition group. Thus the local cup in (4) at $`p_0`$ vanishes already as a cochain.

One may take the field in (4) unramified outside $`2N`$. At each extra odd prime the restriction of $`\epsilon_{ij}`$ to inertia is a character, since the cup vanishes with one inertia argument. Kill the nontrivial restrictions by adding the quadratic character of the product of the corresponding primes, separately for each pair. There is only one nonzero inertia character of order two at an odd rational prime, and the adjustment introduces no new odd ramification. At $`p_0`$ do this too if needed so that $`\epsilon_{ij}`$ is unramified there. Its restriction to the chosen decomposition group there is a character. This last normalization is local at the chosen embedding; the field itself can still be ramified at $`p_0`$.

Let $`G`$ be the image of the Galois group under the simultaneous recording of the action $`g`$ on $`M`$, the $`m`$ coordinates $`v_i=x_i`$, and the $`\binom m2`$ coordinates $`z_{ij}=\epsilon_{ij}`$. Its product is
```math
(g,v,z)(g',v',z')=
   \big(gg',v+gv',z+z'+(\langle v_i,gv'_j\rangle)_{i<j}\big).     \tag{5}
```
This follows from the cocycle equations and (4). Projection to $`(g,v)`$ is onto $`M^m\rtimes S_3`$. Indeed restriction to the kernel of the action on $`M`$ preserves independence by $`H^1(S_3,M)=0`$, using the order-three normal subgroup and its zero invariants. The joint image is an $`S_3`$-submodule of the direct sum of copies of the simple natural plane. If proper it would be annihilated by some nonzero module map to $`M`$, contradicting independence since $`{\rm End}_{S_3}(M)=\mathbb F_2`$.

Commutators of two lifts with linear parts 1 give central coordinates
```math
(\langle v_i,v'_j\rangle+\langle v'_i,v_j\rangle)_{i<j}.
```
Take vectors supported on two distinct single slots with pairing 1. This realizes every elementary central coordinate independently, so (5) describes the whole group. Moreover its abelianization is the sign quotient: the central kernel is in the commutator group and the coinvariants of the natural plane vanish. Hence the intersection of this field with a cyclotomic field is contained in $`\mathbb Q(\sqrt{\Delta_{\min}})`$.

## 3. The prime conditions

One may work with one residue class modulo $`H=24N`$, requiring $`q\equiv1\bmod H`$ in the first case. In the hyperplane case prescribe $`q\equiv1`$ modulo the part of $`H`$ prime to $`p_0`$ and one unit class of nonsquare residue at $`p_0`$ modulo its full power in $`H`$. The induced sign on the 2-division discriminant is respectively $`+1,-1`$ by quadratic reciprocity and the odd valuation at $`p_0`$. Thus the conditions are compatible by §2. For a transposition $`g`$, $`M/(g-1)M`$ is a line. The images of the $`v_i`$ there can be prescribed as the unique nonzero functional with the given kernel. A three-cycle has zero quotient. Chebotarev now applies. Further fixed local signs outside $`2N`$ can be imposed, with compatibility understood.

For completeness the local conditions give exactly $`U`$ as follows, as in [`double-theta.md`](double-theta.md) §1. At $`q`$ the old and new Kummer conditions are transverse. A common class is represented by a norm from the ramified quadratic extension: match the Kummer cocycles by adjusting halves, then the sum of the two halves is defined over the extension and has the old point as trace. Such a trace reduces to a double on the good special fiber. The formal kernel is uniquely 2-divisible. At a three-cycle both conditions vanish by local duality and the local Euler characteristic. At a transposition each has dimension one, and the old global space maps onto the old local line. Everywhere else the conditions agree. At good odd primes they are unramified, and at $`p_0`$ the two connected tori give the same unramified line since the component indices are odd. The rest are split twists. Reciprocity against $`V`$ forces every new global class to annihilate the old local image at $`q`$; in the transposition case this forces zero localization. Conversely the old classes with zero localization satisfy the new conditions. This proves the assertion about $`U`$.

## 4. Comparing cochains

For indices $`i<j\le e`$, write $`x=x_i,\ y=x_j,\ \epsilon=\epsilon_{ij}`$. Let $`F`$ be a Frobenius at $`q`$ with coordinates $`(g,v,z)`$ in (5), and take $`t_i\in M`$ solving
$`(g-1)t_i=v_i`$. Set
```math
J(q)_{ij}=z_{ij}+\langle t_i,v_j\rangle.       \tag{6}
```
Fill the lower triangle by symmetry and the diagonal by zeros. A different solution changes $`t_i`$ by a fixed vector of $`g`$, pairing trivially with $`v_j\in(g-1)M`$.

Here is a cochain verification. Let $`\chi`$ be the additive quadratic character of $`\mathbb Q(\sqrt q)`$, so the new action on $`E[4]`$ is the old one times $`(-1)^\chi`$. Use the same underlying 1-cochain $`\widetilde x`$ in $`E[4]`$ with $`2\widetilde x=x`$. Write $`U_0=d\widetilde x,\ U_1=d_\chi\widetilde x`$. Since twice a 4-torsion point is its own negative,
```math
U_1-U_0=\chi\cup x
```
as $`M`$-valued cochains. In the cohomological pairing formula choose $`Z_0`$ with $`d Z_0=U_0\cup y`$ in multiplicative coefficients, written additively, and take $`Z_1=Z_0+\chi\cup\epsilon`$ via $`\mu_2\subset\overline{\mathbb Q}^{\,*}`$. This works by (4) and associativity. Locally choose $`Q_v`$ with $`dQ_v=x_v`$, a half $`\widetilde Q_v`$, and analogous choices on the twist. The local 1-cochains are
$`\lambda_0=\widetilde x_v-d\widetilde Q_v,\ \lambda_1=\widetilde x_v-d_\chi\widetilde Q'_v`$.
Their values are in $`M`$. The change in the local invariant is the invariant of the $`\mu_2`$-valued cocycle
```math
(\lambda_1-\lambda_0)\cup y_v+\chi_v\cup\epsilon_v .
                                                                    \tag{7}
```
At split places choose identical local data. At good odd places other than $`q`$, the difference is unramified: the $`Q_v,Q'_v`$ are inertia fixed since $`x_v`$ vanishes on inertia, and their halves can be chosen unramified by good reduction. The common $`\widetilde x`$ cancels. At $`p_0`$ with nonsquare twist the chosen $`x_v`$ factors through the unramified quotient with values in the torus 2-torsion. It is possible to choose both local primitives and their halves in the respective connected tori over the maximal unramified extension. For example in the split coordinates there Frobenius acts by ordinary or inverse Frobenius. The equation $`({\rm Fr}-1)Q_v=x_v({\rm Fr})`$ in the torus can be solved on roots of unity prime to $`p_0`$ by extracting a $`(p_0-1)`$-st or $`(p_0+1)`$-st root of a sign. The same holds for the twist, and halves again use only prime-to-$`p_0`$ roots. With §2 this makes (7) unramified also at $`p_0`$. Unramified degree-two invariants vanish.

At $`q`$, $`x=d t_i`$ locally as a cocycle. Use this same point $`t_i`$ as both primitives and the same half in $`E[4]`$. Then $`\lambda_1-\lambda_0=\chi\cup t_i`$, and (7) is
```math
\chi\cup(\epsilon+t_i\cup y).
```
The parenthesis is an unramified character by (4). The invariant of its cup with the ramified quadratic character, under our identification with $`\mathbb F_2`$, is its value on Frobenius. This follows from local reciprocity since $`q`$ has valuation one. Thus (6) gives the change in pairing, proving (1).

The rule is invariant under conjugation, also directly in (5). For a conjugating element $`(a,w,z')`$ the new linear part is $`g'=aga^{-1}`$ and the new solutions can be taken to be $`a t_i+w_i`$. Substitution in (5) cancels the change of the upper central entry against the change of the pairing in (6). More explicitly the change of the central entry is
$`\langle w_i,av_j\rangle+\langle w_i+av_i,g'w_j\rangle+\langle w_i,w_j\rangle`$; use $`(g'-1)at_i=av_i`$. Finally central translations in (5) prescribe every upper entry of (6) without changing the projections to the cocycle field or the fixed cyclotomic field. The equidistribution claim follows by counting elements of the finite compositum and applying Chebotarev to conjugacy-invariant sets.

## 5. Reading a bit from the central value

For this step take as input the low-corank theorem at lines 54–69 of
[The / build/sections/01-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-two-primary-Birch-Swinnerton-Dyer-formula-in-Selmer-corank-at-most-one-October-6-2026/build/sections/01-introduction.tex)
and the classical analytic rank-zero implication of algebraic rank zero and finite Sha. I have not independently verified the low-corank paper. Equivalently it suffices here to assume the equivalence of analytic rank zero and two-power Selmer corank zero and the rank-zero formula at two. No statement on the leading coefficient of the original positive-rank curve is used.

The full period of $`E_q`$ is $`\Omega/\sqrt q`$. At $`q`$ the usual twist of a good model is minimal by discriminant valuation six. At other odd primes twisting by a unit preserves minimality, and at two the twist is split by a unit. This gives the period assertion by the real isomorphism, including both components when present. The character of $`q`$ is even and primitive with Gauss sum $`\sqrt q`$. The modular-symbol formula in (2) follows from the identity for $`\Theta_q`$ of [`symbols.md`](symbols.md). The torsion order on the twist is odd since $`M^{G_{\mathbb Q}}=0`$.

If $`B_{E_q}`$ is nonsingular, its radical contains the Kummer image of every rational point, so the rank is zero. The 2-primary Sha has no element of order four: twice such an element would be nonzero of order two and perpendicular to all of $`\mathrm{Ш}[2]`$. Thus the whole 2-primary group equals its subgroup killed by two and has order $`2^e`$. The two-power Selmer corank is zero, so the input gives (2) a 2-adic unit. Conversely, if the central value is nonzero, analytic rank zero gives finite Sha and rank zero. The restricted pairing on $`\mathrm{Ш}[2]`$ is nonsingular precisely when the 2-primary group is killed by two, by perfection on the full finite group. If singular, the valuation of the order is strictly greater than $`e`$. Applying the rank-zero formula gives $`v_2(Z(q))>0`$ in that case, and if the central value vanishes the reduction is automatically zero. This proves (3), since over $`\mathbb F_2`$ the Pfaffian of an alternating matrix is 1 exactly at nonsingularity.

## 6. Recovering entries

For $`e>0`$ even, choose a shift $`J_0`$ at which the residue (3) is 1. Such shifts exist by (1), without knowing $`B`$. The relative density in the prescribed family is
```math
\prod_{i=1}^{e/2}(1-2^{1-2i}).
```
Indeed the nonsingular forms form one orbit with symplectic stabilizer, giving this fraction on division by $`2^{e(e-1)/2}`$. A finite search over shifts suffices, though this gives no practical bound for the primes.

Put $`C_0=B|_U+J_0`$. For $`i<j\le e`$ choose one further prime with shift $`J_0+E_{ij}+E_{ji}`$. Its residue differs from 1 by exactly $`(C_0^{-1})_{ij}`$. Indeed the determinant lemma for the two-column update gives the ratio of determinants $`(1+(C_0^{-1})_{ij})^2`$, using alternation of the inverse. This is $`1+(C_0^{-1})_{ij}`$ in $`\mathbb F_2`$. Thus after the initial unit one needs just $`\binom e2`$ additional residues to recover $`C_0^{-1}`$, then $`B|_U`$. For odd $`m\ge3`$, deleting in turn coordinates 1, 2, 3 covers all pairs of distinct basis vectors in at least one of the three hyperplanes.

If the original Sha is finite and its 2-primary group is
$`\bigoplus_i(\mathbb Z/2^{b_i})^2`$ in a symplectic decomposition, then
```math
{\rm rank}_{\mathbb F_2} B=2\#\{i:b_i=1\}.       \tag{8}
```
Indeed restricting each elementary plane to its points of order two kills its pairing if $`b_i>1`$. The rational Kummer image is in the radical. Consequently these tests give the exact number of elementary pairs of order two even if the original rank exceeds one. If $`m-r={\rm rank}\, B`$, they give the full valuation $`v_2(|\mathrm{Ш}(E)|)=m-r`$. In general they give the lower bound $`2(m-r)-{\rm rank}\,B`$; the larger exponents are not determined by (8).

## 7. Keeping a prescribed pairing in the real average

Now suppose $`E`$ has the same positive analytic and algebraic rank $`r`$ and finite Sha. Then $`m\equiv r\bmod2`$. Choose $`U=V`$ if $`m`$ is odd, and any hyperplane if $`m`$ is even, with $`p_0`$ as above in the second case. Write $`e=\dim U`$, now odd. Fix a nonzero $`c\in U`$ and an alternating form $`D`$ on $`U`$ of radical exactly $`\langle c\rangle`$. Use the additional Frobenius condition
```math
J(q)=D+B|_U .                            \tag{9}
```
The preceding even-dimensional tests can supply the restriction of $`B`$ when their hypotheses hold. Alternatively it is the ordinary finite Cassels–Tate pairing. Fix the cyclotomic class as in §3 and call this prime set $`\mathcal P`$, of density $`\delta>0`$. It is described in a fixed Galois field unramified outside $`H=24N`$.

For every such prime the twist has rank one, rational Kummer line $`\langle c\rangle`$, and
```math
\mathrm{Ш}(E_q)[2^\infty]=\mathrm{Ш}(E_q)[2]\simeq
                                 (\mathbb Z/2)^{e-1}.              \tag{10}
```
Indeed the two-power Selmer corank is bounded above by the dimension of the radical. The rational image and the 2-torsion of the divisible part of Sha are in that radical by divisibility and bilinearity. Thus the low-corank input gives finite Sha and rank at most one. The parity of $`e`$ and alternation force rank one, and any order-four element of Sha would enlarge the radical beyond the Kummer line. This proves (10).

For the next assertion use the **full** rank-one formula, conditionally as in [`prime-mean.md`](prime-mean.md), and the analytic inputs of [`prime-spectrum.md`](prime-spectrum.md) §2, including its Dedekind ERH assumption. Denote the twist regulator, torsion order and Sha order by $`R_q,d_q,h_q'`$, with the prime distinguishing this last notation from $`|\mathrm{Ш}(E)[q]|`$. Write $`L_H=\prod_{p\mid H}L_p(E,1)`$, and let $`L_H^\eta`$ be the same product with local twists by the fixed signs $`\eta_p=(q/p)`$, with the usual symbol at 2. Only the factor at $`p_0`$ can differ. Take a nonnegative smooth probability density $`\Phi`$ supported in $`(1,2)`$, and define
```math
\mathcal A_X(f)=\frac1{2\delta X\log X}
       \sum_{q\in\mathcal P}(\log q)\Phi(q/X)
                  \frac{P_q R_q h_q'}{d_q^2\sqrt q}\,f(q).
```
For $`0<\beta<1-8/(3\pi)`$, let $`T=(\beta/2)\log\log X`$, and use a smooth function $`w`$ supported in $`(-1,1)`$ and equal to one near zero. Then for each $`J>0`$,
```math
\frac{L_H}{L_H^\eta}\,
 \mathcal A_X\left(
   \sum_{\substack{l\ {\rm squarefree}\\(l,H)=1}}
     \left(\frac lq\right)\frac{(-\log l)^r}{r!} w(\log l/T)\right)
   =\frac{L^{(r)}(E,1)}{r!\Omega}+O_J(T^{-J}).                    \tag{11}
```
This holds for every prescribed $`D`$ in (9), including when $`c`$ maps to a nonzero Sha class of the original curve.

To justify the prime input, use the rank-one formula $`P_q R_q h_q'/(d_q^2\sqrt q)=L'(E_q,1)/\Omega`$. The prime-spectrum estimate (2) adapts with the single change $`L_H\mapsto L_H^\eta`$, giving for squarefree $`l\le\sqrt X`$ prime to $`H`$
```math
\mathcal A_X((l/q))=
  \frac{L_H^\eta K^H(0)}{\Omega}\prod_{p\mid l}\frac{a_p(E)}{p+1}
                +O((\log X)^{-\beta}).
```
Indeed the root number is negative by (10) and rank equality on the twists. The conductor stays $`Nq^2`$. In the derivative approximate functional equation the terms with $`nl`$ nonsquare away from $`H`$ still use a quadratic field ramified outside the fixed field, and the same smoothed Chebotarev bound applies. In the diagonal the unrestricted powers on $`H`$ now each have the fixed sign at that prime raised to the same power. This is exactly the change in the finite product, with bounded derivatives in the residue calculation. The $`K^H`$ used here is the even-power product in §2 of [`selmer-sign-trace.md`](selmer-sign-trace.md). All additional Chebotarev conditions are fixed before $`X`$ grows.

The total error after inserting the test is $`O(T^r e^T(\log X)^{-\beta})`$, smaller than any inverse power of $`T`$. The model Dirichlet series is
```math
\prod_{p\nmid H}\left(1+\frac{a_p(E)}{p+1}p^{-z}\right)
 =\frac{L^H(E,1+z)}{K^H(z)}\,J_0(z).
```
The correction product is regular through zero with $`J_0(0)=1`$: the corresponding local factor of the quotient is $`1+a_p(E)p^{-1-z}/(1+p^{-1-2z})`$. The difference is $`O(p^{-3/2+3\epsilon})`$ on $`\Re z\ge-\epsilon`$ for small fixed $`\epsilon`$, and vanishes at zero. The flat Mellin extraction of §3 of the sign note now proves (11).

The finite computation (3) concerns even-dimensional Selmer spaces and uses only the two-part of the low-corank formula. The real average (11) uses the complementary odd-dimensional spaces with an entire prescribed pairing, and requires additional analytic assumptions. Its leading term is independent of that prescribed pairing after the displayed normalization. Thus (11) does not supply the $`2`$-valuation of the original real quotient or an identification of it with the original Sha order.

## Checks

The finite test [`cassels-signs-check.cc`](../checks/cassels-signs-check.cc) compiled with GCC 16.2.1 using `-std=c++20 -Wall -Wextra -O1`. All 36,864 conjugations in the two-coordinate model (5) preserved the test (6), including 17,280 cases where the required solutions exist. The inverse rule recovered the inverse of every nonsingular alternating matrix in dimensions 2, 4 and 6, totaling 13,917 matrices. Enumeration gave all 49 predicted subspace moments in (8) of [`cassels-transfer.md`](cassels-transfer.md) in those dimensions. These checks concern finite algebra only. No Galois extension or central modular-symbol value was computed by this program.
