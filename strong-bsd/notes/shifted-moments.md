# Quadratic quotients of the modular symbol and the finite regulator

For the quotient detected by quadratic characters there is a way to compare a whole family of integral moments with the Poincaré regulator. A twist can leave some rational Kummer classes in its Selmer group. The bottom right block of the regulator determinant on those classes computes the Cassels–Tate pairing of the twist. This includes terms that cannot be read off from the ranks of the localization maps alone.

This is a proof proposal conditional on the rank-zero inputs below. Its output is a congruence in a finite group. The real leading coefficient in positive rank does not appear in the proof.

## 1. The comparison

Let $`E/\mathbb Q`$ have conductor $`N`$, full real period $`\Omega`$ and positive rational rank $`r`$. Assume $`E(\mathbb Q)[2]=0`$. Write
```math
V=\operatorname{Sel}_2(E),\qquad m=\dim_{\mathbb F_2} V,\qquad
 c=\prod_{\ell<\infty} c_\ell(E),\qquad T=E[2].
```
Let $`M`$ be odd, squarefree and prime to $`N`$. At the odd bad primes allow unramified quadratic twists at places of multiplicative reduction with **odd** minimal discriminant valuation. Call that set $`B`$. Require the twist to split at all other bad primes, at two and at infinity. More precisely take the space $`X`$ of divisors $`D\mid M`$ satisfying
```math
D>0,\qquad D\equiv1\pmod 8,\qquad
 D\in\mathbb Q_\ell^{\times2}\quad(\ell\mid N,\ \ell\notin B).
```
Multiplication modulo squares gives the vector space law. Each $`D`$ defines the character $`\chi_D(a)=\prod_{q\mid D}(\frac aq)`$ on $`C_M=(\mathbb Z/M)^\times`$. One can use any subspace of this $`X`$.

Let $`A=X^\vee`$ be the group of signs dual to $`X`$, and $`\pi:C_M\to A`$ the evaluation map. In $`\mathbb Q_2[A]`$ put
```math
F(z)=2\pi i\int_{i\infty}^z f(w)\,dw,\qquad
 S(x)=\frac{F(x)+F(-x)}{2\Omega},\qquad
 Z_M=\frac1c\sum_{a\in C_M}S(a/M)[\pi(a)] .
```
Here $`f`$ is the normalized newform, and cusp values use limits from the upper half-plane. The coefficients before projection are rational by Manin–Drinfeld and modularity. Write $`I`$ for the augmentation ideal of **$`\mathbb Z_2[A]`$**. Let $`R_M`$ be the determinant in §3 below, projected to $`A`$.

Let $`b\ge0`$ clear the two-power denominator of $`Z_M`$, so $`2^bZ_M\in\mathbb Z_2[A]`$. A uniform choice is $`b=v_2(c c_\phi)`$ for a modular parametrization with positive integral differential multiplier $`c_\phi`$. With the rank-zero inputs in §2, the proposed identities are
```math
\boxed{\quad 2^b Z_M\in I^{m+b},\qquad
  2^b Z_M\equiv 2^b\,{\bf 1}_{\mathrm{Ш}(E)[2]=0}\,R_M
                     \pmod {I^{r+b+1}}.\quad}                     \tag{1}
```
One can take $`b=0`$ when $`c c_\phi`$ is odd or when $`\dim X\le m`$. The separate argument in [`quadratic-denominators.md`](quadratic-denominators.md) sharpens the dimension bound to $`m+1`$, and to $`m+2`$ with the full rank-zero formula. The coefficient of the regulator before scaling is the parity of the order of Sha if Sha is finite. Odd torsion orders, orientations and odd changes of lattice index do not affect the comparison. Section 2 describes the leading term in degree $`m+b`$ also when $`m>r`$.

Each positive degree of the associated graded ring is killed by two. Multiplying a symbol by two therefore requires **raising the degree tested by one**. The transfer correction of [`mixed-tests.md`](mixed-tests.md) (1), with the same normalization $`2^b/c`$ here, has no effect in degree $`m+b`$ provided the transferred sums are integral, as they are for the uniform choice or when $`\dim X\le m`$.

## 2. Reading the order and the leading bits

We use the following two implications for $`E`$ and its admissible twists.

* Analytic rank zero gives rank zero and finite Sha.
* Two-power Selmer corank zero gives analytic rank zero, finite Sha and the rank-zero BSD valuation at two.

The second is the corank-zero case of the October 6 preprint at
[The / build/sections/01-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-two-primary-Birch-Swinnerton-Dyer-formula-in-Selmer-corank-at-most-one-October-6-2026/build/sections/01-introduction.tex)
lines 54–69. We use it as an input. We also use the usual local and global Tate duality, the perfect Cassels–Tate pairing on finite Sha, and its cochain description as in [`lattice-dual.md`](lattice-dual.md) §2. No positive-rank leading term formula is used.

**The sign group.** For $`n\ge1`$ and $`z\in\mathbb Z_2[A]`$ of augmentation zero,
```math
z\in I^n\quad\Longleftrightarrow\quad
   \chi_D(z)\in 2^n\mathbb Z_2\quad\text{for every }D\in X .        \tag{2}
```
Indeed choose a basis $`g_i`$ of $`A`$ and set $`u_i=[g_i]-1`$. In the squarefree monomial basis $`u_J=\prod_{i\in J}u_i`$, we have $`u_i^2=-2u_i`$. Thus $`I^n`$ has nonempty basis terms $`2^{\max(0,n-|J|)}u_J`$ over $`\mathbb Z_2`$. Evaluation on the character negative precisely on a set $`L`$ gives the sum over $`J\subseteq L`$ of the coefficients times $`(-2)^{|J|}`$. Invert these sums over subsets to get (2). Consequently evaluations divided by $`2^n`$ modulo two distinguish elements of $`I^n/I^{n+1}`$. For a rational group-ring element the same inversion gives integrality from the evaluation condition if $`\dim X\le n`$. For larger dimension it need not do so.

For the uniform choice of $`b`$, the cusp $`a/M`$ is equivalent to zero, and $`F(0)=0`$ by positive rank and the analytic rank-zero implication. Hence $`c_\phi F(a/M)`$ is a period. Twice the real part of a period belongs to $`\Omega\mathbb Z`$, including the case of two components, where the lattice is rectangular and the full period is twice the connected period. Thus $`2c_\phi S(a/M)\in\mathbb Z`$. Pair $`a`$ with $`-a`$ before projecting. They have the same image in $`A`$, and the case $`M=1`$ is zero. This proves integrality. If a smaller $`b`$ works for the raw symbol, the transfer assertion above uses either the uniform choice, the dimension criterion, or a choice that clears all transferred denominators as well.

**Twist values.** Put $`H_q=E(\mathbb F_q)`$, $`e_q=\dim H_q/2H_q`$, $`e_D=\sum_{q\mid D}e_q`$. The good-prime Hecke projection and the quadratic Gauss sum give
```math
\chi_D(Z_M)=
   \frac{\sqrt D\,L(E^{(D)},1)}{c\Omega}
     \prod_{q\mid M/D}(a_q-2\chi_D(q)).                            \tag{3}
```
The term at $`D=1`$ is zero since $`r>0`$. For $`D>1`$ the character is even of fundamental discriminant $`D`$. Its Gauss sum is $`\sqrt D`$. At a prime deleted from the modulus use $`a_q-[q]-[q]^{-1}`$ as in [`mixed-tests.md`](mixed-tests.md) §1. In a transfer from a proper divisor, a character nontrivial on an omitted coordinate gives zero. Otherwise each omitted prime contributes the even factor $`q-1`$.

The twist has full period $`\Omega/\sqrt D`$. At each $`q\mid D`$ the twist of the good model is minimal with discriminant valuation six. At all other odd places the twist is by a unit and preserves minimality, and at two it splits by a unit. At $`q\mid D`$ the type is $`I_0^*`$ and the component order is $`2^{e_q}`$. For example this follows from the separable residual cubic in Tate's algorithm. Its roots correspond to the nonzero rational two-torsion points of the good reduction, and the component order is one plus the number of roots. At the places of $`B`$ both component orders are odd. Hence the new Tamagawa product has valuation $`v_2(c)+e_D`$, and torsion stays odd.

Define the old localization map
```math
t_D: V\longrightarrow\bigoplus_{q\mid D} H_q/2H_q,\qquad
 K_D=\ker t_D .
```
At a good odd prime identify the unramified local condition by the Kummer map and reduction. Everywhere off $`D`$ the local conditions agree. At a place of $`B`$ they are both the unramified line. Indeed the odd component indices allow representatives in the identity component. Halving there is possible over the maximal unramified extension, and odd multiplicative discriminant valuation gives a single inertia-invariant two-torsion line. At $`q\mid D`$ the old and new Kummer conditions are transverse. A common class comes from the norm of a point over the ramified quadratic extension, by matching halves as in [`cassels-signs.md`](cassels-signs.md) §3. Its reduction is a double, and the formal kernel is uniquely two-divisible.

Consequently $`V_D=\operatorname{Sel}_2(E^{(D)})`$ contains $`K_D`$ in the common $`H^1(\mathbb Q,T)`$. If $`t_D`$ is onto, $`V_D=K_D`$. Indeed reciprocity for any new class against all old classes forces the new localizations at $`D`$ to annihilate the full product of old conditions. The old conditions are self-annihilating, and transversality forces zero localization there.

If the central value in (3) is nonzero, the rank-zero inputs give
```math
v_2\left(\frac{\sqrt D\,L(E^{(D)},1)}{c\Omega}\right)
   = e_D+v_2(\#\mathrm{Ш}(E^{(D)}))
   \ \ge\ e_D+\dim V_D
   \ \ge\ e_D+m-\operatorname{rank} t_D
   \ \ge\ m .                                                      \tag{4}
```
Take valuation $`+\infty`$ at zero. At each omitted $`q`$, $`a_q-2\chi_D(q)`$ is even precisely when $`e_q>0`$. Equality $`v_2(\chi_D(Z_M))=m`$ therefore holds precisely under all three conditions
```math
\begin{gathered}
  e_q=0\text{ for every }q\mid M/D,\qquad t_D\text{ is onto},\\
  B_D\text{ is nonsingular on }K_D ,
 \end{gathered}                                                     \tag{5}
```
where $`B_D`$ is the pullback of the Cassels–Tate pairing of the twist. Use the nonsingular convention for the zero space.

For the converse in (5), nonsingularity on $`V_D=K_D`$ excludes rational points of positive rank and excludes elements of order four in Sha, since their doubles would be in the radical. Its two-primary subgroup is then finite and killed by two, so the second rank-zero input applies. In the forward direction equality in (4) forces the whole two-primary group to be killed by two. Perfection gives nonsingularity. These arguments also give (5) at $`D=1`$, where the positive-rank Kummer subspace lies in the radical.

Equations (2)–(4) prove the first assertion in (1), the claim on $`\dim X\le m`$, and the assertion about transfers. Indeed every transfer from a proper divisor has valuation at least $`m+b+1`$ on every character after scaling. The nonzero evaluations of the class in degree $`m+b`$ are exactly (5).

## 3. The determinant in a quadratic direction

Represent a basis of $`E(\mathbb Q)/2E(\mathbb Q)`$ by points $`P_1,\ldots,P_r`$. We can take them in the identity components at every $`\ell\in B`$ by multiplying by an odd integer. In this section first suppose $`m=r`$, identifying the point space with $`V`$. Write $`G_P`$ for the extension of $`E`$ by $`\mathbb G_m`$ corresponding to $`P`$ under the principal polarization. For every $`i,j`$ choose
```math
W_{ij}\in G_{P_i}(\mathbb Q)\quad\text{over }P_j
```
integral in the rigidified extension on the identity components at good odd primes and at $`B`$. Rational lifts exist by Hilbert 90. The finitely many nonzero orders can be removed by a rational torus multiplier, using one prime at a time. The Poincaré extension on these components can also be described by the divisor model of [`rational.md`](rational.md) §4. The product laws in both variables preserve integral lifts. For $`P,Q`$ integral linear combinations of the points, use these laws to form $`W(P,Q)`$ using the same combinations. We only need its class modulo the choices specified below.

Take cyclic generators of the groups $`H_q`$ for $`q\mid M`$ and lift them in every reduced extension. In the presentation of [`mixed-tests.md`](mixed-tests.md) §2, let $`d`$ be the diagonal matrix of generator orders and $`t`$ the matrix of the reductions of the $`P_j`$. Let $`C`$ record the torus components of the lifted relations and $`U`$ the torus corrections to the lifts of the $`P_j`$ giving $`\overline W_{ij}`$. In these blocks the torus is written additively. Each entry is taken in the product $`\prod_{q\mid M}\mathbb F_q^\times=C_M`$. Put
```math
R_M=\det\begin{pmatrix}
            d&t\\-\delta(C)&\delta(U)
          \end{pmatrix}\in I^r/I^{r+1},\qquad \delta(x)=[\pi(x)]-1 .
                                                                    \tag{6}
```
For $`m>r`$ use the same point construction, multiplied in (1) by zero. The lifts used here lie over $`P_j`$. Multiplying the column points by an integer $`h`$ and lifting by the same powers multiplies (6) by $`h^r`$. Two integral choices above the same points differ by rational torus elements supported at the sign, two and bad primes outside $`B`$. Every allowed character is trivial on them by quadratic reciprocity. The group-ring determinant of any lifts of its bottom rows suffices in (1), since $`2I^j\subset I^{j+1}`$ for positive $`j`$.

For $`D\in X`$ the evaluation $`\chi_D(R_M)/2^r\bmod2`$ is the determinant over $`\mathbb F_2`$ obtained by replacing every lower entry by its quadratic character bit. Write $`\lambda_q(x)\in\mathbb F_2`$ for the exponent of $`-1`$ in the Legendre symbol of $`x`$. The character bit of a tuple is the sum over $`q\mid D`$. If some $`q\mid M/D`$ has $`e_q>0`$, an even relation column there becomes zero and the determinant vanishes. Otherwise the omitted relation blocks can be removed, since their orders are odd and their character bits vanish.

For an even cyclic order $`d_j`$ at $`q\mid D`$, let $`h_j`$ be the generator and $`T_j=(d_j/2)h_j`$. In row $`P`$ the bit in that relation column is
```math
\langle x_P(\operatorname{Fr}_q),T_j\rangle,        \tag{7}
```
where $`x_P`$ is the two-Kummer cocycle of $`P`$ and brackets denote the Weil pairing as a bit. To see this, $`G_P[2]`$ is an extension of $`T`$ by $`\mu_2`$. A half of $`P`$ splits it as geometric groups. One pushes out the two-torsion in the extension of the half by squaring on the torus. Changing the half changes the splitting by the Weil pairing. This is the order-two case of the Poincaré construction in
[The / build/sections/06-tame.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-two-primary-Birch-Swinnerton-Dyer-formula-in-Selmer-corank-at-most-one-October-6-2026/build/sections/06-tame.tex)
lines 246–269. In particular the failure of the split lift of $`T_j`$ to be rational is the right side of (7). The lift obtained by multiplying a rational lift of $`h_j`$ by $`d_j/2`$ is rational, and its double is the torus relation. Dividing this lift by a square root of the relation gives a two-torsion lift whose Frobenius discrepancy is exactly the quadratic bit.

The $`T_j`$ from even cyclic orders form a basis of $`H_q[2]`$. The finite-field Kummer isomorphism
$`H_q/2H_q\simeq T/(\operatorname{Fr}_q-1)T`$ and the Weil pairing identify the dual with $`H_q[2]`$. Thus the top rows from even cyclic orders give $`t_D`$ and the corresponding relation columns give its dual up to change of basis. In particular a nonsurjective $`t_D`$ gives determinant zero.

Suppose $`t_D`$ is onto. For $`P,Q`$ representing classes in $`K_D`$, take any lift $`Y_q\in G_P(\mathbb F_q)`$ of a half of $`\overline Q`$. Define
```math
L_D(P,Q)=
 \sum_{q\mid D}\lambda_q\big(\overline{W(P,Q)}-2Y_q\big).            \tag{8}
```
The difference inside is in the torus. Changing the lift of a given half adds a square. Changing the half adds a relation whose bit is zero by (7), as $`\overline P`$ is a double.

The remaining determinant is the determinant of (8) on $`K_D`$. Indeed first eliminate all odd diagonal pivots. For a column $`Q`$ in the kernel this amounts to adding relation columns to make its coordinates even in every summand. The even-order coordinates are already even and changes there can be chosen arbitrarily. Halving those integer coordinates and taking the corresponding combination of generator lifts gives one possible $`Y_q`$. The bottom correction after elimination, evaluated on a row $`P`$ in the kernel, is (8). To finish the reduction choose a basis of the point space mapping onto a basis of the target of $`t_D`$, followed by a basis of $`K_D`$. The two off-diagonal full-rank blocks remove precisely the first point rows and columns. Signs and nonzero pivot determinants equal one in $`\mathbb F_2`$. This proves the determinant assertion without dividing by a point count.

## 4. The pairing on surviving point classes

We show that (8) is $`B_D`$ on the surviving point classes. This calculation does not require surjectivity of $`t_D`$. Use additive notation in $`\mu_2`$, including its identification with $`\mathbb F_2`$. Cup products of $`T`$-valued cochains below use the Weil pairing.

Let $`x,y`$ be the Kummer cocycles of $`P,Q`$, formed using a half $`P'`$ and the projection $`Q'`$ of a half $`Y`$ of $`W(P,Q)`$. Write $`s_{P'}`$ for the splitting in (7). The cochain
```math
k(g)=gY-Y-s_{P'}(y(g))\in\mu_2,\qquad
             dk=x\cup y                                            \tag{9}
```
comes from the Galois action on that splitting. In fact the off-diagonal part of the action at $`g`$ on a torsion vector $`v`$ is $`\langle x(g),gv\rangle`$. Taking the torus coordinate of the cocycle equation gives (9).

Let $`\eta`$ be the additive Galois character of $`\mathbb Q(\sqrt D)`$ and $`d_\eta`$ the twisted differential. The $`T`$-actions agree. Take a quarter $`P''`$ with $`2P''=P'`$ and use $`\tilde x(g)=gP''-P''`$ in the underlying $`E[4]`$. Then $`d\tilde x=0`$ and $`d_\eta\tilde x=\eta\cup x`$. At each place choose local primitives $`A_0,A_\eta`$ for $`x`$ in the respective curves, and their halves. Thus $`d A_0=d_\eta A_\eta=x`$. With
```math
l_i=\tilde x-d_i\widetilde A_i,\qquad
 L=l_\eta-l_0,\qquad dL=\eta\cup x,
```
the change in the Cassels–Tate pairing is the sum of the local invariants of
```math
L\cup y+\eta\cup k.                        \tag{10}
```
Indeed the scalar cochains trivializing $`(d_i\tilde x)\cup y`$ can be taken to be zero and $`\eta\cup k`$, by (9). With the untwisted points rational the original pairing is zero. This is the comparison of [`cassels-signs.md`](cassels-signs.md) §4 with the particular trivialization (9).

Here is a check that one can use convenient **local** halves in (10). Replace $`P'`$ by $`P'+U_0`$ and $`Q'`$ by $`Q'+V_0`$, with $`U_0,V_0\in T`$. Replace $`Y`$ by $`Y+s_{P'}(V_0)`$, with a possible further element of $`\mu_2`$ which has no effect. Then
```math
\begin{aligned}
  x'&=x+dU_0,& y'&=y+dV_0,\\
  k'&=k+x\cup V_0+U_0\cup y',&
  L'&=L+\eta\cup U_0 .
 \end{aligned}                                                       \tag{11}
```
For the last expression take $`A_i'=A_i+U_0`$ and change both halves by the same half of $`U_0`$. The change in (10) is $`d(L\cup V_0)`$. Thus local adjustment of the data is legitimate even at a prime where the original geometric halves have ramification.

At a split place use identical primitives. At an odd place off $`D`$ of good reduction or in $`B`$ use halves over the maximal unramified extension, possible by integrality, the connected models and étale halving on the special fibers. The adjusted $`x,y,k`$ are unramified. For the twisted local primitive of $`x`$ one can also work in the identity component over the maximal unramified extension. The cocycle takes values there, since twisting is unramified and the original halves are in the identity component. A torsor under that smooth connected model has a point by Lang's theorem on its special fiber and Hensel lifting. This supplies the primitive, and it can be halved there. The common $`\tilde x`$ cancels from $`L`$. Hence (10) is unramified and has zero invariant. All other places off $`D`$ split by assumption.

At $`q\mid D`$ both original points are locally divisible by two, by good reduction and membership in $`K_D`$. Choose the local $`P',Q'`$ rational. Now $`x=y=0`$ as local cochains. For an integral rational lift $`Y_q^0`$ of $`Q'`$, $`k`$ is the torus Kummer character of $`W(P,Q)-2Y_q^0`$. This is a unit. The Hilbert symbol of a unit with $`D`$ of valuation one gives its quadratic residue bit. Thus (10) gives precisely the summand in (8), identifying invariant $`1/2`$ with one. This proves the pairing assertion.

When $`m=r`$, (5) and the determinant computation now give identical evaluations at every character after division by $`2^{r+b}`$ and reduction modulo two. Equation (2) applied to the difference proves (1). When $`m>r`$, Kummer theory gives $`\mathrm{Ш}(E)[2]\ne0`$ and the first assertion already proves the second.

## 5. Sharpness and a full mixed term

Suppose the image on $`T`$ is $`S_3`$. When $`m`$ is even, take $`m/2`$ primes $`q\equiv1\pmod{8N}`$ acting trivially on $`T`$. Prescribe their localizations on $`V`$ to give successive pairs of coordinates in a chosen basis. If $`m`$ is odd and $`B`$ is nonempty, do the same for the first $`m-1`$ coordinates. For the last choose a transposition prime $`q\equiv1\pmod 8`$, a square at all odd bad places except one place of $`B`$ and a nonsquare there. Its localization can be any desired functional.

For this prescription, the simultaneous Kummer cocycles of a basis of $`V`$, together with the action on $`T`$, have image $`T^m\rtimes S_3`$. Indeed restriction to the kernel of the action is injective on cohomology by $`H^1(S_3,T)=0`$, using the normal subgroup of order three. The natural plane is simple with endomorphism ring $`\mathbb F_2`$, so a proper submodule of $`T^m`$ would give a linear dependence on restriction. The abelianization of the image is the sign quotient, whose field is the discriminant field. Thus the cyclotomic classes above are compatible by quadratic reciprocity. Chebotarev gives the primes up to conjugation, sufficient for the ranks of the evaluation maps. See [`cassels-signs.md`](cassels-signs.md) §§2–3 for the transposition choice.

With $`D=M`$ the product of the primes so chosen, the map $`t_D`$ is an isomorphism and (5) is nonzero. In particular the bound $`m`$ in (4) is attained. The number of primes here is $`\lceil m/2\rceil`$.

If $`B\ne\varnothing`$, one can instead take $`m`$ transposition primes of the allowed type with arbitrary evaluations and use the full sign space. Put $`u_q=[g_q]-1`$ for the group generators dual to the individual prime characters. The degree-$`(m+b)`$ class is
```math
2^b Z_M\equiv 2^b\,\det(t_M)\prod_{q\mid M}u_q
                          \pmod{I^{m+b+1}}.                         \tag{12}
```
All proper divisor evaluations vanish at this degree by (5). The remaining evaluation is nonzero just when $`t_M`$ is an isomorphism. This proves (12) by (2). Here the determinant is on **all** of $`V`$, so the formula includes the extra two-Selmer classes when present.

## 6. Checking the pairing formula with rational denominators

The program [`quadratic-check.cc`](../checks/quadratic-check.cc) uses the three curves, point lists and certified Manin edges in [`finite-tests.md`](finite-tests.md). It takes $`D=M\equiv1\bmod8`$ with $`1<D\le125000`$, all prime factors between 17 and 179 inclusive, omitting the conductor. Each curve has prime discriminant equal to its conductor, so $`c=1`$ and the sole bad place is allowed in $`B`$. The test compares
```math
2^{-r-1}\sum_{a\in C_D}2S(a/D)\chi_D(a)\pmod 2
```
to the value of the determinant on the given points. It checks divisibility before taking the bit. Its prediction uses the given lists with coefficient one, with no call to a rank, saturation, twist or Sha routine.

Here is how the program computes (8). For row $`P`$, column $`Q`$ choose a common rational translate $`S_0`$. In the extension of $`P`$ use the rational section with divisor $`(S_0-P)-(S_0)`$ normalized at the origin. By [`rational.md`](rational.md) (5) the absolute value of the torus coefficient of the integral lift above $`Q`$ is
```math
\frac{d_{Q-S_0}d_{P-S_0}}{d_{Q+P-S_0}d_{S_0}},
       \qquad x(R)=a_R/d_R^2\text{ in lowest terms}.
```
The unknown sign is common at all $`q\mid D`$. Its product character is one because $`D\equiv1\pmod4`$. This is why the translate is chosen simultaneously.

At $`q\mid D`$ take a half $`A_0`$ of the reduction of $`P`$ and use the analogous section for $`A_0`$. Pushing its value at $`Q`$ to the extension of $`P`$ gives $`2Y_q`$ in (8) up to a torus square. Indeed $`Q`$ has a half in the finite group, and pushing by doubling in the row sends torus ambiguity to a square and commutes with doubling in the column. The ratio of the pushed section to the section for $`P`$ has divisor
```math
2(S_0-A_0)-(S_0)-(S_0-P)
```
and value one at the origin. It is the tangent line at $`S_0-A_0`$ divided by the chord through $`S_0,S_0-P`$, with the same leading coefficient of $`y`$. The third intersections agree. Choose a translate avoiding the supports, vertical lines and cancelled zeros. If $`P`$ reduces to the origin take $`A_0=0`$, and if $`Q`$ reduces to the origin use the normalized ratio one.

The program enumerates the finite halves to compute the dimension of the kernel and the target size. After the surjectivity check, dimension zero gives one, an odd dimension gives zero by alternation, and dimension two uses the pairing just described. In dimension two the program verifies symmetry, both zero diagonal entries and agreement using two different translates for every entry.

| Conductor | Prime factors | Twists | Nonzero bits | Two-dimensional tests | Nonzero pairings |
|---:|---:|---:|---:|---:|---:|
| 37 | 1 | 7 | 2 | 0 | 0 |
| 37 | 2 | 130 | 22 | 0 | 0 |
| 37 | 3 | 180 | 10 | 0 | 0 |
| 389 | 1 | 7 | 6 | 4 | 4 |
| 389 | 2 | 138 | 36 | 13 | 4 |
| 389 | 3 | 220 | 53 | 6 | 3 |
| 5077 | 1 | 7 | 3 | 3 | 3 |
| 5077 | 2 | 138 | 36 | 52 | 24 |
| 5077 | 3 | 220 | 57 | 36 | 16 |

All 1,047 comparisons agreed, using 46,297,068 unit paths. For example $`D=17`$ gives the sums of $`2S`$ against $`\chi_{17}`$ equal to $`4,8,16`$, respectively. The computations check the stated finite predictions. The proof proposal still depends on the rank-zero and duality inputs, and it yields no comparison at characters of arbitrarily large order or at the real leading coefficient.
