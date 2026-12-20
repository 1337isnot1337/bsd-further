# Denominators on the quadratic quotient

This proposed refinement uses [`shifted-moments.md`](shifted-moments.md) §§1–4. Keep its hypotheses and notation, including $`r>0`$. Write $`n=\dim X`$, $`s=\#\{q\mid M:e_q>0\}`$, and let $`z(D)=\chi_D(Z_M)`$. Here $`D=1`$ is the zero vector of $`X`$, and $`z(1)=0`$.

* The rank-zero inputs of §2 there suffice for the uniform denominator choice $`b=\max(0,n-m-1)`$.
* With the **exact** rank-zero formula one can take $`b=\max(0,n-m-2)`$.

Both claims include every proper transfer from [`mixed-tests.md`](mixed-tests.md) (1) with the symbol normalized as in the quadratic quotient calculation. One may take the smaller of these applicable bounds and the uniform $`v_2(c c_\phi)`$ bound. The indicated exponents are sufficient. Smaller exponents may work. No leading coefficient in positive rank occurs. For the stronger input take the October 7 preprint at [exact-low / build/sections/01-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/01-introduction.tex), main theorem in corank zero, conditional on its validity. At a nonzero central value the analytic rank-zero implication gives rank zero and finite Sha, hence corank zero. The valuation-only result of October 6 does not supply the odd unit used in the second claim.

## 1. Interpolation over the signs

Choose coordinates $`x_i(D)\in\{0,1\}`$ on $`X`$, and write $`u_i=[g_i]-1`$ for the dual generators in $`\mathbb Z_2[X^\vee]`$. The evaluation of $`u_J=\prod_{i\in J}u_i`$ is $`(-2)^{|J|}\prod_{i\in J}x_i`$. Thus the coefficient of $`u_J`$ in $`Z_M`$ is $`(-2)^{-|J|}`$ times the coefficient of the squarefree monomial $`x_J`$ in the interpolation polynomial for $`z`$. Coefficients of the latter are obtained by integer subset inversion.

Suppose $`z/2^m`$ is integral on $`X`$. If its reduction modulo $`2^a`$ has a squarefree polynomial representative of degree at most $`m+a-1`$ for each $`1\le a\le A`$, then $`b=\max(0,n-m-A)`$ suffices. Indeed a coefficient for $`|J|>m`$ has valuation at least $`m+\min(A,|J|-m)`$ before division by $`(-2)^{|J|}`$. This argument works with an integral multiplier cleared at the very end. For the first implication we use $`A=1`$, and for the second $`A=2`$.

For a divisor $`M'\mid M`$ project onto the linear subspace $`X'=\{D\in X:D\mid M'\}`$. A proper transfer has evaluation zero off $`X'`$, and on $`X'`$ its evaluations are multiplied by $`H=\prod_{q\mid M/M'}(q-1)`$. If $`c'=\operatorname{codim} X'`$, one has $`v_2(H)\ge c'`$ and $`v_2(H)\ge1`$. Equivalently the map on sign group rings sums over the lifts of $`X'^\vee`$ to $`X^\vee`$ and multiplies by $`H/2^{c'}`$, an integer. Indeed the omitted factors generate the entire kernel on the dual side, by annihilators. Thus the same $`b`$ clears every transfer by applying the theorem to $`M',X'`$. Its evaluations gain at least one extra power. This also shows why no denominator from extending by zero is missing.

## 2. The affine pairing and the first bit

Write $`e=\sum_{q\mid M}e_q`$, $`K=K_M`$, and $`B_D`$ for the Cassels–Tate pairing of the twist pulled back to its two-Selmer group. Then $`K`$ is in every twist Selmer group. On $`K`$, the difference $`B_D-B_1`$ is linear in $`D`$ over $`\mathbb F_2`$.

Here are the cochain details. For classes in $`K`$ choose global cocycles $`x,y`$ in $`T=E[2]`$. The local Kummer conditions are self-orthogonal, so the scalar cup $`x\cup y`$ is locally zero in degree two. Injectivity of localization for the Brauer group supplies a scalar cochain $`k`$ with $`dk=x\cup y`$. Use the comparison (10) of [`shifted-moments.md`](shifted-moments.md) with this primitive. No rational points representing $`x,y`$ are needed. With common cochain lift $`\tilde x`$ to the underlying $`E[4]`$, the two obstructions differ by $`\eta_D\cup x`$, where $`\eta_D`$ is the twist character as a bit. Their global scalar trivializations can therefore differ by $`\eta_D\cup k`$. Existence of the untwisted scalar trivialization follows from the usual Cassels–Tate cochain construction, or from vanishing of its restriction in degree three at infinity using the local primitive of $`x`$, and the real-place description of global degree three.

At $`v\nmid M`$ the allowed local characters have dimension at most one, since they are unramified at odd primes, split at two and at infinity. Choose the local primitives and their halves for $`x`$ depending only on the local character. The difference $`L_v`$ of (10) vanishes for the zero character, hence is linear. At $`v\mid M`$, $`x=dU`$ locally with $`U\in T`$ since $`x\in K`$. Use $`U`$ as the primitive for every twist and choose the same half of it. This gives $`L_v=\eta_D\cup U`$. Thus the entire local expression $`L_v\cup y+\eta_D\cup k`$ is linear. Summing its invariants proves the assertion.

Let $`F_M(D)`$ be the bit $`z(D)/2^m\bmod2`$, integral by (4) there. If $`t_M`$ is not onto then $`F_M=0`$, by (5). If $`t_M`$ is onto, put $`h=m-e`$ and let $`d_q(D)`$ be the bit $`1_{q\mid D}`$. Then
```math
F_M(D)=\prod_{q:e_q>0}d_q(D)\cdot
             \operatorname{Pf}\big(B_D|_K\big)
                     \qquad\text{in }\mathbb F_2.                \tag{A}
```
Use value zero in odd size and one for the empty form. When the product is one, all omitted reduction groups have odd order, $`t_D=t_M`$ with zero summands suppressed, and $`K_D=K`$. This gives (A), since the determinant of an alternating form is the square of its Pfaffian and they coincide as bits. The degree in $`X`$ is at most $`s+h/2\le m`$ in even size. This proves the first denominator claim, including $`m>r`$.

## 3. Parity for a transverse twist

We give the short local quadratic argument needed for the next bit. For $`D\in X`$,
```math
\dim V_D\equiv m+e_D\pmod2.                   \tag{B}
```
On each local $`H^1(T)`$ use the quadratic obstruction attached to $`|2O|`$. For clarity, the action by translation of $`T`$ on the projective line $`E/\{\pm1\}`$ gives a map into $`\operatorname{PGL}_2`$. The inverse image in $`\operatorname{GL}_2`$ is the theta extension, whose commutator is the Weil pairing. At order two this also follows by lifting two independent nontrivial projective involutions. After diagonalizing the first, the second must interchange its two eigenspaces, so their lifts anticommute. Taking the obstruction via this central extension gives a Brauer class with polar form the Weil cup product, by commuting the two lifted factors in the cocycle identity. The construction is unchanged by a quadratic twist since inversion acts trivially on the projective line. The obstruction vanishes on Kummer classes. For the cocycle of a point $`P`$, translation by a half identifies the descended line with the quotient by $`Z\mapsto P-Z`$, which has a rational point from $`O`$. The argument works for the twisted curve as well.

On the sum of the local spaces at $`q\mid D`$, sum the local invariants of these obstructions, using the bit convention. The old and twisted Kummer subspaces $`U,W`$ are transverse totally singular subspaces of dimension $`e_D`$. The image $`L`$ of the global Selmer group relaxed at these primes is also totally singular by reciprocity. It is self-annihilating under the polar pairing by the Poitou–Tate sequence for the strict and relaxed conditions, so has dimension $`e_D`$. Set $`J=L\cap U`$, of dimension $`t=\operatorname{rank}t_D`$. In $`J^\perp/J`$ the space $`L/J`$ is transverse to $`U/J`$, hence is the graph of a map from $`W\cap J^\perp`$ to its dual $`U/J`$. Total singularity makes the map alternating. Thus
$`\dim(L\cap W)\equiv e_D-t\bmod2`$. Adding the strict dimension $`m-t`$ proves (B).

At a nonzero central value the two-primary Sha is finite, and $`\dim V_D`$ and the valuation of its order are even by the perfect alternating Cassels–Tate pairing and odd torsion. Therefore the **primitive central factor**
```math
z_0(D)=\sqrt D\,L(E^{(D)},1)/(c\Omega)
```
has valuation at least $`m`$ and congruent to $`m\bmod2`$, by (4) and (B). In particular it cannot have valuation $`m+1`$.

## 4. The second bit

The exact rank-zero formula gives the following odd unit modulo four when $`v_2(z_0(D))=m`$:
```math
2^{-m}z_0(D)\equiv
           C(D)=\prod_{\ell\in B} c_\ell(E^{(D)})/c_\ell(E)
                          \pmod4 .                               \tag{C}
```
The other Tamagawa changes are powers $`2^{e_q}`$, the odd part of the finite Sha order is a square, and the torsion denominator is an odd square. The orientation of the real period is the positive one in the October 7 theorem. Every factor of $`C(D)`$ depends on a single unramified bit and equals one for the trivial bit. Hence $`C(D)\equiv1+2\ell_B(D)\bmod4`$ for a linear bit $`\ell_B`$.

For $`e_q=0`$ an omitted Euler factor is odd and equals $`a_q-2\bmod4`$, regardless of $`\chi_D(q)`$. Thus
```math
U(D)=C(D)\prod_{q:e_q=0}(a_q-2)^{1-d_q(D)}
               \equiv 1+2\ell(D)\pmod4
```
for an affine bit. For $`e_q>0`$ an omitted Euler factor has valuation one exactly when $`a_q\equiv0\bmod4`$. There can be at most one such omitted prime in a contribution modulo four after the normalization. By (B), (C), and the first-bit criterion for the smaller moduli,
```math
z(D)/2^m\equiv U(D)\,[F_M(D)] +
    2\sum_{\substack{q:e_q>0\\a_q\equiv0\bmod4}}
          (1-d_q(D))\,F_{M/q}(D)\pmod4 .                           \tag{D}
```
Brackets indicate the lift of a bit to $`\{0,1\}`$. Each $`F_{M/q}`$ is defined on the subspace $`d_q=0`$, and one can extend its degree-at-most-$`m`$ polynomial by choosing linear coordinates on the subspace and extending those linear forms. No value of an extension outside that subspace matters.

Here is the lift calculation. A bit which is a sum modulo two of squarefree monomials $`P_i`$ of degree at most $`f`$ lifts modulo four as
```math
\sum_i P_i-2\sum_{i<j}P_iP_j .
```
This follows by expanding $`(1-\prod_i(1-2P_i))/2`$ over the integers. In particular it has degree at most $`2f`$, with terms above $`f`$ even. In (A) lift the $`s`$ linear bits individually, and the Pfaffian bit as one polynomial of degree $`f=h/2`$ over $`\mathbb F_2`$. Multiplying the $`s`$ lifts costs degree at most $`s+1`$ modulo four, and only the degree-at-most-$`s`$ part can be odd. Multiplying by the Pfaffian lift costs total degree at most
```math
\max(s+2f,\ s+1+f)\le m+1.
```
Products of two even corrections vanish. This includes $`h=0`$. Multiplication by $`1+2\ell(D)`$ needs only the reduction of $`F_M`$ for the second term, so the same bound holds. The omitted-prime terms in (D) have degree at most $`m+1`$ as well. This proves the second denominator claim by §1.
