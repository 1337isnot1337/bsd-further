# Rational two-torsion and the quadratic quotient

Let $`E/\mathbb Q`$ have positive rank and at least one nonzero rational point of order two. Keep the admissible odd squarefree modulus $`M`$, sign space $`X`$ and symbol $`Z_M`$ of [`shifted-moments.md`](shifted-moments.md) §1, dropping the restriction on two-torsion. In particular the symbol is divided by the full real period and by the Tamagawa product $`c`$. Write
```math
\begin{gathered}
 T=E[2],\quad T_0=E(\mathbb Q)[2],\quad t=\dim T_0\in\{1,2\},\\
 V=\operatorname{Sel}_2(E),\quad m=\dim V,\qquad
 s=m-t=\operatorname{rank}E(\mathbb Q)+\dim\mathrm{Ш}(E)[2]\ge1,\\
 A=X^\vee,\quad n=\dim X,\qquad I=\ker(\mathbb Z_2[A]\longrightarrow\mathbb Z_2).
 \end{gathered}
```
All dimensions are over $`\mathbb F_2`$. We take the two rank-zero implications and the local, global and Cassels–Tate duality inputs of that note's §2 as hypotheses. We also use the quadratic obstruction and the strict and relaxed Selmer sequence described in [`quadratic-denominators.md`](quadratic-denominators.md) §3.

**Proposed comparison.** For $`n\ge1`$ one has
```math
Z_M\in 2^{s-1} I^n\ \subset I^{s+n-1}.                    \tag{1}
```
For $`n=0`$ the symbol is zero. The factor $`2^{s-1}`$ in (1) divides each coefficient in the integral sign group ring, even if $`c`$ is even. Section 3 gives the class in degree $`s+n-1`$ by localizations, a small alternating matrix and the restriction of the twisted Cassels–Tate form. Section 4 includes transfers. The argument uses no leading coefficient in positive rank.

## 1. Constraints from all the subproducts

For $`1\ne D\in X`$ put
```math
X_D=\{F\in X:F\mid D\},\quad d=\dim X_D,\qquad
 e_D=\sum_{q\mid D}\dim E(\mathbb F_q)[2].
```
Write $`a_q=q+1-\# E(\mathbb F_q)`$. At each prime of $`D`$ the old and twisted Kummer conditions are transverse. In fact at such a prime $`q`$ the old group is unramified, and quadratic inertia acts by negation on the two-power torsion of the twist. Thus the full local two-primary torsion on the twist is $`T^{\operatorname{Fr}_q}`$. These points generate the twisted local Kummer image since the local point group has an open pro-$`q`$ subgroup. Restricting their Kummer cocycles to a ramified inertia generator gives the points themselves, by taking halves. This proves transversality even with global invariants. Sum them over the primes of $`D`$ to obtain $`U,W`$, in that order. Each has dimension $`e_D`$. Let $`L`$ be the image at $`D`$ of global cohomology classes satisfying the common conditions everywhere else. Then $`U,W,L`$ are totally singular of half dimension for the same quadratic obstruction. Denote the old localization and its kernel by
```math
j_D: V\to U,\qquad K=\ker j_D,\qquad J=\operatorname{im} j_D=L\cap U.
```
Put $`k=e_D-\dim J`$ and $`u=\dim(L\cap W)`$. The twisted Selmer group $`V_D`$ has dimension $`m-e_D+k+u`$, with the same strict subgroup $`K`$. Here $`T`$ is canonically common to all twists.

For $`F\in X_D`$ and $`P\in T_0`$ the cocycle $`\eta_F P`$, with $`\eta_F`$ the quadratic character as a bit, is the difference of the Kummer cocycles of $`P`$ on the $`F`$-twist and on $`E`$. Indeed the two actions on a fixed half differ by negation, whose effect is addition of $`P`$. The cocycle satisfies the common conditions away from $`D`$ by admissibility. Projection of its localization to $`W`$ along $`U`$ therefore gives a map
```math
\theta:X_D\otimes T_0\longrightarrow W\cap J^\perp .       \tag{2}
```
The image is orthogonal to $`J`$ by global reciprocity. The map is injective. At $`q\mid D`$ restriction to inertia kills $`U_q`$, and on a tame generator the value is $`1_{q\mid F}P`$. These evaluations are the ordinary coordinate injection of a subspace of the product of copies of $`T_0`$. In particular $`k\ge td`$.

Taking $`F=D`$ in (2) gives precisely the localizations of the $`D`$-twist Kummer classes of $`T_0`$. These lie in $`L\cap W`$, so $`u\ge t`$. The entire rational two-primary torsion on that twist is $`T_0`$, since at any prime of $`D`$ inertia acts by negation on the geometric two-power torsion. Thus its Kummer image meets $`K`$ trivially. In particular
```math
\begin{split}
  \dim K&=m-e_D+k,\\
  \dim V_D-t&=m-e_D+k+u-t\ \ge\ m-e_D+td .                       \tag{3}
 \end{split}
```
Using just the torsion on the single $`D`$-twist would miss $`t(d-1)`$ constraints.

## 2. The valuation

Write $`z_0(D)=\sqrt D\,L(E^{(D)},1)/(c\Omega_E)`$ and $`z(D)=\chi_D(Z_M)`$. As in the quadratic quotient calculation,
```math
z(D)=z_0(D)\prod_{q\mid M/D}(a_q-2\chi_D(q)).
```
The root of the positive discriminant in the Gauss sum and the full period scaling are the same as there. We use $`v_2(0)=+\infty`$. When $`z_0(D)\ne0`$, rank zero, finiteness and the two-adic valuation formula on the twist give
```math
\begin{split}
 v_2(z_0(D))&=e_D-2t+v_2(\#\mathrm{Ш}(E^{(D)}))\\
       &\ge e_D-2t+\dim V_D-t
        =m+k+u-3t\\
       &\ge s+t(d-1).                                             \tag{4}
 \end{split}
```
Indeed the new component orders at primes of $`D`$ contribute $`e_D`$. The twists at the other bad places either split or change only odd component orders.

Every omitted factor is even since a rational point of order two injects under good odd reduction. For $`b=\#\{q:q\mid M/D\}`$, restriction to those coordinates gives $`n-d\le b`$. It follows that
```math
v_2(z(D))\ge s+n-1+(t-1)(d-1)+b-(n-d).                   \tag{5}
```
The trivial evaluation vanishes by positive rank and the analytic rank-zero implication. Fourier inversion divides by $`2^n`$, proving coefficient divisibility by $`2^{s-1}`$. All evaluations after that division by $`2^{s-1}`$ are multiples of $`2^n`$. The sign group criterion (2) of [`shifted-moments.md`](shifted-moments.md) proves (1), since $`2I^j\subset I^{j+1}`$ for $`j>0`$.

## 3. The first possible nonzero evaluation

Here is a criterion for $`v_2(z(D))=s+n-1`$. Use $`D\ne1`$. All of the following conditions must hold.

1. The omitted coordinates are independent on $`X`$, so $`b=n-d`$. Every omitted $`q`$ has $`a_q\equiv0\bmod4`$.
2. One has $`(t-1)(d-1)=0`$ and $`k=td`$.
3. If $`t=1`$, the alternating matrix described below has kernel exactly $`\langle D\rangle`$ on $`X_D`$.
4. The $`D`$-twisted Cassels–Tate form restricted to $`K`$ is nonsingular. We count the empty form as nonsingular.

These conditions suffice as well. To see the content of condition 3, take $`t=1`$, let $`P`$ generate $`T_0`$, and let $`x_P`$ be its old Kummer cocycle. Write the Weil pairing as a bit and put
```math
c_q^*=\langle x_P(\operatorname{Fr}_q),P\rangle,\qquad
    C_D(F,G)=\sum_{q\mid D}c_q^*1_{q\mid F}1_{q\mid G}
                  \qquad(F,G\in X_D).                             \tag{6}
```
The value of the first pairing is independent of the choice of a half of $`P`$. Its use of Frobenius is valid because $`q`$ is good and odd.

For the proof, pass to $`J^\perp/J`$. In the direct sum $`U/J\oplus (W\cap J^\perp)`$ the subspace $`L/J`$ is the graph over the second summand of an alternating map to its dual. Its kernel identifies with $`L\cap W`$. Under condition 2, (2) identifies the second summand with $`X_D\otimes T_0`$. If $`d=1`$, the bound $`t\le u\le k=t`$ already gives $`u=t`$. For $`t=1`$ the graph form under this identification is precisely (6).

Indeed take the global class $`\eta_F P`$. At $`q\mid D`$ write $`\epsilon=1_{q\mid F}`$. Its $`W_q`$-component is $`\epsilon(x_P+\eta_D P)`$, the Kummer class of $`P`$ on the twist when $`\epsilon=1`$. The remaining class
```math
\epsilon x_P+(\eta_F+\epsilon\eta_D)P
```
is unramified and hence in $`U_q`$. Pair that remainder with the $`W_q`$-component for $`G`$. Unramified classes pair trivially with one another, and $`P`$ pairs trivially with itself. The only contribution is $`\epsilon1_{q\mid G}`$ times the local invariant of $`x_P`$ paired with $`\eta_D P`$. Pairing an unramified quadratic character with a ramified one at an odd prime evaluates the first at Frobenius, giving (6). This also proves alternation. The vector $`D`$ is in the kernel from the twisted torsion classes. Thus condition 3 is exactly $`u=t`$ and in particular requires $`d`$ odd when $`t=1`$.

With $`k=td`$ and $`u=t`$, the twisted Selmer group is the direct sum of $`K`$ and the Kummer image of its rational torsion. At a nonzero central value, equality in (4) now amounts to the two-primary part of Sha being killed by two. Perfection of the Cassels–Tate pairing then gives condition 4. Conversely condition 4 leaves no room for a point of positive rank in the radical modulo torsion. It excludes an element of order four in Sha since its double would pair trivially with the two-torsion. The two-primary part is therefore finite and killed by two. The corank-zero input gives a nonzero central value and equality in (4). Finally $`v_2(a_q-2\chi_D(q))=1`$ exactly when $`a_q\equiv0\bmod4`$. This proves the criterion by (5).

## 4. The transfer correction

Let $`\widetilde Z_M`$ be the same projection and normalization applied to the inclusion-exclusion sum of [`mixed-tests.md`](mixed-tests.md) (1). For $`D\ne1`$ its evaluation is
```math
\chi_D(\widetilde Z_M)
       = z_0(D)\prod_{q\mid M/D}
          \big(-\#E(\mathbb F_q)+2(1-\chi_D(q))\big).              \tag{7}
```
In each coordinate not supporting the character, the transfer subtracts $`q-1`$ from $`a_q-2\chi_D(q)`$. At coordinates supporting the character it evaluates to zero. This proves (7), and each factor is again even. Thus (1) and §3 apply verbatim after replacing $`a_q\equiv0\bmod4`$ in condition 1 by
$`\# E(\mathbb F_q)\equiv2\bmod4`$. In particular for $`t=2,\ n>1`$ every evaluation in (7) has valuation at least $`s+n`$. For a proper subproduct there is a factor divisible by four, and for $`D=M`$ use $`d=n`$ in (5).

In both versions let $`f(D)`$ be one on the successful tests and zero otherwise, including at $`1`$. It specifies the class in $`I^{s+n-1}/I^{s+n}`$ by the sign group criterion. It also detects the parity of each coefficient after division by $`2^{s-1}`$. Indeed for either choice of symbol $`Z`$ we have
```math
2^{1-s}[a] Z\equiv\sum_{D\in X} f(D)\pmod2 \quad(a\in A),
```
where $`[a] Z`$ denotes extraction of the coefficient at $`a`$. This follows from Fourier inversion, since each sign is one modulo two. The individual evaluations can therefore be nonzero at the stated degree even if this last sum vanishes.

## 5. A common kernel for the corrected symbol

One can test (7) using the original localization at $`M`$ just once. Write $`U_M`$ for the direct sum of old conditions at all $`q\mid M`$ and $`J_M`$ for the old Selmer image. Then
```math
\dim J_M\le e_M-tn.                               \tag{8}
```
If the inequality is strict, all evaluations of the corrected symbol vanish in degree $`s+n-1`$. If equality holds, put $`K_M=\ker j_M`$. All potentially nonzero tests in this degree have $`K=K_M`$. In particular a single affine family of alternating forms on $`K_M`$ suffices for condition 4.

To prove this, write the constraints (2) in the dual of $`U_M`$. At a good odd prime this dual identifies with $`T^{\operatorname{Fr}_q}`$ by evaluation of Weil pairing against Frobenius. The functional of $`F\otimes P`$ in that coordinate is $`1_{q\mid F}P`$, by the same local invariant used for (6). This formula works also when $`M\notin X`$, since it uses only the individual $`F`$'s. Write $`H\subset U_M^\vee`$ for the image of $`X\otimes T_0`$. The injection in coordinates and reciprocity give
```math
J_M\subset H^\perp,\qquad\dim H=tn,
```
which proves (8). Projection of $`H^\perp`$ to $`U`$ at $`D`$ is exactly the annihilator of $`X_D\otimes T_0`$, of dimension $`e_D-td`$. Indeed the dual constraints supported on $`D`$ alone are precisely this tensor subspace, as can be seen in any basis of $`T_0`$.

For a candidate passing conditions 1 and 2 of §3 with the corrected factors, each omitted prime has $`e_q=1`$. If $`b>0`$ we must have $`t=1`$. Thus in all cases $`e_M-e_D=t(n-d)`$. Projection has equal source and image dimensions on $`H^\perp`$, so is injective there. This proves both the necessity of equality in (8) and $`K=K_M`$. Conversely with equality in (8) the dimension $`k=td`$ holds at every $`D`$, by projection. On $`K_M`$ the differences of the twisted forms from the original form are linear in the twist by the cochain argument of [`quadratic-denominators.md`](quadratic-denominators.md) §2. That calculation only needs common local conditions off $`M`$ and strictly trivial localization at $`M`$. Neither uses absence of rational two-torsion.

When (8) is an equality the following procedure therefore computes the corrected leading class. Work on $`K_M`$ with the original alternating form and its differences for a basis of $`X`$. Enumerate $`D\in X\setminus\{1\}`$, keeping only those passing the corrected condition 1 and $`(t-1)(d-1)=0`$. For $`t=1`$ also check (6). For the survivors use the Pfaffian over $`\mathbb F_2`$ of the corresponding form on $`K_M`$, with value zero in odd dimension. The bit is zero on the discarded characters. In particular if $`m-e_M+tn`$ is odd the whole degree vanishes whenever (8) is an equality.
