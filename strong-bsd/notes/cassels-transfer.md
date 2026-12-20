# Quadratic transfer with a prescribed Selmer pairing

Derivation following [`cassels-signs.md`](cassels-signs.md) and extending the one-line case (2b) in [`double-theta.md`](double-theta.md). This calculation is arithmetic. Its main inputs are the Selmer subspaces and pairings of the two curves, without any identification of a complex leading coefficient.

## 1. Hypotheses and formulas

Let $`E/\mathbb Q`$ have mod-two image $`S_3`$, let $`E'`$ be its quadratic twist for $`K/\mathbb Q`$, and identify their common 2-torsion $`M`$. Assume finite Sha for both curves. Put
```math
V=\operatorname{Sel}_2(E),\qquad U=\operatorname{Sel}_2(E'),\qquad
 W=\operatorname{Sel}_2(E/K).
```
We assume $`U\subseteq V`$ and $`W^{\sigma}=\operatorname{res} V`$, with $`\sigma`$ the nonidentity element of $`{\rm Gal}(K/\mathbb Q)`$. These assumptions hold for the prime twists of §§1–3 of the pairing note, as checked below. Denote the two rational Kummer subspaces by $`A\subseteq V,\ C\subseteq U`$, and assume **only the twist's** 2-primary Sha is elementary abelian. Thus the radical of its pulled-back pairing $`B'`$ is exactly $`C`$. Write
```math
\begin{gathered}
 G=\mathrm{Ш}(E)[2^\infty],\quad H=\mathrm{Ш}(E')[2^\infty],\quad
 L=\mathrm{Ш}(E/K)[2^\infty],\\
 \pi:V\longrightarrow G[2],\qquad \pi':U\longrightarrow H,\qquad
 J=B|_U+B',\qquad D=\operatorname{rad}J,\\
 s=\dim G[2],\quad e=\dim U,\quad c=\dim C,\quad
 \delta=\dim(A\cap C).
 \end{gathered}
```
The pairing $`B`$ comes from $`G`$. All dimensions are over $`\mathbb F_2`$. The orthogonal complement in the following display is taken **in the full finite group $`G`$** with its perfect Cassels–Tate pairing:
```math
\boxed{\begin{split}
   \dim L[2]&=s-c+\dim D,\\
   2L&\simeq \pi(C)^\perp/\pi(D),\\
   |L|&=2^{s-2c+2\delta}|G|,\\
   |\mathrm{Ш}(E/K)|&=2^{s-e-c+2\delta}|\mathrm{Ш}(E)|\,|\mathrm{Ш}(E')|.
 \end{split}}                                                       \tag{1}
```
The first two lines determine the elementary divisors of the full 2-primary group. Here $`A\cap C\subseteq D`$, $`D\cap A=A\cap C`$, and $`\pi(D)\subseteq\pi(C)^\perp`$ by the definitions. In particular the exponent in the last line need not be positive.

## 2. The two kernels

Write $`f:G\oplus H\to L`$ for the sum of restrictions using the twist isomorphism over $`K`$, and $`f^*:L\to G\oplus H`$ for trace and anti-trace. On all primary parts their analogs satisfy $`f^* f=2,\ ff^*=2`$ by the two character actions. In particular finiteness over $`K`$ follows from finiteness over the base and finiteness of $`\mathrm{Ш}(E/K)[2]`$ by descent. They are adjoints by functoriality of the Cassels–Tate pairing for restriction and corestriction. Let $`N_0=\ker f`$.

There is no 2-torsion over $`K`$ since every nonzero point of $`M`$ has orbit size three. In particular restriction identifies $`H^1(\mathbb Q,M)`$ with $`H^1(K,M)^\sigma`$ by inflation-restriction. An invariant Kummer class over $`K`$ is represented by $`R\in E(K)`$ with $`\sigma R-R=2P`$. Applying $`1+\sigma`$ shows $`P+\sigma P=0`$ by absence of 2-torsion. Then $`R+P`$ is fixed by $`\sigma`$. Thus the invariant Kummer classes are exactly $`\operatorname{res}(A+C)`$.

Since $`N_0`$ is killed by two, represent any of its pairs by $`v\in V,\ u\in U`$. Their restrictions agree in Sha precisely when $`\operatorname{res}(v+u)`$ is a Kummer class, hence when $`v+u\in A+C`$. After changing by the rational Kummer classes this means they have a common representative in $`U`$. Consequently
```math
N_0=\{(\pi u,\pi'u):u\in U\},\qquad
                         |N_0|=2^{e-\delta}.                      \tag{2}
```

For the other kernel we claim
```math
\ker f^*\simeq V/(A+C).                         \tag{3}
```
Certainly its elements are killed by two. Lift such an element to $`w\in W`$. The ordinary and twisted corestrictions on the common 2-torsion agree, so $`\operatorname{cor}w\in A\cap C`$. Every class of $`A\cap C`$ is the corestriction of a Kummer class over $`K`$. Indeed represent it by matching Kummer cocycles of a rational point and a rational twist point. Choose halves $`R_+,R_-`$ in the common curve over the algebraic closure, adjusting by a 2-torsion point to make the cocycles identical. Their sum is fixed by the absolute group of $`K`$, and its trace is $`2R_+`$, its anti-trace $`2R_-`$. This proves the assertion. Subtract the corresponding Kummer class from $`w`$. Its new corestriction is zero, hence it is invariant by $`\operatorname{res}\operatorname{cor}=1+\sigma`$. Now use $`W^\sigma=\operatorname{res} V`$ and the invariant Kummer calculation above. Conversely all restrictions from $`V`$ have zero corestriction in both components. This gives (3), of order $`2^{s-c+\delta}`$.

For the prime families of [`cassels-signs.md`](cassels-signs.md), the remaining assumption on $`W^\sigma`$ follows as in the one-line calculation. The inverse image under local restriction of the Kummer condition over $`K`$ is the **sum** of the two rational local Kummer conditions. Indeed modulo the ordinary condition it is the kernel on $`H^1`$ of the curve, represented by anti-invariant points modulo differences of conjugates by inflation-restriction. Such a point gives this class by its twisted Kummer cocycle, since subtracting the ordinary coboundary of a half leaves zero on the subgroup and the point up to sign on the other coset. This works also at split places by taking the identical conditions. Thus the descended invariant satisfies the original conditions except perhaps at the transposition prime. There, reciprocity against the original Selmer space forces the old condition since the latter is self-annihilating and the original global image surjects onto it. This proves the claimed equality of invariant Selmer spaces.

## 3. Orthogonality and higher orders

By adjunction, $`{\rm im}\,f^*=N_0^\perp`$. The restriction of the product pairing to $`N_0`$ pulls back to $`J`$ on $`U`$. Consequently
```math
N_0\cap N_0^\perp=\{(\pi u,\pi'u):u\in D\},
             \qquad |N_0\cap N_0^\perp|=2^{\dim D-\delta}.
```
The inverse image of this intersection under $`f^*`$ is exactly $`L[2]`$. Combining this with (3) proves the first line of (1). Moreover
```math
2L=f(N_0^\perp)\simeq N_0^\perp/(N_0\cap N_0^\perp).
```
Projection to $`G`$ identifies $`N_0^\perp`$ with $`\pi(C)^\perp`$. Indeed the second component of an orthogonal pair must represent on $`U`$ the negative of the functional induced by the first component. This is possible if and only if that functional kills $`C`$, and there is then a unique such component by perfection on $`H=U/C`$. This step uses the elementary-abelian hypothesis. The intersection projects to $`\pi(D)`$, proving the second line of (1). Its order is $`2^{\dim D-\delta}`$ and the order of $`\pi(C)^\perp`$ is $`|G|/2^{c-\delta}`$. Multiplication by the order of $`L[2]`$ proves the third line. For every odd prime the two transfer maps are invertible up to multiplication by two. Since $`|H|=2^{e-c}`$, this gives the last line.

## 4. The distribution of the size of the first layer

For illustration take $`m=\dim V`$ even, $`U=V,\ C=0`$, and let $`B'=B+J`$ vary over nonsingular forms. By the pairing variation and the low-corank hypothesis of [`cassels-signs.md`](cassels-signs.md) this occurs in a set of prime twists of positive relative density. Each nonsingular form occurs equally often in the sense of relative prime density. The order $`|L|=2^s|G|`$ is independent of the form, but the first two layers can change.

If $`J`$ is nonsingular then $`2L\simeq G`$ and $`L[2]`$ has dimension $`s`$. In that case every cyclic factor of $`G`$ doubles in order. This choice is not always possible: for a two-dimensional nonsingular $`B`$ the only nonsingular $`B'`$ equals $`B`$. For an opposite choice decompose $`V=V_1\oplus\operatorname{rad}B`$ with $`B|_{V_1}`$ nonsingular, and take $`B'`$ equal to that form on $`V_1`$ and nonsingular on its orthogonal complementary block, with zero cross terms. Now $`D=V_1`$, and the image $`\pi(D)`$ is a maximal nondegenerate subgroup of $`G[2]`$. Its order is $`2^{{\rm rank}B}`$, accounting for precisely the pairs of elementary divisors of order two in $`G`$. Those factors are removed from $`2L`$, while $`\dim L[2]=s+{\rm rank}B`$.

More generally $`D\cap\operatorname{rad}B=0`$, by nonsingularity of $`B'`$. Thus
```math
\max_{B'\ {\rm nonsingular}}\dim L[2]=s+{\rm rank}B .        \tag{4}
```
In particular the maximum can be attained in a single fixed Frobenius condition. These tests of the first layer by themselves do not recover the sizes of the higher cyclic factors. The term $`|G|`$ in (1) remains an input.

## 5. Corestriction and the higher layers

There are two further identities. First,
```math
\operatorname{cor} W=D\quad\text{in }U.    \tag{5}
```
Indeed the two corestrictions of any $`w\in W`$ give the same element $`u`$ of $`U`$. The corresponding pair $`(\pi u,\pi'u)`$ belongs to $`N_0\cap N_0^\perp`$, so $`u\in D`$. Conversely any such pair lifts by $`f^*`$ from $`L[2]`$, hence from $`W`$ by the Kummer sequence. This realizes every class in $`D`$ up to $`A\cap C`$, and the matching-halves argument of §2 realizes the latter by corestriction as well. The inclusion $`\operatorname{cor}W\subset U`$ uses the trace of local Kummer representatives on both curves, independently of the global Kummer sequence.

Second, put $`X_0=\pi C`$ and assume $`X_0`$ isotropic, automatic when $`c\le1`$. Then
```math
4L\simeq 2(X_0^\perp/X_0).                \tag{6}
```
In the second line of (1) the kernel of the map from $`2X_0^\perp`$ onto $`4L`$ is $`2X_0^\perp\cap\pi D`$. It equals $`2X_0^\perp\cap X_0`$. In fact any $`v\in V`$ with $`\pi v\in2G`$ belongs to $`\operatorname{rad} B`$ by bilinearity. On those $`v\in U`$, membership in $`D`$ is the same as membership in $`C`$, by the radical condition on $`B'`$. This proves (6). In particular changes of the nonsingular part of the prescribed pairing can alter the numbers of cyclic factors of orders 2 and 4, but the group $`4L`$ is fixed once the rational twist line is fixed.

### The height of a class in the finite group

Suppose now $`c=1`$ and $`X_0=\langle x\rangle`$. If $`x\ne0`$, write
```math
j(x)=1+\max\{a\ge0:x\in 2^aG\}.
```
In the elementary symplectic decomposition of $`G`$, $`X_0^\perp/X_0`$ replaces one pair of order $`2^{j(x)}`$ by a pair of order $`2^{j(x)-1}`$, omitting trivial factors. Here is a proof without any transitivity assumption. Choose $`y`$ with $`2^{j-1}y=x`$; its order is $`2^j`$. The annihilator of $`G[2^j]`$ is $`2^jG`$ by perfection. Since $`x\notin2^jG`$, some $`z\in G[2^j]`$ pairs nontrivially with $`x`$. Therefore $`y,z`$ form a perfect plane of exponent $`2^j`$, splitting orthogonally. Within that plane the quotient takes $`\langle y,2z\rangle/\langle2^{j-1}y\rangle`$, as asserted.

As a consequence, fix a reference prime twist with $`C`$ a rational Kummer line in $`V`$, and denote the resulting group over the quadratic field by $`L_0`$. For the twist with line $`C`$ as above, for every $`k\ge1`$,
```math
\frac{|(4L)[2^k]|}{|(4L_0)[2^k]|}=
 \begin{cases}
  1/4 & x\ne0,\quad 2\le j(x)\le k+1,\\
  1   & \text{otherwise}.
 \end{cases}                                                       \tag{7}
```
This is the ratio of the contributions of the affected pairs after multiplying by 2 as in (6). For a nonzero $`x`$, $`j(x)=1`$ is already detected by $`B`$: its representative is outside the radical. The case $`x=0`$ is detected by membership in $`A`$. In the remaining cases the first $`k`$ giving $`1/4`$ determines $`j(x)`$. These counts can also be written at finite levels as
```math
|(4L)[2^k]|=|L[2^{k+2}]|/|L[4]|.
```
For each of these two groups the order follows from the ordinary Selmer order over $`K`$ on division by the size of the rational Kummer image there, namely $`2^{a(r+c)}`$ at level $`2^a`$, since there is no 2-torsion over $`K`$. Under the prime prescriptions in §7 of [`cassels-signs.md`](cassels-signs.md) a line can be any prescribed nonzero line of $`V`$ in positive rank: for even $`m`$ use a hyperplane containing it, and for odd $`m`$ use $`V`$. The same hypotheses on $`p_0`$ and the low-corank inputs apply.

This gives an arithmetic way to read off the whole filtration of $`G[2]`$ by $`G[2]\cap 2^aG`$. Knowing it would give $`\log_2|G|=\sum_{a\ge0}\dim(G[2]\cap2^aG)`$ by counting cyclic factors. Formula (7) requires **additional Selmer data over the quadratic fields**, not just the central evaluations in the pairing note.

## 6. Prime densities when the twist pairing is nonsingular

Here take $`U=V,\ m`$ even, as in §4. The full law of $`L[2]`$ within the nonsingular family is a finite count depending on $`m`$ and $`b={\rm rank}\,B`$. Write $`{a\brack k}_2`$ for a Gaussian binomial and $`N(a)`$ for the number of nonsingular alternating forms on a fixed space of dimension $`a`$, including $`N(0)=1`$. For even $`a`$,
```math
N(a)=|{\rm GL}_a(2)|/|{\rm Sp}_a(2)|,\qquad
 |{\rm Sp}_{2l}(2)|=2^{l^2}\prod_{i=1}^l(2^{2i}-1).
```
The second identity follows by successively choosing a nonzero vector, a partner pairing to one, and a basis of the orthogonal complement.

For $`B'`$ uniform on the nonsingular alternating forms, let $`p_j=\Pr(\dim D=j)`$ and $`M_k=\mathbb E[{\dim D\brack k}_2]`$. For indices $`t,l\ge0`$ with $`l=k-2t`$ and $`2l+2t\le b`$, put
```math
I(b,l)=\prod_{i=0}^{l-1}\frac{2^{b-i}-2^i}{2^l-2^i},\qquad
 A(b,k,t)=I(b,l)
    \frac{|{\rm Sp}_{b-2l}(2)|}
         {|{\rm Sp}_{2t}(2)|\,|{\rm Sp}_{b-2l-2t}(2)|}.
```
Then
```math
M_k=\frac{2^{k(m-b)}}{N(m)}
       \sum_t A(b,k,t)\,
       2^{\binom{m-k}2-\binom{m-2k+2t}2}N(m-2k+2t),              \tag{8}
```
with only the stated indices included. Recover $`p_j`$ by descending substitution in $`M_k=\sum_{j\ge k}{j\brack k}_2p_j`$.

Indeed a $`k`$-space in $`D`$ projects injectively to $`V/\operatorname{rad}B`$, and each projected subspace has $`2^{k(m-b)}`$ lifts. For a restriction of rank $`2t`$, its radical is an isotropic $`l`$-space. Choosing it by successive orthogonal vectors costs $`I(b,l)`$ possibilities. In its symplectic quotient one chooses a nonsingular $`2t`$-space, counted by the remaining factor in $`A`$ from symplectic bases. For the chosen lift $`Y`$, the condition $`Y\subseteq D`$ prescribes all rows on $`Y`$ of $`B'`$ to equal those of $`B`$. They are independent. Split off a nonsingular $`2t`$-subspace of $`Y`$; in its orthogonal complement pair the $`l`$ remaining vectors with dual partners using the prescribed rows. There remains a subspace of dimension $`m-2k+2t`$ perpendicular to the original $`Y`$ and complementary to its radical in $`Y^\perp`$. On this subspace the free alternating block must be nonsingular. This is sufficient as well, by eliminating the $`l`$ dual partners against the radical. Every other free entry among the $`\binom{m-k}2`$ positions is arbitrary. This proves (8).

By (1), $`p_j`$ is the relative prime density of $`\dim L[2]=s+j`$ within the unit-residue family of (3) of the pairing note. For example if $`m=4,\ b=2`$, the possible values are $`s,s+2`$; the probability of $`s+2`$ is $`4/7`$. In this family $`|L|`$ stays fixed. By (6) all cyclic orders above four are fixed as well.
