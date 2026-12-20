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
