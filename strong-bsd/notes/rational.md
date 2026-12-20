# A rational lift of the finite regulator at every good prime

> [Check of the symbol identities](symbols-audit.md). An integral congruence does not control the real logarithm of a lift. The transfer result requires a fixed polynomial as the prime varies. Section 2 of the [review](symbols-audit.md) distinguishes the finite class from equality of the rational representatives.

The modular-symbol note works over the algebraic closure in (22)–(26). Here everything can be done over the rationals. In the main calculation there are no restrictions on the prime divisors of $`q-1`$, the size of the reduction image, or the endomorphisms of the curve. We keep the actual relations of the rational points in $`E(\mathbb F_q)`$.

## 1. A formula without division in the finite group

Use the notation of (8) in [`symbols.md`](symbols.md). The torus is written additively, $`C=\mathbb F_q^\times`$. Fix the lifts $`Z_{ia}`$ of $`P_a`$ in the Poincaré extensions $`G_i`$ attached to the $`P_i`$. Take $`q`$ of good reduction outside the fixed support of the data. Write
```math
H=E(\mathbb F_q),\qquad H'=\langle\overline P_1,\ldots,\overline P_r\rangle,
 \quad h=|H|,\quad h'=|H'|,\quad I=h/h'.
```
Let $`U`$ be a positively oriented column basis of the relation lattice
```math
L_q=\ker(\mathbb Z^r\to H'),\quad e_a\mapsto\overline P_a .
```
Then $`\det U=h'`$, and each entry $`(ZU)_{ij}`$ is a rational point of $`G_i`$ reducing to the torus. With the determinant in the tensor product of the rows, the exact finite formula is
```math
\boxed{\displaystyle
            \mathcal R_q= I\det\nolimits_\otimes
                     \big(\operatorname{red}_q(ZU)\big).}             \tag{1}
```
In particular, possible common factors of $`h'`$ and $`q-1`$ require no cancellation in $`C`$. The generators $`P_a`$ need not generate $`H`$.

To check (1) use the two-generator presentation $`d,t,c,u`$ of (8). Then $`V=d^{-1}tU`$ is an **integer** matrix and the array on the right is $`uU+cV`$. Temporarily use independent polynomial variables for the bottom two blocks. Over the rationals the Schur complement gives
```math
\det\begin{pmatrix}d&t\\-c&u\end{pmatrix}
      =h\det(u+c d^{-1}t)=I\det(uU+cV).
```
Both ends are polynomials over the integers. Every term uses one entry from each bottom row. Substitute elements of $`C`$ in the indicated tensor slots, in row order. This proves the claim including all torsion. Even before reduction, on the rational extensions one has
```math
I\det\nolimits_\otimes(ZU)=h\det\nolimits_\otimes(Z)
                      \quad \text{in }\bigotimes_i G_i(\mathbb Q) .  \tag{2}
```
Indeed the determinant in row order is multilinear alternating in the columns. Equality (1) uses the left presentation since the individual terms on the right of (2) need not reduce into the torus.

## 2. A fixed normalization at the bad places

Take the convention of (25) in the modular-symbol note. For the invariant canonical local log norms $`\ell_{i,v}`$ on $`G_i`$, the restriction to the torus is $`\log|\cdot|_v`$ and
```math
\sum_v\ell_{i,v}(Z_{ia})=-B(P_i,P_a).
```
The finite log norms of each lift are rational multiples of $`\log p`$, almost all zero. To see rationality, the kernel of $`\ell_{i,p}`$ contains a compact open subgroup of $`G_i(\mathbb Q_p)`$. Its projection contains an open subgroup of the compact base. A positive multiple of the given point therefore differs from a member of that kernel by a torus point. Vanishing at almost all places follows by integral reduction.

Take a common positive integer $`b`$ clearing these rational coefficients and set
```math
T_{ia}=\prod_p p^{b\,\ell_{i,p}(Z_{ia})/\log p},\qquad
 W_{ia}=[b]Z_{ia}+T_{ia}.
```
Here $`T_{ia}`$ is a positive rational in the torus. The finite log norms of $`W_{ia}`$ all vanish and the real norm has logarithm $`-bB(P_i,P_a)`$. Such a normalized lift of $`bP_a`$ is unique up to sign since any two differ by a rational unit at every finite place.

Use the same $`U,I`$ in the following normalized finite tensor
```math
\mathcal R_q^\circ
        = I\det\nolimits_\otimes\!\big(\operatorname{red}_q(WU)\big)
        =\det\nolimits_\otimes
             \begin{pmatrix}d&t\\-bc&bu+\overline T\end{pmatrix}.  \tag{3}
```
Indeed $`WU`$ reduces to $`(bu+\overline T)U+bcV`$, proving the second equality just as in (1). This amounts to changing the rows by the indicated torus pushouts and lift corrections. On every residue exponent killing the fixed rational $`T_{ia}`$, its value is $`b^r`$ times that of $`\mathcal R_q`$. If $`b=1`$ and the original lifts were already normalized, there is no correction.

## 3. Rational numbers with both evaluations

For each $`i`$, fix a finite list of rational sections of $`G_i\to E`$, every one regular and nonzero at $`O`$, with value the rigidification there. Fix compact sets covering $`E(\mathbb R)`$, one per section, on which it is regular and nonzero. Such a list exists. Indeed an invertible sheaf is free over the semilocal ring of the origin and any other closed point. For arbitrary real points a nonempty rational open already omits at most finitely many closed points. Normalize at the origin, then use compactness. A section used at a real point $`X`$ will be denoted $`s_i(X)`$. The choice on overlaps is immaterial for the estimates. All $`\ell_{i,\infty}(s_i(X))`$ are bounded by a fixed constant.

Choose $`U`$ to be a reduced lattice basis as specified below, and put $`X_j=\sum_a U_{aj}P_a`$. The entries
```math
w_{ij}=(WU)_{ij}-s_i(bX_j)\in\mathbb Q^\times
```
are now ordinary rational numbers. Since $`X_j`$ reduces to $`O`$, all the sections reduce at $`bX_j`$ to the rigidification, for every sufficiently large $`q`$. The excluded primes are fixed, independent of $`U`$. In particular $`w_{ij}`$ are $`q`$-units. Define
```math
\mathcal W_q= I\det\nolimits_\otimes(w_{ij})
                   \in (\mathbb Z_{(q)}^\times)^{\otimes r}.
```
On each copy of the rational unit group use $`l(w)=\log|w|`$ at infinity, with no finite-place term. Then
```math
\boxed{\begin{aligned}
    \operatorname{red}_q^{\otimes r}\mathcal W_q
                          &=\mathcal R_q^\circ,\\
    \frac1q\, l^{\otimes r}(\mathcal W_q)
                          &=(-b)^r\operatorname{Reg}_E
                              + O_E((\log q)^{-1/2}).
 \end{aligned}}                                                     \tag{4}
```
The estimate allows dependence on the fixed basis, sections and lifts. No assumption of BSD enters either calculation.

**Proof of the error.** Write $`\lambda_1`$ for the shortest nonzero Euclidean length in $`L_q`$. A relation vector $`v\ne0`$ gives a nonzero rational point $`P(v)`$ reducing to $`O`$. Thus $`q`$ divides its $`x`$-denominator in a minimal integral model, and
```math
2\log q\le h_x(P(v))=v^{\mathsf T} Bv+O_E(1).
```
This proves $`\lambda_1\gg_E\sqrt{\log q}`$. Use a basis with orthogonality defect bounded in terms of $`r`$ alone, for example an LLL basis. For clarity, in a size-reduced LLL basis with parameter $`3/4`$ the squared orthogonalized lengths decrease by at most a factor 2 in one step. Each column norm is bounded by a constant depending only on the dimension times its orthogonalized length. Multiplying gives $`\prod_j\|U_j\|\ll_r \det U`$. The row norms of $`U^{-1}`$ are bounded by $`\prod_{a\ne j}\|U_a\|/\det U\ll_r 1/\lambda_1`$ by the cofactor formula. A sign change ensures positive orientation. The log matrix therefore satisfies
```math
(l(w_{ij}))=-bBU+O_E(1),\qquad
       (l(w_{ij}))U^{-1}=-bB+O_E((\log q)^{-1/2}).
```
Taking determinants, using $`I\det U=h`$ and $`h/q=1+O(q^{-1/2})`$, proves (4).

One can accelerate the estimate if larger points are acceptable. Replace $`U`$ in the point and section evaluations by $`q^k U`$ for fixed $`k\ge1`$, keeping the prefactor $`I`$. Reduction of each toric entry is unchanged because $`q^k\equiv1\bmod q-1`$. Divide the real answer by $`h q^{kr}`$ in place of $`q`$. The error is then $`O_E(q^{-k}(\log q)^{-1/2})`$. The factor $`h`$ in this last normalization is used only at infinity.

Even for the **original**, uncorrected lifts, one can retain the original finite tensor exactly. Use $`q^k U`$ with $`k\ge1`$, replace $`W`$ by $`Z`$, and use $`s_i(q^k X_j)`$. For each prime $`p`$ in the fixed finite support multiply this rational torus quotient by $`p`$ to the nearest multiple of $`q-1`$ to
```math
\sum_a q^k U_{aj}\,\ell_{i,p}(Z_{ia})/\log p .
```
The multiplier reduces to one, and its logarithm corrects the finite terms up to $`O_E(q)`$ per entry. Thus the finite reduction is exactly (1), and the real limit after division by $`h q^{kr}`$ is $`(-1)^r\operatorname{Reg}_E`$ with error $`O_E(q^{1-k}/\sqrt{\log q})`$. Formula (4) has the advantage of a fixed normalization and uses just a basis of the relation lattice.

## 4. The entries use only point denominators up to sign

Use a minimal integral equation, $`x(R)=a_R/d_R^2`$ in lowest terms, $`d_R>0`$. Increase $`b`$ in §2 so every $`bP_a`$ lies on the identity component of the Néron model at every finite prime. Multiplication by a common multiple of the finite component orders suffices. For row $`i`$, take
```math
S\in\{2P_i,4P_i,6P_i\},\qquad D_S=(S-P_i)-(S).
```
The translates represent $`t_{P_i}^*\mathcal O(O)\otimes\mathcal O(O)^{-1}`$ in $`\operatorname{Pic}^0`$. Use a section with divisor $`D_S`$ normalized at $`O`$. Since the three supports are disjoint they admit the compact sets required above. For $`X=bX_j`$ in one of these sets the following is an **exact** rational identity
```math
\boxed{\displaystyle
                   |w_{ij}|=\frac{d_{X-S}\,d_{P_i-S}}
                                       {d_{X+P_i-S}\,d_S}.}         \tag{5}
```
For absolute values no determination of signs is required. For finite reductions, (5) suffices on even exponents, and hence on all odd-order quotients. Squaring each entry retains the $`2^r`$ multiple of the full determinant.

**Local check.** On the connected Néron model at $`p`$, extend the degree-zero bundle with the divisor of closures restricted to this open scheme and normalize at the origin. Its group law is integral there. Indeed the generic multiplicative isomorphism on the product of the connected models has vertical divisor, and the special fiber of that product is irreducible. The order along this component is zero by the rigidification at the origins. The local logarithm therefore vanishes on integral lifts of the identity component by compactness. At $`X`$, the order in this model of the normalized section is
```math
v_p d_{X+P_i-S}-v_p d_{X-S}
       -v_p d_{P_i-S}+v_p d_S .
```
For each horizontal section the intersection is the order of approach of the difference point to $`O`$. This is the valuation of its $`x`$-denominator by the formal parameter, and is zero for points on different components. The last two terms subtract the order at $`O`$. Since the normalized lift $`(WU)_{ij}`$ has zero finite logarithms, $`v_p(w_{ij})`$ is the negative of the displayed expression. This proves (5) by unique factorization, including primes of bad reduction.

**Full sign.** Take $`b`$ even if the sign matters. Choose any rational section $`s'`$ of $`G_i`$ defined and nonzero at $`O,X_j`$, normalized at $`O`$. The unique rational function with
```math
\operatorname{div}(f)= b\operatorname{div}(s')-[b]^*D_S,\qquad
      f(O)=1
```
exists, since it is the quotient of $`[b]s'(Y)`$ by $`s_i([b]Y)`$ in the torus. Then $`\operatorname{sign}(w_{ij})=\operatorname{sign} f(X_j)`$. The other factors are the $`b`$-th power of the rational quotient of $`(ZU)_{ij}`$ by $`s'(X_j)`$ and a product of positive powers or inverses of the positive $`T_{ia}`$. This determines the sign over the rationals.

**Why this differs from §6 of the cyclotomic note.** Here the column arguments are constrained to the reduction kernel at the very prime used for the finite test. The real estimate comes from their escape to infinity in the Mordell–Weil lattice. The finite test uses the translated divisors and the index $`I`$. The unrestricted multiples in the other construction do not have these properties.

## 5. Arithmetic check in rank two

The program [`rational-check.cc`](../checks/rational-check.cc) uses GMP rational arithmetic on $`y^2+y=x^3+x^2-2x`$, with points $`(0,0),(1,0)`$. It takes $`b=1`$ and tests only the values modulo sign. This curve has trivial finite component groups. At each tested prime it uses the known sublattice $`h\mathbb Z^2`$ of $`L_q`$ and its basis change adding the first column to the second. For this sublattice the unscaled determinant of the reductions gives $`h\mathcal R_q`$, by the same polynomial identity as in (1). The real determinant is divided by $`h^2`$. This does not compute a shortest basis of $`L_q`$.

For each of two rows and three column arguments it checks the independence of (5) modulo sign at the three translates $`2P_i,4P_i,6P_i`$. For both rows it also checks the multiplicative relation of the three columns. The run with GCC, C++20 and GMP passed all 266 exact residue comparisons at the 19 indicated usable primes, from 23 to 503. Four other candidates in the program have a translate meeting the origin after reduction and were skipped. Sample real estimates using $`S=2P_i`$ are below. These logs use floating point, and no compact-set selection was enforced for this sample.

| $`q`$ | $`h`$ | Original basis | After column addition |
|---:|---:|---:|---:|
| 23 | 28 | 0.177789677 | 0.195831856 |
| 101 | 106 | 0.144229674 | 0.137046913 |
| 283 | 293 | 0.151463543 | 0.151377942 |
| 503 | 513 | 0.150845778 | 0.152076453 |

The reference regulator is approximately $`0.152460178`$ in [`numerics/curves.json`](../numerics/curves.json). This tests the arithmetic construction only. Its limit has not been identified with the leading modular-symbol value times the required factor.
