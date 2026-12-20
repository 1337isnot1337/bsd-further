# Recovering a two-Selmer subspace and its pairing from prime twists

Assume the rank-zero inputs of [`shifted-moments.md`](shifted-moments.md) §2. Let $`E/\mathbb Q`$ have positive rank, full $`S_3`$ image on $`T=E[2]`$, and an odd multiplicative prime $`p_0`$ at which the minimal discriminant valuation is odd. Write
```math
V=\operatorname{Sel}_2(E),\qquad m=\dim V,\qquad
 B=\text{the pullback of the Cassels–Tate pairing to }V
```
over $`\mathbb F_2`$, identifying $`1/2`$ with one. In particular $`m\ge1`$ and $`B`$ can be singular.

The aim is to obtain **both** $`V`$ and $`B`$ without choosing a basis of $`V`$ in advance. Let $`S`$ contain infinity, two and the bad primes. Use a known $`n`$-dimensional ambient space
```math
V\subseteq W\subseteq H^1(G_{\mathbb Q,S},T)
```
whose local classes at $`p_0`$ are unramified. For instance, take the full preimage of that unramified condition. The group on the right is finite by restriction to the two-division field and finiteness of the square classes unramified outside a finite set. The old Kummer condition at $`p_0`$ is the unramified line.

**Proposed bounds.** Given the ambient data in §1, at most $`5n^2`$ prime-twist central values in two rounds suffice to recover $`m`$, the embedded subspace $`V\subseteq W`$, and its alternating form $`B`$. With all primes chosen before reading any values, $`18n^2`$ suffice. A prime-twist measurement means the valuation
```math
u(q)=v_2\left(\frac{\sqrt q\,L(E^{(q)},1)}{\Omega_E\prod_\ell c_\ell(E)}\right)
     =v_2\left(\frac{\sum_{a=1}^{q-1}(\frac aq)S_E(a/q)}{\prod_\ell c_\ell(E)}\right),       \tag{1}
```
where $`u(q)=+\infty`$ for a zero and $`S_E`$ is the real modular symbol. One may truncate valuations above $`n`$ to $`n+1`$. The first round only needs their minimum and which primes attain it. The second needs a single bit per prime.

These are counts of values. The construction also requires finite Galois calculations, including cup products, a search for prescribed Frobenius elements and a finite search for families of binary matrices. It gives no bound for the prime sizes or total running time. The argument uses the governing-field method of [`cassels-signs.md`](cassels-signs.md) and the leading test of [`shifted-moments.md`](shifted-moments.md). Its additional data do not include the unknown local conditions defining $`V`$ inside $`W`$.

## 1. Prescribing a shift on the unknown subspace

Choose representatives $`x_i`$ of a basis of $`W`$. Arrange that their restrictions at $`p_0`$ factor through the unramified quotient with values in $`T^{I_{p_0}}`$, a line. An adjustment by a coboundary on the full Galois group suffices for this one embedding. Denote the Weil pairing by $`\langle\ ,\ \rangle`$, with values written as bits.

The individual products $`x_i\cup x_j`$ need not be globally trivial for this choice of ambient space. Use instead
```math
\mathcal L=\ker\!\left(
     \bigwedge^2 W\longrightarrow H^2(\mathbb Q,\mu_2),\
                x\wedge y\longmapsto[x\cup y]\right).
```
The map is well-defined. The invariant quadratic form $`Q(v)={\bf1}_{v\ne0}`$ on the plane $`T`$ has polarization the Weil pairing, so $`x\cup x=d(Q\circ x)`$. Symmetry on cohomology follows too. We have $`\bigwedge^2 V\subseteq\mathcal L`$ by local Kummer self-duality and the Brauer local-global injection. Thus one needs to compute the kernel using $`W`$, with no decision as to which of its elements are Selmer classes.

Choose scalar cochains $`k_l`$ linearly for $`l\in\mathcal L`$, with
```math
dk_l=\sum_{i<j}l_{ij}\,x_i\cup x_j .
```
They may be taken unramified outside $`S`$ and at $`p_0`$. At each extraneous odd prime the restriction to inertia is a character because the right side vanishes with one inertia argument. At $`p_0`$ the right side vanishes on the whole decomposition group. For a basis of $`\mathcal L`$, kill the unwanted inertia characters by adding the quadratic character of the product of the corresponding odd primes. The possibility of an extra sign at infinity or extra ramification at two causes no problem.

Record the action $`g`$ on $`T`$, the tuple $`v_i=x_i`$ and the central coordinates $`z(l)=k_l`$. All cochains are continuous and have finite image, so the record factors through a finite Galois group. Its multiplication is
```math
(g,v,z)(g',v',z')=
 \left(gg',v+gv',z+z'+
      \left[l\longmapsto\sum_{i<j}l_{ij}\langle v_i,gv'_j\rangle\right]\right).
```
The projection to $`T^n\rtimes S_3`$ is onto by the independence argument of [`shifted-moments.md`](shifted-moments.md) §5, applied to $`W`$. Commutators with linear part one and vectors supported on two different slots give the functional $`l\mapsto l_{ij}`$ for every $`i<j`$, by using two vectors pairing to one. Thus every $`z\in\mathcal L^\vee`$ occurs over every $`(g,v)`$. The abelianization is the sign quotient, since these commutators contain the center of coordinates and $`T`$ has zero coinvariants.

For $`x=\sum a_i x_i`$, $`y=\sum b_i x_i`$ with $`x\wedge y\in\mathcal L`$, a scalar cochain with differential $`x\cup y`$ is
```math
k_{xy}= k_{x\wedge y}
      +\sum_i a_i b_i Q(x_i)
      +\sum_{i<j}a_j b_i\langle x_i,x_j\rangle.                    \tag{2}
```
The last pairing is evaluated pointwise on the same Galois element. Its differential interchanges the order in the cup product by adding $`x_i\cup x_j+x_j\cup x_i`$. This explains both correction terms. All choices so far can be made from $`W`$ and the Galois module.

## 2. Two types of primes

Let $`J`$ be any alternating form on $`W`$, and let $`a\in W^\vee`$ have coordinates $`a_i`$ in the dual basis. For each measurement prescribe a new prime $`q\notin S`$, $`q\equiv1\bmod 8`$, as follows.

* For a three-cycle use $`g`$ a three-cycle, all $`v_i=0`$, and $`z(l)=\sum l_{ij}J_{ij}`$. Require $`q`$ locally square at all odd bad places.
* For a transposition use $`g`$ a transposition and choose $`t\in T`$ outside $`(g-1)T`$. Put $`v_i=a_i t`$ and $`z(l)=\sum l_{ij}(J_{ij}+a_i a_j)`$. Require $`q`$ locally square at all odd bad places except $`p_0`$, and a nonsquare unit there.

The sign quotient cuts out the discriminant field. By quadratic reciprocity and the odd valuation at $`p_0`$ these congruences give exactly the indicated signs. This proves compatibility in the cyclotomic compositum, hence existence by Chebotarev. Choose a local embedding giving the specified Frobenius representative. The actual local pairing is independent of that choice.

At a three-cycle the local old condition is zero. At a transposition the projection of the old localization to $`T/(g-1)T`$ is $`a`$. On the common kernel of localization the value of (2) at Frobenius is $`J(x,y)`$ in both cases. Indeed at a transposition the last sum in (2) vanishes since all $`v_i`$ belong to one line. The diagonal correction and the $`a_i a_j`$ part of $`z`$ together contribute $`a(x)a(y)=0`$. This correction matters for an arbitrary $`a`$.

For $`x,y\in V`$ in that kernel the twisted Cassels–Tate pairing therefore equals
```math
B(x,y)+J(x,y).                             \tag{3}
```
For clarity, apply the cochain comparison of [`cassels-signs.md`](cassels-signs.md) §4 with the trivialization (2). At the new prime the cocycles are zero on the whole decomposition group, by the chosen values $`v_i`$ and unramifiedness. The change is the cup product of the ramified character with $`k_{xy}`$, giving its unramified Frobenius bit. At $`p_0`$ all restrictions $`x,y,k_{xy}`$ are unramified, with the first two in the connected torus two-torsion. The two local primitives and their halves can be taken over the maximal unramified extension in the identity components by Lang's theorem and Hensel lifting. The change there is unramified. Other bad places, two and infinity split, and the remaining good odd places give unramified changes. This proves (3) also for classes without rational point representatives.

Write $`b(q)={\bf1}_{u(q)=m}`$. All $`u(q)\ge m`$ by (4) of the quadratic quotient note. The equality test there now says
```math
\begin{array}{ll}
 \text{three-cycle:}& b(q)=\det(B+J|_V),\\[2mm]
 \text{transposition:}&
 b(q)=\det\begin{pmatrix} B+J|_V & a|_V\\ (a|_V)^t&0\end{pmatrix}.
 \end{array}                                                        \tag{4}
```
In the second line $`a|_V`$ is written as a column. If zero the localization is not onto and the last column vanishes. Otherwise expansion in a basis adapted to its kernel gives (3) restricted to that kernel. The first line can be nonzero only for even $`m`$, the second only for odd $`m`$.

## 3. A first round that finds the dimension

For even $`m`$ use the three-cycle matrix on $`V`$. For odd $`m`$ use the transposition matrix on $`V\oplus\mathbb F_2`$. Write $`U`$ for this even-dimensional space, $`H`$ for $`W`$ or $`W\oplus\mathbb F_2`$ respectively, and $`B_0`$ for $`B`$ extended by zero on the extra coordinate if present. The relevant matrix in (4) is
```math
F=B_0+R|_U
```
with $`R`$ an arbitrary alternating form on $`H`$. A uniform pair $`(J,a)`$ gives a uniform $`R`$ for either parity of $`m`$. Restriction to $`U`$ is onto, so $`F`$ is uniform alternating, regardless of $`B`$.

In even dimension $`d`$ the probability of nonsingularity is
```math
p_d=\prod_{j=1}^{d/2}(1-2^{1-2j})\ \ge\ 5/12.          \tag{5}
```
For example, the first row off the diagonal is nonzero with probability $`1-2^{1-d}`$. Choose a pivot pair using that row. Conditioned on the two rows, eliminating them leaves a uniform alternating matrix in dimension $`d-2`$. This proves the formula, and after the first factor the sum of the excluded probabilities is at most $`1/6`$.

There are at most $`2^{n^2}`$ subspaces, by spanning lists of length $`n`$, and at most $`2^{n(n-1)/2}`$ alternating forms on each. A list of $`2n^2`$ independent uniform pairs therefore misses at least one candidate $`(V,B)`$ with probability at most
```math
2^{3n^2/2}(7/12)^{2n^2}<1 .
```
Choose a list that misses none. The property is checkable by exhaustive finite linear algebra before choosing the primes. For each pair take the two prime types in §2. By (4) the minimum of the $`4n^2`$ valuations is $`m`$, and at any minimizer we now have a known shift $`R`$ with $`F`$ nonsingular.

## 4. Reading an inverse in the second round

Let $`L:U\hookrightarrow H`$ be the unknown inclusion matrix in any basis of $`U`$ and the fixed ambient coordinates. For coordinate functionals $`e_i,e_j`$ on $`H`$ use another prime of the same type as the minimizer with shift
$`R+e_i\wedge e_j`$. When one functional is the extra coordinate, this changes the localization label $`a`$ alone. For $`i<j`$ the new bit is
```math
\det\left(F+(L^te_i)(L^te_j)^t+(L^te_j)(L^te_i)^t\right)
              = 1+\left(L F^{-1} L^t\right)_{ij}.                 \tag{6}
```
Indeed $`\det F=1`$, its inverse is alternating, and the two-by-two determinant lemma gives the square of the right side, equal to itself over $`\mathbb F_2`$.

We thus know $`\Pi=LF^{-1}L^t`$. Its image is $`U`$ in the ambient space since $`L^t`$ is onto. This recovers $`V`$ by projection to $`W`$. Choose a basis of the recovered $`U`$ with inclusion matrix $`L_0`$ and any left inverse $`C`$ of $`L_0`$. Then $`C\Pi C^t`$ is the inverse of $`F`$ in that basis. Invert it, subtract the known restriction of $`R`$, and use the original summand to recover $`B`$. The total number of values is at most
```math
4n^2+\binom{n+1}2\le5n^2 .
```
This argument uses a prime for each measurement, including all the inverse entries. Equivalently, in the even case, the extra bit in (6) asks whether the two coordinate constraints are independent and the form on their common kernel is nonsingular.

## 5. Choosing all primes in advance

We give a distance bound for the binary functions of $`R`$ used in §3. Fix two different candidates of the same dimension $`m`$. On the even-dimensional spaces $`U,U'`$ of dimension $`d`$, the two functions
```math
f(R)={\bf1}_{B_0+R|_U\ \mathrm{nonsingular}},\qquad
      f'(R)={\bf1}_{B'_0+R|_{U'}\ \mathrm{nonsingular}}
```
disagree with probability at least $`p_d/2\ge5/24`$.

If $`U\ne U'`$, take a functional $`a_0`$ zero on $`U'`$ and nonzero on $`U`$, and translate $`R`$ by $`a_0\wedge b_0`$ for a uniform independent $`b_0`$. This preserves $`f'`$. Given that $`F`$ is nonsingular, (6) says the shift toggles $`f`$ with probability $`1/2`$, since $`F^{-1}a_0|_U`$ is a nonzero vector. By reversibility the reverse toggle has the same probability, so the total toggle probability is $`p_d`$. At least one end of each toggle disagrees with $`f'`$, giving the claimed bound.

If $`U=U'`$, we compare nonsingularity on the full space of alternating matrices with its translate by a fixed nonzero matrix $`\Delta=B_0+B'_0`$. For $`\Delta=a_0\wedge b_0`$ of rank two, conditional on nonsingularity, $`F^{-1}a_0`$ is uniform among the nonzero vectors of $`\ker a_0`$. This follows by change of basis fixing $`a_0`$. The probability that $`b_0`$ takes value one there is $`2^{d-2}/(2^{d-1}-1)>1/2`$. By (6) and reversibility the distance for this translation is at least $`p_d`$.

For higher rank choose $`v`$ with $`\Delta(v,-)\ne0`$ and a functional $`l`$ vanishing at $`v`$, independent of $`\Delta(v,-)`$. The invertible map $`P:x\mapsto x+l(x)v`$ satisfies
```math
\Delta+P^t\Delta P=l\wedge\Delta(v,-).
```
Translation distances for $`\Delta`$ and $`P^t\Delta P`$ are equal by invariance under basis change. Their sum is at least the distance for the displayed rank-two translation by the triangle inequality. This proves the distance estimate.

Choose $`9n^2`$ independent uniform pairs $`(J,a)`$ and test both prime types for each. Put $`T_n=2^{3n^2/2}`$. The probability of missing a candidate or failing to distinguish a pair of the same dimension is at most
```math
T_n(7/12)^{9n^2}
                    +\tfrac12 T_n^2(19/24)^{9n^2}<1.
```
Here $`2^{3/2}(7/12)^9<1/2`$ and $`8(19/24)^9<1`$. A successful list can again be found by finite search. Read $`m`$ by the minimum, then identify $`V,B`$ by their unique pattern among candidates of that dimension. This proves the bound of $`18n^2`$ prime values with no second round.

## 6. Finite checks and the limitation

The companion program [`selmer-recovery-check.py`](../checks/selmer-recovery-check.py) uses the independent localization test in (5) of [`shifted-moments.md`](shifted-moments.md). It constructs the common kernel explicitly. It checks (6), the image and the recovered pairing for all nonzero subspaces in ambient dimensions one through four, every alternating form on each, and all shifts of the relevant type that give a nonsingular matrix. It also checks the shifted-prime answer against the calculation with two additional localization constraints.

| Ambient dimension | Nonzero subspaces | Subspace and form pairs | Successful inverse reconstructions |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 4 | 5 | 14 |
| 3 | 15 | 29 | 504 |
| 4 | 66 | 269 | 65,472 |

The program checked 11,820 distances between distinct candidates of equal dimension and 262,144 instances of the diagonal correction at a transposition. There were also 1,080 successful examples in dimensions 5, 6, 7, 8, 10 and 12. These checks concern the linear algebra. They do not construct the governing fields or prove (3) for arithmetic curves.

Given the rational rank, $`m-r`$ gives $`\dim\mathrm{Ш}(E)[2]`$. The radical of $`B`$ gives the image of the four-Selmer group in $`V`$ by Cassels–Tate duality. Higher layers need more information. The construction here supplies no real normalization of $`L^{(r)}(E,1)`$.
