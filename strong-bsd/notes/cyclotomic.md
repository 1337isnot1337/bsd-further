# A cyclotomic unit tensor for both kinds of moments

Let $`E/\mathbb Q`$ have conductor $`N`$ and positive analytic rank $`r`$. Use the plus modular symbols $`S`$, the Mellin kernel $`W_r`$ and $`Q=\sqrt N/(2\pi)`$ from [`symbols.md`](symbols.md). Fix a denominator $`D>0`$ such that $`D S(x)\in\mathbb Z`$ for every rational $`x`$.

## 1. The tensor

For each prime $`q\nmid 6N`$ let $`\zeta=\exp(2\pi i/q)`$, $`\mathfrak q=(1-\zeta)`$ and put
```math
e_a=\frac{1-\zeta^a}{1-\zeta},\qquad
     \mathcal T_q=\sum_{a=1}^{q-1} D S(a/q)\,e_a^{\otimes r}
             \in(\mathbb Z[\zeta]^\times)^{\otimes_{\mathbb Z} r}.
```
The tensor product uses multiplicative groups viewed as abelian groups. The $`e_a`$ are cyclotomic units since numerator and denominator generate the same prime. Reduction modulo $`\mathfrak q`$ gives $`e_a\mapsto a\in\mathbb F_q^\times`$. Therefore
```math
\operatorname{red}_{\mathfrak q}^{\otimes r}\mathcal T_q
                      =\sum_{a=1}^{q-1}D S(a/q)\,a^{\otimes r}.    \tag{1}
```
This is the exact finite tensor of the modular-symbol calculation. For any residue exponent $`\lambda:\mathbb F_q^\times\to\mathbb Z/m`$, contracting all factors and multiplying gives the degree-$`r`$ moment modulo $`m`$.

Here is a real contraction of the **same** tensor. For the embedding $`\sigma_j:\zeta\mapsto\zeta^j`$ write
```math
\begin{aligned}
 A_q(u)&=\frac2q\sum_{j=1}^{q-1}\cos(2\pi j/q)\log|\sigma_j u|,\\
 H_q(u)&=\sum_{j=1}^{q-1}d_j\log|\sigma_j u|,\qquad
 d_j=-4\sum_{m\mid j} W_r(m/Q)\frac{\mu(j/m)}{j/m}.
 \end{aligned}
```
The coefficients $`d_j`$ depend on the conductor and the rank and are independent of the modular symbols.

**Claim.** With the positive-rank lower vanishings,
```math
\boxed{\displaystyle
 \frac{(H_q\otimes A_q^{\otimes(r-1)})(\mathcal T_q)}{qD}
   =\frac{C_E}{\Omega_E}+O_{E,r,\epsilon}(q^{-1/4+\epsilon}).}     \tag{2}
```
For $`r=1`$ only the first factor occurs. The product notation includes multiplication of the real outputs. The result also holds after appending the fixed rational motivic factor $`B_\circ`$ of the symbol-regulator calculation, or applying its ordinary regulator on that factor.

## 2. Proof

Write $`L(x)=\log|2\sin(\pi x)|`$, so that
```math
\log|\sigma_j e_a|=L(ja/q)-L(j/q).
```
On the nonzero grid points the Fourier expansion
```math
L(x)=-\sum_{n\le q^2}\cos(2\pi n x)/n+O(1/q)
```
is uniform by geometric summation and partial summation. For $`s\not\equiv0\bmod q`$ let $`|s|_q`$ be the absolute least signed residue. Orthogonality on the grid gives
```math
-\frac2q\sum_{j=1}^{q-1}\cos(2\pi s j/q)L(j/q)
                    =\frac1{|s|_q}+O((\log q)/q).
```
The matched positive indices lie in the two classes $`\pm s\bmod q`$. After removing the smallest index their reciprocal sum is $`O((\log q)/q)`$, and deleting the grid point zero costs the same amount in the truncated series. Consequently
```math
A_q(e_a)=1-\frac1{|a^{-1}|_q}+O((\log q)/q),\qquad
 \frac1q\sum_a|A_q(e_a)^{r-1}-1|\ll_r\frac{\log q}{q}.             \tag{3}
```
All sums in $`a`$ run over nonzero residues. The first estimate is uniform, including the two exceptional residues $`\pm1`$.

By exponential decay of $`W_r`$ we have $`|d_j|\ll_{E,r}1/j`$, and hence $`\sup_a|H_q(e_a)|\ll_{E,r}\log^2 q`$. Also $`S(a/q)=O_E(\log q)`$ by the modular-symbol calculation. Thus replacing $`A_q(e_a)^{r-1}`$ by one in (2) costs $`O_{E,r}(\log^4 q/q)`$. The constant $`-\sum d_j L(j/q)`$ then drops out exactly, because $`\sum_aS(a/q)=(a_q-2)L(E,1)/\Omega_E=0`$.

For the remaining expression set $`K(x)=4\sum_{m\ge1}W_r(m/Q)\cos(2\pi m x)`$. We show
```math
\frac1q\sum_a\left|\sum_{j<q}d_j L(ja/q)-K(a/q)\right|
                    \ll_{E,r,\epsilon} q^{-1/2+\epsilon}.          \tag{4}
```
All $`j`$ are positive. Truncating the logarithm series at $`q^2`$ costs $`O((\log q)/q)`$ uniformly after summation. At frequency $`n<q`$ the cosine coefficient is exactly
```math
-\frac1n\sum_{j\mid n} j d_j=4W_r(n/Q)
```
by Möbius inversion. At $`q\le n<q^3`$ its absolute value is $`\ll_{E,r}\tau(n)/n`$, since only divisors $`j<q`$ with $`n/j\le q^2`$ contribute. For any residue modulo $`q`$, the sum of these upper bounds over that residue is $`O_{E,r,\epsilon}(q^{-1+\epsilon})`$ by the divisor bound and the harmonic series. Folding the cosines into complex exponentials and applying finite Parseval on all $`q`$ points gives a root mean square $`O(q^{-1/2+\epsilon})`$ for the tail of this trigonometric polynomial. The tail of $`K`$ is exponentially small. This proves (4).

It follows that the left side of (2) differs from $`q^{-1}\sum_a S(a/q)K(a/q)`$ by $`O_{E,r,\epsilon}(q^{-1/2+\epsilon})`$. Equation (1) of the modular-symbol note gives (2).

## 3. One contraction that also evaluates rational heights

There is considerable freedom in the embedding functionals. The following choice keeps (2) with the same error but evaluates logarithms of small positive integers as well. Let $`J=\lfloor\sqrt q\rfloor`$, and set
```math
\begin{aligned}
 F_q(u)&=J^{-1}\sum_{1\le j\le J}\log|\sigma_j u|,
 &c_q&=J^{-1}\sum_{1\le j\le J}L(j/q),\\
 A_q^\ast&=F_q+(1+c_q)A_q,\qquad&
 H_q^\ast(u)&=\sum_{j\le J}d_j\log|\sigma_j u|
                   +\left(1-\sum_{j\le J}d_j\right)F_q(u).
 \end{aligned}
```
Use $`\mathcal L_q=H_q^\ast\otimes(A_q^\ast)^{\otimes(r-1)}`$. There are two estimates:
```math
\begin{aligned}
 (qD)^{-1}\mathcal L_q(\mathcal T_q)&= C_E/\Omega_E+
                               O_{E,r,\epsilon}(q^{-1/4+\epsilon}),\\
 H_q^\ast(\sigma_2 e_b),\ A_q^\ast(\sigma_2 e_b)
     &=\log b+O_E(q^{-1/2}\log^2 q)
                       \qquad(1\le b\le q^{1/4}).
 \end{aligned}                                                       \tag{5}
```
The second line means that each functional has the indicated estimate. The automorphism $`\sigma_2`$ acts trivially on reduction.

For the first assertion, run the argument of (4) with truncation $`j\le J`$. Frequencies up to $`J`$ match exactly. The intermediate terms $`J<n<q`$ have root mean square $`O(J^{-1/2+\epsilon})`$ by the bound $`O(\tau(n)/n)`$, and the terms $`n\ge q`$ have the old bound. Moreover
```math
\left(\frac1q\sum_{a=1}^{q-1}
             \left|J^{-1}\sum_{j\le J} L(ja/q)\right|^2\right)^{1/2}
                  \ll_\epsilon q^{-1/4+\epsilon}.
```
Indeed the truncated cosine coefficient of the average is bounded by $`\tau(n)\min(1/J,1/n)`$ and the same Parseval proof applies. Thus $`F_q(e_a)`$ equals $`-c_q`$ up to this root mean square error. By (3), $`A_q^\ast(e_a)`$ is 1 up to a mean absolute error of the same order. On the entire nonzero grid all factors have size at most $`O_E(\log^2 q)`$. Hence replacing each $`A_q^\ast(e_a)`$ by one and $`H_q^\ast(e_a)`$ by $`K(a/q)`$ plus a constant in the contraction costs $`O_{E,r,\epsilon}(q^{-1/4+\epsilon})`$, allowing smaller intermediate $`\epsilon`$'s. Constants again drop out by the vanishing central value.

For the second assertion, $`\sigma_2 e_b=e_{2b}/e_2`$. Uniformly for $`j\le J`$ the logarithm in the $`j`$-th embedding is
```math
L(2jb/q)-L(2j/q)=\log b+O(q^{-1/2}).
```
This follows from the Taylor bound for $`\sin x/x`$. For $`2\le n\le 2q^{1/4}`$, the absolute least inverse of $`n`$ modulo $`q`$ is at least $`(q-1)/n`$. Applying (3) by subtraction gives $`A_q(e_{2b}/e_2)\ll (b+\log q)/q`$. These estimates prove (5), including $`b=1`$.

## 4. The height tensor

Let $`P_1,\ldots,P_r`$ be a full free basis, using rank equality. Write $`x(P)=a_P/b_P^2`$ in lowest terms with $`b_P>0`$ in a fixed minimal integral model. Use sequences $`m\to\infty`$ along which all $`mP_i,m(P_i+P_j)`$ stay in a compact subset of $`E(\mathbb R)\setminus\{O\}`$. Such sequences exist by simultaneous recurrence on a compact group near the tuple at any fixed nonzero multiple. One may require the multiples to lie in any fixed progression through that multiple.

Take $`q`$ large enough that the indicated denominators are at most $`q^{1/4}`$. In additive notation for the unit group put
```math
\begin{aligned}
 C_q(b)&=\sigma_2 e_b,\\
 Y_{ij}(m,q)&=C_q(b_{m(P_i+P_j)})-C_q(b_{mP_i})-C_q(b_{mP_j}),\\
 \mathcal Y_{m,q}&=m^{-2r}\sum_{\pi\in S_r}\operatorname{sgn}(\pi)
                Y_{1,\pi(1)}\otimes\cdots\otimes Y_{r,\pi(r)}.
 \end{aligned}
```
Use rational coefficients at the real place. For reduction to a finite group of prime-power order we only divide by $`m`$ when it is invertible in that group. Then
```math
\mathcal L_q(\mathcal Y_{m,q})
                         =\operatorname{Reg}_E+O_E(m^{-2}),         \tag{6}
```
where the constant may also depend on the chosen compact set. Indeed the bounded difference of canonical and naive heights gives
```math
2\log b_{mP}=m^2 B(P,P)+O_E(1)
```
for all the points used, since $`\log^+|x(mP)|`$ is bounded there. Polarizing and applying (5) shows that each contracted matrix row divided by $`m^2`$ is the corresponding height row up to $`O_E(m^{-2})`$. Take the determinant.

Write $`g_E=\#\mathrm{Ш}(E)\prod c_p/|E(\mathbb Q)_{\rm tors}|^2`$, assuming finiteness. Thus on these sequences strong BSD is exactly the assertion
```math
\mathcal L_q\!\left(\frac{\mathcal T_q}{qD}
                                  -g_E\mathcal Y_{m,q}\right)\to0.   \tag{7}
```
This provides the same units, the same embeddings and the same functional on both tensors. It does not yet identify the outputs.

## 5. Nonzero simultaneous finite comparisons for non-CM curves

The following comparison concerns the arithmetic tensor and the finite Frobenius regulator $`\mathcal R_q`$ of equations (8)–(9) in [`symbols.md`](symbols.md). It does **not** assume the comparison of that finite regulator with modular-symbol moments. It uses the ordinary adelic open image theorem for non-CM curves, Kummer theory and Chebotarev.

**Claim.** Suppose $`E`$ has no CM. There is a finite set of primes $`B_0`$ such that the following is possible. Fix arbitrary units $`v_\ell\in\mathbb Z_\ell^\times`$ for $`\ell\notin B_0`$. There are increasing $`m_j`$ satisfying the archimedean condition of §4 and increasing primes $`q_j`$ as large as desired after $`m_j`$ is fixed. Let
```math
n_j=\prod_{\ell\le j,\,\ell\notin B_0}\ell^j.
```
One can require $`n_j\mid q_j-1`$ and choose surjective even exponents $`\lambda_j:\mathbb F_{q_j}^\times\to\mathbb Z/n_j`$ such that, modulo $`n_j`$,
```math
\boxed{\displaystyle
  \lambda_j^{\otimes r}\mathcal R_{q_j}
     =v\,(\lambda_j\circ\operatorname{red}_{\mathfrak q_j})^{\otimes r}
                                      \mathcal Y_{m_j,q_j},}        \tag{8}
```
with **both sides units**. Here $`v`$ is the reduction of the prescribed tuple, and the outputs are multiplied in $`\mathbb Z/n_j`$. The reduction on the right uses the same exponent as on the left. The exponents can kill any prescribed fixed finite list of nonzero rationals, specified before the construction. The assertion concerns arbitrary large primes satisfying the construction, not all primes.

### A fixed valuation matrix

Choose an initial finite set $`B'`$ containing 2, the bad primes, the supports of the prescribed rationals and the bad places of the 1-motive defined using the chosen rational lifts. For $`s`$ prime let $`V_s(m)`$ be the symmetric matrix with entries
```math
v_s(b_{m(P_i+P_j)})-v_s(b_{mP_i})-v_s(b_{mP_j}).
```
First let $`m`$ tend to infinity while all the real and $`s`$-adic points for $`s\in B'`$ return to fixed neighborhoods of their values at $`m=1`$. This is simultaneous recurrence in a finite product of compact groups. The valuations at $`B'`$ are constant on sufficiently small neighborhoods since none of the points is zero. By the calculation of §4,
```math
m^{-2}\sum_{s\notin B'}(\log s)V_s(m)\to B ,
```
where $`B`$ is the positive definite height matrix. Thus for some fixed $`m_0`$ the finite linear combination is nonsingular. Its determinant as a polynomial in the coefficients is nonzero, so some *integers* $`z_s`$, supported on a finite set $`S`$ disjoint from $`B'`$, give
```math
T=\sum_{s\in S}z_s V_s(m_0),\qquad \det T\ne0,\qquad
                      T_0=m_0^{-2}T .
```
Enlarge $`B_0`$ to contain $`B'`$, $`S`$, all primes dividing $`m_0\det T`$, and the finitely many exceptional primes in the Galois argument below.

Now choose $`m_j\equiv m_0\bmod n_j`$ returning to the fixed real neighborhoods at $`m_0`$ and to sufficiently small $`s`$-adic neighborhoods at $`m_0`$ for $`s\in S`$. For each $`j`$ use recurrence of multiples of the tuple multiplied by $`n_j`$ and then translate by $`m_0`$. This gives $`V_s(m_j)=V_s(m_0)`$ for $`s\in S`$ and the bounds needed for (6).

### Independent arithmetic actions

Use the Tate matrices of (9) in the modular-symbol note. At every $`\ell\notin B_0`$ take symplectic coordinates with compatible generators of the Tate lines. Choose dual splittings for the path and polarized extension blocks. On the cyclotomic kernel a zero point-translation block $`X`$ then implies $`L=0`$ by the dual Kummer description.

By Serre's adelic open image theorem the full image contains the unrestricted product of the $`\mathrm{GL}_2(\mathbb Z_\ell)`$ outside finitely many primes, with identity components at the excluded primes. On the kernel $`J`$ of the full elliptic action the Kummer columns of the free basis map onto $`\prod_{\ell\notin B_0}(\mathbb Z_\ell^2)^r`$. Indeed for each large $`\ell`$ the central element equal to $`-I`$ at $`\ell`$ and identity elsewhere kills the first cohomology of the adelic image on $`E[\ell]`$ by the central scalar argument. Restriction to $`J`$ thus detects the independent Kummer classes of the basis modulo $`\ell`$. The image modulo $`\ell`$ is a submodule of a sum of $`r`$ copies of the simple standard module with scalar endomorphisms, hence must be the full sum. Lift by Nakayama. The image on $`J`$ is a closed additive subgroup, hence stable under profinite integer multiplication including the idempotents separating the primes. This yields simultaneous surjectivity.

Take lifts of the upper and lower unipotent matrices with entry 1 outside $`B_0`$, and of the identity at the other primes. Both fix all roots of unity. Multiply by elements of $`J`$ to make their $`X`$ blocks zero outside $`B_0`$. Their $`L`$ blocks there are also zero. Their commutator has elliptic block
```math
T_\ast=\left[\begin{pmatrix}1&1\\0&1\end{pmatrix},
             \begin{pmatrix}1&0\\1&1\end{pmatrix}\right],
 \qquad \det(T_\ast-I)=-1
```
at every retained prime. Its off-diagonal blocks there vanish since the remaining toric translation blocks add. It fixes every radical of a rational number, as the cyclotomic kernel acts by commuting translations on such radicals.

By taking products of commutators from $`J`$ one can prescribe the upper-right block $`K`$ to be any symmetric matrix simultaneously at the retained primes. Indeed the commutator has entries, up to a common sign, $`e(x_i,y_j)+e(x_j,y_i)`$ for the alternating Weil form. Supported vectors yield each elementary symmetric matrix, with the diagonal factor 2 invertible. These operations still fix all rational radicals. Prescribe
```math
K_\ell=\operatorname{diag}(-v_\ell\det T_0,1,\ldots,1).
```
For $`v_\ell=-1`$ one can instead take $`K_\ell=T_0`$ and match the entire normalized valuation matrix. The determinant in (9) of the modular-symbol note at the resulting element is $`v_\ell\det T_0`$.

For each $`s\in S`$, a tame inertia element at $`s`$ can be chosen to act on all rational radicals of orders supported outside $`B_0`$ by the exponent $`z_s v_s(\cdot)`$ in the fixed root bases. This is the action on roots of a uniformizer. Roots of local units of these orders are unramified. The element fixes all roots of unity of these orders, and acts trivially on the retained 1-motive representations by good reduction outside $`B'`$. Multiply the preceding element by these inertia elements. This supplies the prescribed radical action without changing the determinant.

### Finite realization

Apply Chebotarev at stage $`j`$ in the finite normal extension cut out by the 1-motive modulo $`n_j`$, the roots of unity of that order, and the $`n_j`$-th roots of the finitely many denominators at $`m_j`$ and the prescribed fixed data. Choose a prime above $`q_j`$ giving the specified Frobenius representative. Its residue field on the roots of unity is $`\mathbb F_{q_j}`$ because $`q_j\equiv1\bmod n_j`$. We can take $`q_j`$ as large as required, in particular large enough for §4. Let $`\lambda_j`$ be the exponent of the power $`(q_j-1)/n_j`$ in the reduced compatible root basis. This is onto and even since $`n_j`$ is odd. The action on a rational radical gives exactly this exponent on its residue. Thus the normalized entries of $`Y`$ under reduction and $`\lambda_j`$ are the entries of $`T_0`$ modulo $`n_j`$, while the finite Frobenius determinant is $`v\det T_0`$ by (9) of the modular-symbol note. This proves (8).

The support $`S`$ remains fixed here. The exponents need not kill an increasing list of all rational primes. In particular this construction does not justify imposing an unrestricted family of extra splitting conditions in a Selmer comparison. Even where the modular-symbol comparison is available it is a separate input. Formula (8) shows that selecting the ratio of the two arithmetic reductions by Frobenius cannot alone yield (7).

## 6. Every finite matrix at the same prime

A stronger result handles the increasing splitting conditions, the small coefficient primes and CM. It also eliminates the freedom to choose a different prime for each tested matrix. It applies to the particular lifts from §4.

Fix a Galois element $`g`$ fixing all roots of unity and all radicals of rational numbers. One may use any of the elements in the proof of (12) of [`symbols.md`](symbols.md) when that construction applies. Also fix a finite normal extension $`F/\mathbb Q`$. There is an even integer $`A>0`$ depending only on $`E`$ such that the following holds at every sufficiently large stage $`j`$. Put $`n=j!`$, $`M=A^2 n`$.

* There is one prime $`q=q_j\equiv1\bmod 2M`$ and one choice of Frobenius above it matching $`g`$ on $`F`$, the 1-motive modulo $`M`$, and the $`M`$-th roots of the first $`j`$ primes. Thus the Frobenius tensor modulo $`M`$ is fixed. Write $`\lambda:\mathbb F_q^\times\to\mathbb Z/M`$ for the associated exponent as in §5.
* For **every** symmetric matrix $`U`$ over $`\mathbb Z/n`$ there is a positive integer $`m=m_U=A k`$ with $`k\equiv1\bmod M`$, such that the §4 denominators are at most $`q^{1/4}`$ and
```math
\boxed{\quad
        \big(\lambda(\operatorname{red}_{\mathfrak q}Y_{ab}(m,q))\big)_{ab}
                 =m^2 U\pmod {A^2 n} .\quad}                        \tag{9}
```
Any lifts of the entries on the right give the same answer. In particular one can divide the entries by $`A^2`$ and then by $`k^2`$ modulo $`n`$ to recover the entire target. No inversion of $`A`$ is used.
* We may take all the $`m_U`$ in one interval $`[X,2X]`$ with $`X`$ as large as desired, all the tuples $`(m_U P_a)_a`$ arbitrarily close to $`(A P_a)_a`$ at infinity, and $`q`$ arbitrarily large after these choices. In particular every real determinant in (6) is $`\operatorname{Reg}_E+O_E(X^{-2})`$ with a uniform constant. The finite determinants after the indicated divisions attain **every** value modulo $`n`$ since the diagonals $`(u,1,\ldots,1)`$ are available.

### Choosing the primes in the denominators

Use Serre's open image theorem in the non-CM case. In the CM case use the classical open image theorem over the CM field in the adelic units of the endomorphism order. Outside a finite set $`B`$ containing 2, these images contain the independent unrestricted factors, with identity on $`B`$. At the primes $`p`$ in $`B`$ the image contains a product of small open neighborhoods of the identity in the corresponding groups. Choose a scalar $`c_p\ne1`$ in each neighborhood and take
```math
A=\prod_{p\in B}p^{2v_p(c_p-1)}.
```
We take $`c_2`$ odd. Enlarge $`j`$ to include $`B`$ among the primes dividing $`n`$.

Choose an auxiliary prime $`\ell> \max(j,5)`$, split in the CM field if applicable. The Kummer image of the kernel of the full elliptic Tate action is all of $`E[\ell]^r`$, by the argument of §5. In the CM case one uses the full image over $`\mathbb Q`$ in this argument. It contains the split diagonal group and an element interchanging the two lines by complex conjugation, so the plane is simple with scalar endomorphisms. The adelic element that is $`-I`$ at $`\ell`$ and identity elsewhere is still central.

For each of the $`r+\binom r2`$ slots to be specified below choose a distinct good prime $`s`$ larger than $`\ell`$ and the $`j`$-th prime and outside the ramification of $`F`$ and the bad support of the 1-motive. We impose the following Frobenius data at $`s`$:

1. At $`p\in B`$ approximate $`c_p I`$ closely enough that $`v_p(\#E(\mathbb F_s))=v_p(A)`$. At every other $`p\mid n`$ take $`-I`$ modulo $`p`$, giving valuation zero.
2. At $`\ell`$ take $`\operatorname{diag}(1+\ell,2)`$ modulo $`\ell^2`$, using split coordinates in the CM case. Thus $`\ell`$ divides $`\#E(\mathbb F_s)`$ exactly once.
3. Prescribe the projections of the $`P_a`$ onto the cyclic order-$`\ell`$ factor of $`E(\mathbb F_s)`$ by a vector $`z\in\mathbb F_\ell^r`$ in a common generator.

Indeed the first two prescriptions belong to a single available elliptic image by openness as above. At good reduction the Kummer map identifies $`E(\mathbb F_s)/\ell`$ with $`E[\ell]/(\mathrm{Fr}_s-1)E[\ell]`$, a line. Multiplication of a Frobenius candidate by an element of the Tate kernel realizes the third prescription. These are finite conditions, so Chebotarev gives the required primes with choices of place. Only vanishing and nonvanishing of coordinates and their sums will be used.

### Varying the valuations at the chosen primes

Write $`d_s=\#E(\mathbb F_s)/\ell`$ and $`d=\operatorname{lcm}_s d_s`$. Thus $`\ell\nmid d`$, $`A\mid d`$ and $`d/A`$ is prime to $`M`$. Require $`d\mid m`$, $`\ell\nmid m`$ and $`m/A\equiv1\bmod M`$.

For a diagonal slot $`i`$, use $`z_i=0`$ and all other $`z_a=1`$. Of the points in §4, precisely $`mP_i,2mP_i`$ reduce to the origin at this $`s`$. Their denominator valuations are equal, say $`u_s`$, since $`s`$ is odd. In the notation of §5,
```math
V_s(m)=-u_s\left(E_{ii}+\sum_{b\ne i}(E_{ib}+E_{bi})\right).
```
Here $`E_{ab}`$ denotes a matrix unit. For an off-diagonal slot $`i<b`$ take $`z_i=1,\ z_b=-1`$ and every other coordinate 2. Precisely the sum $`m(P_i+P_b)`$ hits the origin, so
```math
V_s(m)=u_s(E_{ib}+E_{bi})
```
with $`u_s`$ its denominator valuation. The displayed matrices with the factors $`u_s`$ stripped off form an integral basis of the symmetric matrices.

For the point $`P`$ defining $`u_s`$, the formal logarithm at $`s`$ gives exactly
```math
u_s=v_s(b_{dP})+v_s(m/d).
```
Indeed $`dP`$ belongs to the formal group, whose parameter $`-x/y`$ has valuation $`v_s(b_{dP})`$. On $`s\mathbb Z_s`$, $`s>2`$, the logarithm preserves valuation since the terms of degree $`k\ge2`$ have denominators dividing $`k`$. Hence all the $`u_s`$ are independently arbitrary modulo $`M`$. Choose their residues so that $`\sum_s V_s(m)=A^2U\bmod M`$. On the quotient $`m/d`$, prescribe a nonnegative valuation in the required residue class at each $`s`$, a unit at $`\ell`$, and the residue $`(d/A)^{-1}\bmod M`$. These constraints give a nonempty arithmetic progression by the Chinese remainder theorem.

For each progression the tuples of points are dense on $`(E(\mathbb R)^0)^r`$. Indeed $`m`$ is even, and an integral character killing the step tuple would make an integral linear combination of the $`P_a`$ torsion, contrary to independence. The same argument gives equidistribution by geometric summation on each nontrivial character. Thus for a common sufficiently large $`X`$ all finitely many progressions hit the desired real neighborhood with $`m\in[X,2X]`$. We can keep every neighborhood inside one fixed region where all points and sums used in §4 avoid $`O`$.

### One Frobenius for all the choices

After choosing the $`m_U`$, multiply $`g`$ by one tame inertia element at each chosen $`s`$ giving exponent 1 on the $`M`$-th root of the uniformizer $`s`$. These elements act trivially on $`F`$, on the 1-motive modulo $`M`$, on $`\mu_{2M}`$, and on the $`M`$-th roots of the first $`j`$ primes, since $`s`$ is outside the specified support. Their combined action on the $`M`$-th root of any positive rational $`b`$ has exponent $`\sum_s v_s(b)`$. Apply Chebotarev once, including in the finite field of the prescription the $`M`$-th roots of **all** the denominators at **all** the $`m_U`$. Reduction now gives (9), since $`m^2\equiv A^2\bmod M`$. Equation (6) supplies the real estimate.

Thus even the same prime, the same residue exponent, arbitrarily fine agreement of the integer multiples with $`A`$ in the profinite topology, and convergence to the same tuple at infinity leave complete freedom in this particular finite height matrix. This rules out a uniform identification of these reductions with a fixed Frobenius matrix. It does not imply that the real comparison (7) fails. A comparison using a canonical arithmetic construction would have to exploit additional information.
