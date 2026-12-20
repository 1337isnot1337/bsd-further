# A prime-power derivative of translation incidence

Work following [`translation-theta.md`](translation-theta.md). The construction below gives a height identity for a variation of the same coefficient system. Its sum on the full projective set is zero in every modulus. On rational pairs its first variation is different on and off the translation curve. The multipliers are respectively $`H(A)-H(B)`$ and $`2(H(A)-H(B))`$, where $`H`$ denotes the full canonical logarithmic $`x`$-height. Two bounded weights at different prime powers give a common test for every positive rank. A separate construction in §7 changes the relative normalization by an arbitrary positive factor using uniformly vanishing local perturbations with exactly zero row and column sums. These results do not identify the absolute constants of the two sums.

## 1. A mark of zero projective mass

Use $`E/\mathbb Q`$ of positive rank $`r`$, the quotient $`x:E\to\mathbb P^1`$, and $`k\ge2`$ as in the translation note. Write $`C\in kE(\mathbb Q)`$ for its fixed infinite-order translation point. Choose infinite-order $`A,B\in 2kE(\mathbb Q)`$ with $`A,B,C`$ distinct up to sign. In particular one may choose $`A,B`$ with $`H(A)\ne H(B)`$. For $`D=A,B,C`$ use an integral bidegree $`(2,2)`$ equation $`G_D`$ for the image of $`P\mapsto(x(P),x(P-D))`$. At all sufficiently good primes $`p`$ this is an isomorphism to the corresponding closed curve over $`\mathbb Z_p`$. Indeed the two involutions of the quotient pencils are $`P\mapsto-P`$ and $`P\mapsto2D-P`$. Distinct geometric points cannot map to the same pair when $`2D\ne O`$, and the two ramification divisors are disjoint, so the map is a closed immersion over $`\mathbb Q`$, which spreads out after removing finitely many primes.

Choose a fixed finite exceptional set $`S`$ containing these exceptions, the primes of bad reduction, 2 and all primes where one of
```math
2A,\ 2B,\ 2C,\ C\pm A,\ C\pm B
```
reduces to $`O`$. For $`p\notin S`$ put $`P(p^j)=\mathbb P^1(\mathbb Z/p^j)`$ and
```math
D_{p,j}(u,v)=\mathbf1_{G_A(u,v)=0\bmod p^j}
                       -\mathbf1_{G_B(u,v)=0\bmod p^j},
          \qquad j\ge1 .
```
This is a function on $`P(p^j)^2`$. The distinct use of $`D_{p,j}`$ here is local to this note.

Use the squarefree multiplicative $`K_n`$ in (1) of the translation note with $`G_C`$ and cutoff $`Y=T^4`$, taking $`K_p=0`$ for $`p\le Y`$. Write $`Q_m,Z_T,c_Y,L_Y,I_\alpha`$ as there. For each integer $`a\ge1`$ define
```math
\dot K_n^{(a)}
       =\sum_{\substack{p\notin S,\ j\ge1\\p^{aj}\mid n}}
             p^{aj}\log p\,D_{p,j}\, K_{n/p^{aj}},
      \qquad
  \dot Q_m^{(a)}
       =\sum_{nj=m}(-1)^{j-1}\dot K_n^{(a)} .
                                                               \tag{1}
```
All local data are pulled back by reduction from their indicated levels. Equation (1) differentiates the formal Euler product which multiplies each old local factor at $`p\notin S`$ by
```math
1+\lambda\log p\sum_{j\ge1}p^{aj(1-s)}D_{p,j}.
```
The index $`a`$ changes the modulus at which the information of depth $`j`$ is inserted. Put
```math
\dot Z_T^{(a)}=\sum_{m\ge1}
                m^{-1}g((\log m)/T)\dot Q_m^{(a)} .
```

For every modulus $`n`$,
```math
\boxed{\displaystyle\sum_{u,v\in P(n)}\dot K_n^{(a)}(u,v)=0.}    \tag{2}
```
In fact $`G_A,G_B`$ each have $`p^{j-1}\#E(\mathbb F_p)`$ points at depth $`j`$ by smoothness. Their points modulo $`p`$ have both directions split. On these points $`K_p`$, when present, equals $`1+(w_p-1)\mathbf1_{G_C=0}`$. To compare the intersections with $`G_C`$, use its parameter $`P`$. For $`D=A,B`$,
```math
G_D(x(P),x(P-C))=0
               \quad\Longleftrightarrow\quad
                    2P=C+D\ \text{ or }\ 2P=C-D
                           \qquad\text{over }\mathbb F_p .
```
Indeed the first lift for $`G_D`$ must be $`P`$ or $`-P`$, and $`C\ne\pm D`$ in this field. The two possibilities on the right are disjoint since $`2D\ne O`$. The two counts for $`D=A`$ equal their counterparts for $`D=B`$ by translation by a half of $`A-B`$ or $`B-A`$. Each such intersection point lifts $`p^{j-1}`$ times along $`G_D`$, the $`G_C`$ test being only modulo $`p`$. Thus the sums of both $`D_{p,j}`$ and $`D_{p,j}K_p`$ vanish. Further reduction from any higher level has constant fiber size. This proves (2) by CRT since $`K_n`$ is supported on squarefree moduli. Equivalently the projective extension of each $`\dot K_n^{(a)}`$ is separately Fourier fixed with origin zero.

## 2. Exact height content of the mark

For $`R\in E(\mathbb Q)\setminus\{O\}`$ let $`i_p(R)`$ be the intersection multiplicity with $`O`$ at $`p\notin S`$, so $`i_p(R)=\max(0,-v_p(x(R))/2)`$. Define
```math
L(R)=\sum_{p\notin S} i_p(R)\log p,\qquad L(O)=0 .
```
On points with $`x(P)=[u]`$, $`x(Q)=[v]`$, $`u,v`$ primitive integral, $`G_D(u,v)\ne0`$, one has
```math
v_p(G_D(u,v))=
       \sum_{\epsilon,\eta=\pm1} i_p(P+\epsilon Q+\eta D)
                       \qquad (D=A,B).
                                                               \tag{3}
```
Indeed the pullback of the incidence divisor to $`E^2`$ is the sum of these four translates of the addition or subtraction kernel. They are distinct in characteristic zero, each occurs generically once since the quotient maps are generically étale, and the support follows by taking the four choices of signs in the two lifts. Equality extends over all $`p\notin S`$ after enlarging $`S`$ by a fixed finite set, since the equality of Cartier divisors spreads out. Evaluating a defining section on primitive coordinates gives its intersection valuation. Thus coincidences at branch values are counted with the necessary multiplicity.

Set
```math
\begin{split}
   \mathcal D(P,Q)
    &=\sum_{\epsilon,\eta=\pm1}
        \big(L(P+\epsilon Q+\eta A)-L(P+\epsilon Q+\eta B)\big),\\
   \Delta_H&=H(A)-H(B).
 \end{split}
```
Off $`G_A G_B=0`$, (3) implies the exact finite identity
```math
\mathcal D(P,Q)=\sum_{p\notin S,\ j\ge1}
                                 (\log p)D_{p,j}(u,v).           \tag{4}
```
With $`H`$ normalized so $`H(P)=h(x(P))+O_E(1)`$, let $`h`$ denote the logarithm of the maximum of the two absolute primitive coordinates. Then
```math
2 L(R)= H(R)+O_E(1)
     -\sum_{v\in S\cup\{\infty\}}\log^+|x(R)|_v\quad (R\ne O).
                                                               \tag{5}
```
In particular $`L(R)\ll_E1+H(R)`$. For any fixed $`D_0`$, if $`R`$ is any of $`P\pm Q+D_0,\ P+D_0,\ 2P+D_0`$ with the variables independently ranging over $`H\le cU`$, then
```math
L(R)=H(R)/2+o(U)\qquad\text{in mean absolute error}
                                                               \tag{6}
```
as $`U\to\infty`$, for fixed $`c>0`$.

Here is an elementary justification. At each fixed place in (5) the empirical distribution of $`P`$ on a canonical ball tends to Haar measure on the closure of $`E(\mathbb Q)`$ in $`E(\mathbb Q_v)`$. The balls are Følner sets by Euclidean lattice counting on the free part. Every subsequential weak limit is invariant under the dense subgroup and hence under its closure. The corresponding distribution of $`R`$ is Haar on the appropriate translate, using independence or the continuous multiplication map. Each subgroup involved is infinite since $`r>0`$ and the local injection preserves the infinite order of every non-torsion point. In particular a point has measure zero. Off a neighborhood of $`O`$ the local logarithm is bounded, and on the whole ball it is $`O(U+1)`$ for $`R\ne O`$ by the height bound. Take successively $`U\to\infty`$ and neighborhoods with arbitrarily small limiting measure. At $`R=O`$ the error in (6) is exactly zero by definition. This proves (6) and also permits bounded masks and weights in an upper bound for the total error.

## 3. Fixed weights and the two derivative limits

Take $`g\ge0`$, nonzero, smooth and compactly supported in $`(1,2)`$, with $`\|g^{(j)}\|_\infty\le c^{j+1}(j!)^{6/5}`$. For instance one can use a product of two endpoint bumps $`e^{-1/x^5}\mathbf1_{x>0}`$ on a smaller interval, by Cauchy estimates on disks of radius a sufficiently small constant times $`x`$. For $`0\le t\le1/2`$ put
```math
I(t)=\int g(x)(x-t)^{r/2}\,dx,\qquad I(0)=I_{r/2}.
```
Define for $`0<t\le1/4`$
```math
c_1(t)=\frac{I(0)-I(2t)}{I(t)-I(2t)},\qquad c_2(t)=1-c_1(t).
```
These are smooth and bounded with $`c_1(0)=2,\ c_2(0)=-1`$, since $`I'`$ is strictly negative on the indicated interval. For $`t>1/4`$ use $`c_1=1,c_2=0`$, a range that will not enter the retained sums for large $`T`$. Form $`\dot K_n,\dot Q_m,\dot Z_T`$ by adding the $`a=1,2`$ terms of (1), with each $`(p,j,a)`$ summand multiplied by $`c_a(j\log p/T)`$ before the convolutions. The cancellation (2) still holds. The exact identities we use are
```math
c_1(t)+c_2(t)=1,\qquad
       c_1(t)I(t)+c_2(t)I(2t)=I(0)\quad(0\le t\le1/4).
                                                               \tag{7}
```

Fix $`0<\delta<1/200`$, $`U=\delta T`$, $`X=e^U`$, and $`\psi\ge0`$ smooth, nonzero and compactly supported in $`(0,1)`$. For a primitive column $`u`$ put $`\psi_U(u)=\psi(\log\|u\|_\infty/U)`$, extending the test by zero. Denote
```math
V_\psi=\int_{\mathbb R^r}\psi(\|x\|_2^2)\,dx .
```
Let $`f_\xi`$, $`e_\xi`$, $`a_k`$, $`\mathcal A_k`$, $`d`$, $`R_E`$, $`C_E`$ be as in §5 of [`translation-theta.md`](translation-theta.md). Sum over signed primitive integral pairs with
$`[u,v]G_A(u,v)G_B(u,v)\ne0`$, and put
```math
\begin{split}
   W_\xi(u,v)&=f_\xi(u)f_\xi(v)\psi_U(u)\psi_U(v),\\
   J_T'(\xi)&=\sum_{G_C(u,v)\ne0}W_\xi(u,v)\dot Z_T(u,v),\\
   H_T'(\xi)&=\sum_{G_C(u,v)=0}W_\xi(u,v)\dot Z_T(u,v),\\
   b_T&=\frac{(\log2)2^{3/8}}{\sqrt{C_E}\,\Gamma(1+r/2)}
                           c_Y\sqrt{L_Y}\,T^{1+r/2}.
 \end{split}
```
Here $`b_T`$ is used only to state the on-curve asymptotic. Then
```math
\boxed{\begin{split}
  \frac{J_T'(\xi)}{(\log2)c_Y I_0\, T U^r}
   &\ \longrightarrow\
        2\Delta_H\,\mathbf1_{\xi\in\mathcal A_k}
              \left(\frac{e_\xi d V_\psi}{a_k\sqrt{R_E}}\right)^2,\\
  \frac{H_T'(\xi)}{b_T I(0)\,U^{r/2}}
   &\ \longrightarrow\
        \Delta_H\,\mathbf1_{\xi\in\mathcal A_k}
              \frac{4e_\xi d V_{\psi^2}}{a_k\sqrt{R_E}} .
 \end{split}}                                                    \tag{8}
```
The off-curve limit is arithmetic. The on-curve limit uses the hypotheses of §§2–3 of the translation note, including elliptic RH, rank equality, the local symmetric-square analytic input there and its specified elliptic prime estimate. Neither limit uses finiteness of $`\mathrm{Ш}`$. Omitting the derivative and using $`Z_T`$ gives the same two limits with the two multipliers both replaced by $`1`$. Thus the multipliers refer to the weighted leading terms of those sums.

## 4. Uniform estimates for the shifted test

Put
```math
Z_T(u,v;\beta)=\sum_m m^{-1}
              g((\log m)/T+\beta)Q_m(u,v).
```
By (1), with $`t=j\log p/T`$, one has exactly
```math
\dot Z_T(u,v)=
      \sum_{p\notin S,\ j\ge1}(\log p)D_{p,j}(u,v)
                  \sum_{a=1,2} c_a(t)\,Z_T(u,v;at).
                                                               \tag{9}
```
On the support in §3 both $`G_A,G_B`$ are nonzero and bounded in absolute value by $`O(X^4)`$. Thus a nonzero term has $`t\le4\delta+O(1/T)`$, so $`\beta=at\le1/2`$ for all large $`T`$. Also
$`\sum_{p,j}(\log p)|D_{p,j}(u,v)|\le\log|G_A(u,v)G_B(u,v)|=O(T)`$.

Off $`G_C=0`$, uniformly on these pairs and $`0\le\beta\le1/2`$,
```math
Z_T(u,v;\beta)=
  (\log2)c_Y I_0 T\mathbf1_{\rm both\ split}\,
          J_C(u,v)
   +O\left(\exp(-(1-\beta)T/8+O(\sqrt T))\|u\|_\infty^6
                                                   \|v\|_\infty^6\right),
\quad
 J_C=\prod_{\substack{p>Y\\p\mid G_C(u,v)}}\sqrt{n_p/p}.
                                                               \tag{10}
```
Indeed use the hyperbola and parity estimate of §4 of the translation note at $`\sigma=7/8`$ in the absolute norm of its correction series. The small-prime cost is $`\exp(O(Y^{1/8}))=\exp(O(\sqrt T))`$. At primes above $`Y`$ the absolute local norms off the exceptional divisors are $`1+O(p^{-\sigma-1/2}+p^{-2\sigma})`$. At primes of the nonzero form values or $`G_C`$ off the determinant they are $`O(1)`$, costing $`O_\epsilon((\|u\|_\infty\|v\|_\infty)^\epsilon)`$ in total since $`K_p\ll\sqrt p`$ there. On the determinant $`K_p\ll p`$ gives $`O_\epsilon(|[u,v]|^{1/8+\epsilon})`$ in total. These bounds, even with the crude conductor loss $`O(\|u\|_\infty^4+\|v\|_\infty^4)`$ for the hyperbola error, give a summatory error at $`m\le M`$ bounded by $`O(\exp(O(\sqrt T))M^{7/8}\|u\|_\infty^6\|v\|_\infty^6)`$. Partial summation above $`m=e^{(1-\beta)T}`$ proves (10), since the shifted integral of $`g`$ is still $`I_0`$. The errors in (9) summed over all pairs are
```math
O\big(T\exp((-1/8+17\delta)T+O(\sqrt T))\big)
```
by $`\beta\le 8\delta+O(1/T)`$ and the two column sums. Finally $`J_C=1+O(1/(T\log T))`$ since $`|G_C|\ll X^4`$ has $`O(T/\log T)`$ prime factors above $`T^4`$, each contributing $`O(1/T^2)`$ to the logarithm.

On $`G_C=0`$ the quantity $`Z_T(u,v;\beta)`$ depends only on $`T,\beta`$, and uniformly for $`0\le\beta\le1/2`$ it satisfies
```math
Z_T(u,v;\beta)/b_T=I(\beta)+o(1).
                                                               \tag{11}
```
In fact the Mellin integral in §3 of the translation note has the extra multiplier $`e^{-\beta z}`$ on $`\Re z=1`$. The logarithmic bound for its normalized deleted-prime correction, now with $`Y=T^4`$, becomes
```math
O_E\left(\min\left\{
       (1+|\Im z|)\log^4(2T)/T,\ T^2/\log(2T)\right\}\right).
```
The first estimate is unchanged by partial summation with the assumed elliptic prime estimate. The second follows from the Hasse bound summed to $`T^4`$. Taking the first to power $`5/6`$ and the second to power $`1/6`$ bounds this by $`o(1)(1+|\Im z|)^{5/6}`$, absorbed by the decay $`O(\exp(-c'|\Im z|^{5/6}))`$ of the transform of $`g`$. All other factors have the same integrable majorant after this absorption as in the translation note. The extra multiplier has absolute value at most one. Dominated convergence of the normalized integrand in $`L^1`$ before applying this multiplier therefore gives uniform convergence. The inverse Laplace integral with $`e^{-\beta z}`$ replaces $`I(0)`$ by $`I(\beta)`$, proving (11).

## 5. Summation by parts in the Mordell–Weil group

Write
```math
\Psi(P)=\psi(h(x(P))/U),\quad
  m_\xi(P)=\mathbf1_{\kappa_k(P)\in\{\xi,-\xi\}},\quad
  \mathcal L_{D,E}f(P)=
     f(P+D)+f(P-D)-f(P+E)-f(P-E).
```
For any fixed translations $`D,E`$, the difference $`\mathcal L_{D,E}\Psi`$ is $`O(1/U)`$, supported in a ball $`H(P)\ll U`$. This follows first for $`\psi(H(P)/U)`$ by Taylor expansion, since the linear height increments in each pair of signs cancel and squared increments are $`O(U)`$. Replacing $`H`$ by $`h\circ x`$ costs $`O(1/U)`$ at every argument. The same estimate holds for products of finitely many such functions with fixed shifts, by the identical argument applied to a smooth function of several translated canonical heights. Multiplication by $`m_\xi(P)`$ preserves the estimate when $`D,E\in kE(\mathbb Q)`$, as do products of masks at fixed translates in that case. These difference operators are self-adjoint for summation on the group against finitely supported tests.

For the off-curve sum substitute (10) in (9). By (7) the inner main term is independent of $`p,j`$. Only pairs of rationally split columns survive. Their number is $`O(U^r)`$ by ordinary lattice counting. In view of (4), $`\mathcal D(P,Q)=O(U+1)`$ on the retained pairs, so replacing $`J_C`$ by 1 costs $`o(U^r)`$ after division by $`(\log2)c_Y I_0 T`$. The exponentially small error in §4 stays negligible after this division, since $`1/c_Y`$ grows subexponentially. For large $`U`$ the supports avoid the finitely many rational branch directions. Each rationally split direction then has two signed primitive columns and two rational lifts, and the summand is invariant under sign changes of the lifts. Thus the resulting sum, up to $`o(U^r)`$, is
```math
\sum_{P,Q}^{\rm retained}
         m_\xi(P)m_\xi(Q)\Psi(P)\Psi(Q)\mathcal D(P,Q).
                                                               \tag{12}
```
First sum over all $`P,Q`$, using the convention $`L(O)=0`$. For each $`\epsilon=\pm1`$, the corresponding term of $`\mathcal D`$ is $`\mathcal L_{A,B}`$ in the $`P`$ variable applied to $`L(P+\epsilon Q)`$. Move this difference to the test. It is $`O(1/U)`$, so by (6) we may replace $`L(P+\epsilon Q)`$ by $`H(P+\epsilon Q)/2`$ for a total error $`o(U^r)`$. Move the difference back to the quadratic function. The parallelogram law gives
```math
\mathcal L_{A,B}\big(H(P+\epsilon Q)/2\big)=\Delta_H.
```
The two signs therefore give $`2\Delta_H`$ times the ordinary masked count.

To restore the exclusions in (12), the omitted set lies on the finitely many graphs $`Q=\pm P+D_0`$ for $`D_0=O,\pm A,\pm B,\pm C`$. These graphs are exactly the excluded union, by the quotient map and the definitions of $`G_D`$. Intersections between distinct graphs are finite. On one graph, a term $`P+\epsilon Q`$ is constant or $`2P+D_1`$. The constant contribution to (12) is $`O(U^{r/2})`$. For the varying argument apply the preceding summation by parts with translations $`A/2,B/2\in kE(\mathbb Q)`$, choosing fixed rational halves there. The product of the two shifted masks is invariant and the test difference is $`O(1/U)`$. The bound $`L(2P+D_1)\ll U+1`$ alone gives $`O(U^{r/2})`$. Hence removing the union costs $`o(U^r)`$, even for rank one. Finally the usual lattice Riemann sum gives
```math
\sum_P m_\xi(P)\Psi(P)
      =\mathbf1_{\xi\in\mathcal A_k}
          \frac{e_\xi d}{a_k\sqrt{R_E}}\,U^{r/2}V_\psi
           +o(U^{r/2}) .
                                                               \tag{13}
```
Indeed each Kummer coset, when nonempty, is a translate of a subgroup of index $`a_k`$ in $`E(\mathbb Q)`$. The free lattice has covolume $`\sqrt{R_E}`$ in the canonical norm and there are $`d`$ torsion points. This proves the first limit of (8).

## 6. On the correspondence

Parameterize by $`P`$ with the lifts $`P,Q=P-C`$. On the quotient the curve is embedded, so each rational $`P`$ corresponds to exactly one ordered rational pair of directions and then four signed pairs of primitive columns. Both masks equal $`m_\xi(P)`$ since $`C\in kE(\mathbb Q)`$. The exclusions $`G_AG_B[u,v]=0`$ cut out only finitely many points of this fixed curve and are eventually disjoint from the height support.

For $`p\notin S`$, (3) for $`D=A`$ includes the two constant arguments $`C\pm A`$, with $`i_p=0`$ by the choice of $`S`$. The other two arguments $`2P-C\pm A`$ cannot both reduce to $`O`$, since $`2A`$ does not. Hence, **at each depth** $`j`$,
```math
\mathbf1_{p^j\mid G_A(u,v)}
      =\sum_{\eta=\pm1}\mathbf1_{i_p(2P-C+\eta A)\ge j}
                                                               \tag{14}
```
on the retained correspondence. The same calculation applies to $`B`$.

Let $`Z_T^C(\beta)`$ denote the common on-curve value in (11), and define
```math
\widetilde L_T(R)=
      \sum_{\substack{p\notin S\\1\le j\le i_p(R)}}(\log p)
       \sum_{a=1,2}c_a(t)
               \frac{Z_T^C(at)}{b_T I(0)},
        \qquad t=\frac{j\log p}{T},\qquad \widetilde L_T(O)=0 .
```
For the arguments $`R=2P-C`$ on the support or on any fixed shift of that support we have $`H(R)\le4U+O(\sqrt U+1)`$, so $`j\log p\le L(R)\le 2U+O(\sqrt U+1)`$. By (7) and (11),
```math
|\widetilde L_T(R)-L(R)|\le o(1)L(R)
                                                               \tag{15}
```
uniformly on this range. Directly summing the local $`o(1)`$ errors against all prime-power counts would lose a factor $`U`$. The translation difference prevents this loss.

Indeed by (9) and (14), $`H_T'(\xi)/(b_T I(0))`$ is exactly
```math
4\sum_P m_\xi(P)\Psi(P)\Psi(P-C)
          \mathcal L_{A/2,B/2}\big(\widetilde L_T(2P-C)\big),
                                                               \tag{16}
```
where the difference acts on the $`P`$ variable. Move it onto the test, costing $`O(1/U)`$. Now (15) permits replacing $`\widetilde L_T`$ by $`L`$, and (6) permits replacing $`L(2P-C)`$ by $`H(2P-C)/2`$, for total error $`o(U^{r/2})`$. Move the difference back. The parallelogram law now gives exactly one $`\Delta_H`$ since $`2(P\pm A/2)-C=2P-C\pm A`$. The remaining count has the asymptotic (13) with $`V_{\psi^2}`$ in place of $`V_\psi`$, since $`H(P-C)-H(P)=O(\sqrt U+1)`$ on the support. This proves the second limit of (8).

The unmarked limits follow directly from (10), (11), (13) and the corresponding counts with the finite union of graphs deleted. Thus, if the two components are normalized as in the translation note, this derivative multiplies the off-curve limit by precisely twice the logarithmic variation of the on-curve limit when the latter is nonzero. In particular it preserves to first order the ratio of the off-curve term to the square of the on-curve term in each occupied label. The exact projective cancellation (2) and this relative identity leave that ratio at the undeformed point undetermined.

## 7. Preserving even the Kummer-weighted row and column sums

Here we return to the original sharp cutoffs of §§1–5 of [`translation-theta.md`](translation-theta.md), with $`Y=T^2`$, $`X=e^{\delta T}`$, $`0<\delta<1/64`$, and $`C`$ its chosen infinite-order translation in $`kE(\mathbb Q)`$. The construction in this section uses only squarefree moduli. Put
```math
\mathcal P_T=\{p:Y<p\le\exp(\sqrt T)\},\qquad
  M_T=\sum_{p\in\mathcal P_T}\frac1p,\qquad
  \epsilon_T=\lambda/M_T,\qquad\lambda\in\mathbb R .
```
By the prime harmonic sum estimate, $`M_T=\tfrac12\log T-\log\log(T^2)+o(1)`$ tends to infinity. At primes in $`\mathcal P_T`$ change just the prime coefficient to
```math
K_p^{[\lambda]}(x,y)=K_p(x,y)
        +\epsilon_T\left(\mathbf1_{G_C(x,y)=0}
                                   -\mathbf1_{G_{2C}(x,y)=0}\right).
                                                               \tag{17}
```
Use the same definition as before elsewhere and the same squarefree multiplicativity. Let $`J_\xi^{[\lambda]},H_\xi^{[\lambda]}`$ be the two resulting quantities defined by §5 of the translation note. Then, under the respective hypotheses there,
```math
\boxed{\quad
 J_\xi^{[\lambda]}(T)-J_\xi(T)\longrightarrow0,\qquad
 H_\xi^{[\lambda]}(T)-e^\lambda H_\xi(T)\longrightarrow0.
 \quad}                                                         \tag{18}
```
In contrast to a perturbation at an exceptional prime, the supremum of the change in any prime entry here tends to zero, including on the distinguished correspondence.

For every sufficiently large $`T`$, (17) preserves each prime row and column sum exactly. In fact fix $`x\in P(p)`$. The $`y`$ giving $`G_D(x,y)=0`$ are in bijection with the rational points $`P`$ above $`x`$, via $`y=x(P-D)`$, for $`D=C`$ and $`D=2C`$. This uses the two closed embeddings at each of the primes in question. For a fixed column the analogous bijection uses $`x=x(Q+D)`$ with $`Q`$ above $`y`$. In either direction the other coordinate carries the same sign class in $`E(\mathbb F_p)/kE(\mathbb F_p)`$ as the first, since $`C\in kE(\mathbb Q)`$. Thus the row sum is preserved even after weighting its entries by any function of the column's local sign class, with a separate symbol for nonsplit directions. The same applies with row and column interchanged. By CRT the assertions hold in every retained modulus, allowing arbitrary joint weights in these sign classes. In particular the full projective sums, the origins of the projective extensions and their slices summed over either variable are all unchanged.

**Off the translation curve.** First take $`[u,v]G_C(u,v)G_{2C}(u,v)\ne0`$. The summatory error of (6) of the translation note is unchanged in order, since the extra bounded entries occur only at primes dividing $`G_CG_{2C}`$. At primes away from the determinant the absolute norm at $`3/4`$ costs at most $`1+O_\lambda(p^{-1/4})`$ there, as in that proof. The combined product over exceptional primes off the determinant is $`O_\eta((\|u\|\|v\|)^\eta)`$ for each $`\eta>0`$, by the fixed bidegrees, and the determinant cost is still $`O_\eta(|[u,v]|^{1/4+\eta})`$. These bounds absorb the extra divisor into the same exponent 6. For a split pair, the ratio of the new to the old local main term at each changed prime is $`1+O(|\epsilon_T|/p)`$, since $`K_p`$ there is $`1`$ or $`w_p=O(\sqrt p)`$. There are $`O(T/\log T)`$ such primes, so the combined relative change is $`o(1)`$ uniformly.

The exceptional rational pairs with $`G_{2C}=0,\ [u,v]G_C\ne0`$ are all split by the embedding, and have count $`O(T^{r/2})`$ in the height range. For each such pair, the absolute value of the weighted $`m`$-sum is $`O_g(T/\log Y)`$, uniformly for fixed $`\lambda`$. Indeed after expanding the alternating convolution, the inner sum over $`j`$ with terms
```math
\frac{(-1)^{j-1}}{j}g\big(\log(nj)/T\big)
```
is bounded by partial summation. The remaining sum of $`|K_n^{[\lambda]}|/n`$ up to $`e^{2T}`$ is at most the product of $`1+|K_p^{[\lambda]}|/p`$ over $`Y<p\le e^{2T}`$. The product for coefficient 1 is $`O(T/\log Y)`$ by Mertens. The change at primes of $`G_C`$ costs at most $`\exp(O(\sum_{p>Y,\ p\mid G_C}p^{-1/2}))=O(1)`$, and the added term costs at most $`\exp(|\epsilon_T|M_T)=e^{|\lambda|}`$. Since $`c_Y\asymp1/\log Y`$, these pairs make an $`O(T^{-r/2})`$ contribution after normalization. This proves the first assertion of (18).

**On the translation curve.** For $`G_C(u,v)=0`$ and $`G_{2C}(u,v)\ne0`$ the ratio of the two Dirichlet products in the on-curve argument is
```math
R_{u,v,T}(s)=
   \prod_{\substack{p\in\mathcal P_T\\p\nmid G_{2C}(u,v)}}
      \left(1+\frac{\epsilon_T p^{-s}}{1+w_p p^{-s}}\right).
                                                               \tag{19}
```
On $`\Re s\ge1`$ its modulus is $`O_\lambda(1)`$ since $`|w_p|\ll\sqrt p`$. For $`s=1+z/T`$ and fixed $`\Re z=1`$ its logarithm is
```math
\epsilon_T \sum_{p\in\mathcal P_T}\frac1p+o(1)
           =\lambda+o(1)
```
uniformly over the retained pairs for each fixed $`z`$. Indeed $`|p^{-z/T}-1|\le |z|/\sqrt T`$, the omitted prime divisors of $`G_{2C}`$ contribute at most $`O_\lambda(T/(Y\log T))`$, and the denominator and quadratic expansion errors are bounded by a constant times $`\sum_{p>Y}p^{-3/2}`$. The same uniform bound on (19) keeps the integrable majorant in §3 of the translation note. Uniform dominated convergence therefore multiplies the on-curve main term by $`e^\lambda`$. The intersection $`G_C=G_{2C}=0`$ has only finitely many rational pairs of directions. There the change is identically zero, so those pairs are negligible after normalization by the growing lattice count. This proves (18).

One can instead take $`\mathcal P_T=\{Y<p\le Y^2\}`$ and a fixed perturbation $`\epsilon_T=\lambda`$, obtaining the factor $`2^\lambda`$ by the same estimates. The expanding range above has the additional property of a uniform $`o(1)`$ entry change. Neither construction preserves the exact specified local coefficient on the incidence curve. The conclusion concerns which local averages and approximation estimates fail to determine its global normalization.
