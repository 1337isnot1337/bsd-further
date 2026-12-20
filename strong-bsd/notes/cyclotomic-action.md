# How the cyclotomic action separates the two real limits

We give two tests for the proposed use of the common motivic class of [`sharifi.md`](sharifi.md). First, evaluating that class at rational divisors or pushing its products with rational functions into the motivic cohomology of a number field has strong vanishing properties. Second, retaining the external tensor of cyclotomic units allows a different calculation. There are integral Galois-equivariant operations on those units that preserve all the displayed finite reductions and the limiting height calculation of [`cyclotomic.md`](cyclotomic.md), while changing the real modular-symbol limit by an explicit amount.

These tests concern particular operations. They do not disprove a comparison that uses additional information about the original units or fixes a distinguished archimedean normalization.

## 1. Specialization at points, and proper pushforward

Write $`B_\circ\in H^2_{\mathcal M}(E,\mathbb Q(2))`$ for the unramified class with $`B_q(a)=S(a/q)B_\circ`$, and let $`F`$ be any number field.

* At every closed point of $`E_F`$ its pullback vanishes, since $`K_2`$ of the residue number field is torsion. This holds term by term for a moving divisor over any sequence of finite extensions.
* A product with a unit pulled back from the base has zero pushforward to the base by the projection formula, since the push of $`B_\circ`$ is in $`H^0_{\mathcal M}(F,\mathbb Q(1))=0`$. More generally the Milnor product of two or more units of a number field is zero rationally. For two factors use the theorem on $`K_2`$ and for additional factors use associativity. Thus multiplying the unit factors inside the ordinary motivic cup loses the tensor used in the real comparison.

One may instead try functions $`f_1,\dots,f_s\in F(E)^\times`$ with nonconstant divisors. On their common unit locus $`U`$ form
```math
B_\circ|_U\cup f_1\cup\cdots\cup f_s
        \in H^{s+2}_{\mathcal M}(U,\mathbb Q(s+2)),\qquad s\ge1.
```
The class extends over $`E_F`$. Indeed the localization boundary lands in the direct sum of $`H^{s+1}_{\mathcal M}(F(P),\mathbb Q(s+1))`$ over the omitted points, which vanishes by the same Milnor calculation. For **every** extension the proper pushforward lies in
```math
H^s_{\mathcal M}(F,\mathbb Q(s+1))
                    =K_{s+2}(F)^{(s+1)}_{\mathbb Q}.
```
This group is zero for $`s\ge2`$, by the rational weight calculation for the $`K`$-groups of number fields. Explicitly, in degrees $`n\ge2`$ the even groups vanish rationally, and the odd groups are concentrated in Adams weight $`(n+1)/2`$ by the Borel regulator and its Adams action. The required weight agrees only when $`s=1`$.

For one function the target is $`K_3(F)^{(2)}_{\mathbb Q}`$, zero for totally real $`F`$. If $`F`$ is CM, the subspace fixed by complex conjugation is zero by transfer to the maximal real field. Consequently tensoring this output with real cyclotomic units still gives zero on the plus projection. The units $`e_a`$ below are real modulo roots of unity. There is a separate issue of choice for an unrestricted $`K_3`$ push. If the omitted locus contains an $`F`$-point, adding the Gysin image of an arbitrary $`H^1_{\mathcal M}(F,\mathbb Q(2))`$ class at that point leaves the restriction unchanged and adds that class to the push.

This argument concerns direct products and pushforwards. It gives no vanishing theorem for secondary heights or for evaluations with a specified relative trivialization.

## 2. A uniform formula for translates

We now keep the tensor factors separate. Assume $`r\ge2`$ and use the normalizations of [`cyclotomic.md`](cyclotomic.md). In particular $`S`$ is the plus modular symbol, $`D S`$ is integral, $`Q=\sqrt N/(2\pi)`$, $`J=\lfloor\sqrt q\rfloor`$, and
```math
\begin{aligned}
 e_a&=(1-\zeta_q^a)/(1-\zeta_q),\qquad
 \mathcal T_q=\sum_{a\in\mathbb F_q^\times}D S(a/q)\,e_a^{\otimes r},\\
 \mathcal L_q&=H_q^\ast\otimes(A_q^\ast)^{\otimes(r-1)},\qquad
 c_q=\frac1J\sum_{j\le J}\log |2\sin(\pi j/q)|,\\
 W_r(x)&=\frac1{r!}\int_x^\infty e^{-u}\log^r(u/x)\,du,\qquad
 K(x)=4\sum_{m\ge1}W_r(m/Q)\cos(2\pi m x).
 \end{aligned}
```
Products of unit group elements are written additively in tensors and under linear functionals. Let $`\sigma_h\zeta_q=\zeta_q^h`$, and put
```math
Y_E(h)=\frac{2}{\Omega_E}\sum_{m\ge1}
                       \frac{a_{hm}(f)}{hm}W_r(m/Q)
                       \quad (h\in\mathbb Z_{>0}).
```
Then $`Y_E(1)=C_E/\Omega_E\ne0`$, by the Mellin calculation in [`symbols.md`](symbols.md), and $`Y_E(h)\ll_{E,r,\epsilon}h^{-1/2+\epsilon}`$ by the Hecke bound. Define for fixed $`h`$
```math
\ell_q(h)=
          \begin{cases}
            1,& h=1,\\
            -c_q-\log h,& h\ge2 .
          \end{cases}
```
For every fixed tuple $`h_1,\ldots,h_r`$ of positive integers one has
```math
\boxed{\displaystyle
 \frac{\mathcal L_q((\sigma_{h_1}\otimes\cdots\otimes\sigma_{h_r})
                                \mathcal T_q)}{qD}
       =Y_E(h_1)\prod_{i=2}^r\ell_q(h_i)
           +O_{E,r,\mathbf h,\epsilon}(q^{-1/4+\epsilon}).}        \tag{1}
```
The primes $`q`$ tend to infinity outside the conductors and the $`h_i`$. The error is uniform for tuples from a fixed finite list.

**Proof.** With means over nonzero $`a`$, the estimates of §§2–3 of [`cyclotomic.md`](cyclotomic.md) give
```math
\mathbb E_a |A_q^\ast(e_a)-1|
     +\mathbb E_a |H_q^\ast(e_a)-K(a/q)-b_q|
                \ll_{E,r,\epsilon} q^{-1/4+\epsilon}
```
for a constant $`b_q`$ independent of $`a`$. All values and $`b_q`$ are $`O_{E,r}(\log^2 q)`$. Here the constant is obtained by subtracting the denominator logarithms in $`H_q^\ast`$ and the mean term $`-c_q`$ in its short average. These estimates use the definition of $`H_q^\ast`$ with the Möbius coefficients and the cutoff $`J`$, and the mean absolute error suffices.

The identity $`\sigma_h e_a=e_{ha}/e_h`$ is exact. For fixed $`h\ge2`$ the short embedding average on $`e_h`$ is $`\log h+O_h(q^{-1})`$, by approximation of sine at zero. The unstarred $`A_q(e_h)`$ is $`1+O_h(\log q/q)`$ because the absolute least inverse of $`h`$ modulo $`q`$ is at least $`(q-1)/h`$. Hence
```math
1-A_q^\ast(e_h)=-c_q-\log h+O_h(\log^2 q/q).
```
For $`h=1`$ the exact value is 1. Thus in the contracted sum one may replace $`A_q^\ast(\sigma_h e_a)`$ by $`\ell_q(h)`$, and $`H_q^\ast(\sigma_h e_a)`$ by $`K(ha/q)`$ plus a constant. Each replacement has the stated mean error after allowing arbitrarily small powers of $`q`$ for logarithms. Here $`S(a/q)\ll_E\log q`$, and the constant in the first tensor slot drops out by $`\sum_a S(a/q)=0`$.

Finally
```math
\frac1q\sum_{a\ne0} S(a/q)K(ha/q)
                       =Y_E(h)+O_{E,h,r,\epsilon}(q^{-1/4+\epsilon}).
```
Indeed the additive Fourier estimate of [`symbols.md`](symbols.md) applies at $`hm\le q/2`$, and the larger $`m`$ have exponentially small weight for fixed $`h`$. This proves (1).

The same translations preserve the height limit. For $`1\le b\le q^{1/4}`$ and fixed $`h\ge1`$ the short embedding logarithms of
```math
\sigma_h C_q(b)=e_{2hb}/e_{2h}
```
are $`\log b+O_h(q^{-1/2})`$ uniformly for $`j\le J`$, where $`C_q(b)=\sigma_2 e_b`$. In the unstarred $`A_q`$ the two large-inverse estimates subtract to give $`O_h((b+\log q)/q)`$. Since the short coefficients of $`H_q^\ast`$ sum to 1 and have absolute sum $`O_{E,r}(\log q)`$, both starred functionals give
```math
\log b+O_{E,h,r}(q^{-1/2}\log^2 q).                        \tag{2}
```
It follows by the determinant calculation of §4 of [`cyclotomic.md`](cyclotomic.md) that every fixed tuple of these translations, one per tensor factor, gives $`\operatorname{Reg}_E+O_{E,r,\mathbf h}(m^{-2})`$ on $`\mathcal Y_{m,q}`$ along the same sequences and with the same compactness assumption there. No change of the chosen multiples $`m`$ is required.

## 3. A fixed integral operation on the units

Fix integers $`h,k\ge2`$ and $`n\ge2`$. Use the same unit homomorphism in every factor,
```math
P=1+n(\sigma_h-\sigma_k),\qquad
      P(u)=u\big(\sigma_h u/\sigma_k u\big)^n .
```
It preserves the cyclotomic unit group, commutes with Galois, and is compatible with norms between cyclotomic levels prime to $`hk`$, by commutativity of the Galois actions. It acts as the identity on rational units and on reduction modulo $`1-\zeta_q`$, including the entire multiplicative residue group. Also $`P`$ is invertible in the rational group algebra. Otherwise two roots of unity would differ by $`-1/n`$, which is not an algebraic integer. The operator can be made congruent to 1 at any prescribed fixed finite precision by taking $`n`$ divisible by the corresponding modulus.

Combine (1) by multilinearity, and use (2). The logarithms $`c_q`$ cancel and the two limits are
```math
\begin{aligned}
 \lim_{q\to\infty}\frac{\mathcal L_q(P^{\otimes r}\mathcal T_q)}{qD}
   &=\big(1+n\log(k/h)\big)^{r-1}
                \big(Y_E(1)+n(Y_E(h)-Y_E(k))\big),\\
 \lim_{m,q\to\infty}\mathcal L_q(P^{\otimes r}\mathcal Y_{m,q})
   &=\operatorname{Reg}_E .
 \end{aligned}                                                     \tag{3}
```
At every level both reductions agree with the original reductions in their respective domains of definition, before taking residue exponents. This also holds for the determinant tensor reductions whenever the denominators in $`m`$ are invertible. The maps are applied to actual units, so the transformed tensors retain their repeated-factor and determinant descriptions.

For fixed $`n`$ the closure of the first limits, as $`h,k`$ vary, contains
```math
(1+n\log x)^{r-1}\frac{C_E}{\Omega_E}
                              \qquad(x>0).
```
Indeed take $`h,k`$ to infinity with $`k/h\to x`$, using the decay of $`Y_E`$. The limit in $`q`$ is taken first for each fixed pair. Thus there are infinitely many distinct real outputs even when the finite precision is fixed in advance.

## 4. What survives the diagonal trace

Let $`G_q=\operatorname{Gal}(\mathbb Q(\mu_q)/\mathbb Q)`$ and $`P_{\rm inv}=|G_q|^{-1}\sum_{\sigma\in G_q}\sigma^{\otimes r}`$ on the rational tensor. Then
```math
\frac{\mathcal L_q(P_{\rm inv}\mathcal T_q)}{qD}
                  =O_{E,r,\epsilon}(q^{-1/4+\epsilon}).            \tag{4}
```
For a uniform $`j\in\mathbb F_q^\times`$ and any fixed $`a`$, the mean absolute value of $`A_q^\ast(e_{ja})-A_q^\ast(e_j)`$ is at most twice the mean error of $`A_q^\ast(e_j)`$ from 1. Bound one of the $`r-1`$ slots this way and all other factors by their logarithmic suprema. This proves (4). The unstarred pair gives $`O_{E,r}(\log^4 q/q)`$ by the mean error for $`A_q`$ and the boundedness of $`A_q(e_j)`$. The normalization $`|G_q|^{-1}`$ in (4) is only used over the rationals and reals.

There is even ambiguity preserving the entire diagonal invariant projection. This already happens for **fixed integral tensor operators**. Fix one good prime $`b`$. For $`j\ge1`$ and any integer $`|n|\ge2`$ take
```math
D_j=\sigma_{b^j}-\sigma_{b^{j+1}},\qquad
   R_{j,n}=1+n(\sigma_b^{\otimes r}-1)D_j^{\otimes r}.
```
It commutes with factor permutations, Galois and cyclotomic norms at levels prime to $`b`$, and $`P_{\rm inv}R_{j,n}=P_{\rm inv}`$. It acts as the identity after reduction since each $`\sigma`$ does. Again it is invertible in the rational group algebra of $`G_q^r`$, since evaluation of the integral perturbation at a character is an algebraic integer and cannot be $`-1/n`$. This operator acts on the external tensor space. The unit-by-unit operation in §3 has the separate advantage of retaining pure tensor descriptions.

Put $`Y_j=Y_E(b^j)`$. The difference of the two corresponding $`\ell_q`$ factors is $`\log b`$ both before and after translating by $`\sigma_b`$. Hence (1) and (2) give
```math
\begin{aligned}
 \lim_q\frac{\mathcal L_q(R_{j,n}\mathcal T_q)}{qD}
       &=Y_0+n(\log b)^{r-1}(2Y_{j+1}-Y_j-Y_{j+2}),\\
 \lim_{m,q}\mathcal L_q(R_{j,n}\mathcal Y_{m,q})
       &=\operatorname{Reg}_E .
 \end{aligned}                                                     \tag{5}
```
The ordinary Hecke relation at $`b`$, applied at each index $`b^{j+1}m`$, gives
```math
Y_{j+2}=\frac{a_b}{b}Y_{j+1}-\frac1bY_j .
```
In particular the second differences in (5) are nonzero infinitely often. Otherwise the tail would be affine in $`j`$ and tend to zero, so the whole sequence would be zero by the invertible recurrence, contradicting $`Y_0=C_E/\Omega_E\ne0`$. These differences tend to zero. Taking integer multiples $`n`$, even restricted to multiples of any fixed positive integer, gives a dense set of first limits in (5). Each fixed $`R_{j,n}`$ is used for the whole sequence in $`q`$.

If the operation may vary with the level, one obtains any prescribed real first limit along any given sequence in (5). At stage $`s`$, choose $`j_s,n_s`$ with $`s!\mid n_s`$ and first limit within $`1/s`$ of the target. Start using this operator far enough along the sequence that the errors for both limits in (5) are at most $`1/s`$ thereafter. Choose these starting indices strictly increasing. Use each operator until the next starting index. The action is eventually the identity modulo every fixed integer, and the invariant projection is unchanged exactly. This last choice varies from block to block, so it does not assert compatibility under norms across the blocks.

One can also use rational coefficients with archimedean operator error tending to zero. For a fixed prime $`h`$ of good reduction,
```math
Y_E(h)=\frac1{h\Omega_E}
              \left(a_h C_E-2\sum_{m\ge1}
                               \frac{a_m}{m}W_r(hm/Q)\right).
```
This follows from $`a_{hm}=a_h a_m-h a_{m/h}`$, with $`a_{m/h}=0`$ for $`h\nmid m`$. The sum in parentheses after $`a_h C_E`$ is strictly positive and tends to zero for all sufficiently large $`h`$. Indeed the $`m=1`$ term dominates since $`W_r(x)\sim e^{-x}x^{-r}`$ by substituting $`u=x+v`$ and dominated convergence. Since $`a_h`$ is integral and $`C_E\ne0`$, fix such an $`h`$ with $`Y_E(h)\ne0`$. By the sine expansion and Stirling's formula, $`c_q=-\tfrac12\log q+O(1)`$. Thus the diagonal translate in (1) has a leading term of size $`(\log q)^{r-1}`$.

For any real $`\lambda`$ set $`\nu_q=\lfloor\sqrt{\log q}\rfloor!=q^{o(1)}`$ and define a rational tensor operator by
```math
t_q=\frac{\nu_q}q\left\lfloor
               \frac{q\lambda}{\nu_q(-c_q-\log h)^{r-1}}\right\rfloor,
        \qquad
      R_q=1+t_q(\sigma_h^{\otimes r}-1)
```
for all sufficiently large $`q`$. It commutes with diagonal Galois and with factor permutations, and $`P_{\rm inv}R_q=P_{\rm inv}`$. Its denominator divides $`q`$, so it preserves all reductions in groups of order dividing $`q-1`$, since the two translates have identical reductions. It acts as the identity modulo every fixed integer for all sufficiently large $`q`$. For every real norm invariant under diagonal Galois the operator norm of $`R_q-1`$ is at most $`2|t_q|=o(1)`$. The rounding error in $`t_q`$ is at most $`\nu_q/q`$. By (1) and (2),
```math
\begin{aligned}
   \lim_q\frac{\mathcal L_q(R_q\mathcal T_q)}{qD}
                        &=\frac{C_E}{\Omega_E}+\lambda Y_E(h),\\
   \lim_{m,q}\mathcal L_q(R_q\mathcal Y_{m,q})
                        &=\operatorname{Reg}_E.
 \end{aligned}
```
This variation preserves the trace and realizes every real first limit.

All statements about the tensor operations persist after adjoining $`B_\circ`$ as an external rational factor, because its pullback is Galois invariant. Applying its ordinary regulator multiplies the answers by $`L(E,2)\Omega_E/\pi`$. These calculations show exactly what is missing in a comparison based solely on the indicated reductions, equivariance, or diagonal trace. They do not determine the value for the original distinguished units relative to the height determinant.
