# Mixed moments of the finite Poincaré regulator

Calculation. I use the notation, probability law (2) and hypotheses of [`character-holonomy.md`](character-holonomy.md). The free and analytic ranks agree at $`r\ge1`$. Write $`c_E=C_E/\Omega_E`$, $`i=\sqrt{-1}`$, $`C=\mathbb F_q^\times`$ and $`J_C`$ for the augmentation ideal of $`\mathbb Z[C]`$. Use $`L\to\infty`$ as a free parameter as in (6), with $`\log q\ge Y^4`$. All expectations below use the original **untilted** positive law unless a tilt is specified.

For a torus group-ring element $`A`$ put
```math
T^A_q(K)=\frac{\mathbb E_q[\chi(U_q(K)\Theta_q A)]}{(it)^r},
 \qquad
 M^A_q=\frac{\mathbb E_q[B_q(\chi)\chi(\Theta_q A)]}{(it)^r}.
```
Thus $`T^1_q=T_q`$ and $`M^1_q\to c_E`$. The proofs of (14) and (16) there also work for free $`L`$, since they use only the lower bound on $`\log q`$.

## 1. A change of basis in the actual finite regulator

For each large $`L`$ there exist arbitrarily large good primes $`q`$ satisfying (6) and an element
```math
\Psi\in\bigcap_{k\ge1}J_C^k,\qquad \|\Psi\|_{\ell^1(C)}\le 4\cdot 2^r r!
```
formed directly from the normalized finite Poincaré lifts, for which
```math
M^{\Psi}_q=c_E+o(1),\qquad
 \|T^\Psi_q-T^1_q\|_{H^{-s}}=o(1)\quad(s>1/2).                    \tag{1}
```
The same holds for $`\Psi^\#`$ obtained by inverting each group element. The construction uses no value of $`c_E`$ or $`R_E`$.

More precisely let $`U`$ be an oriented integral basis of the relations on the reduced $`P_j`$, and set $`A=\operatorname{red}_q(WU)`$ in additive torus notation, $`I=[E(\mathbb F_q):\langle\bar P_j\rangle]`$. For a matrix $`V`$ over the integers write
```math
D(V)=\det(1-[(AV)_{ij}])\in\mathbb Z[C].
```
For $`V\in\mathrm{SL}_r(\mathbb Z)`$ the degree $`r`$ class of $`(-1)^r I D(V)`$ is the image of the same exact tensor $`\mathcal R_q^\circ`$, by (3) of [`rational.md`](rational.md). The moments here test the determinants before multiplication by their common index $`I`$.

For $`r\ge2`$ there are four such bases $`UV_z`$, $`z=0,d,e,1`$, with
```math
\Psi = D(V_0)-D(V_d)-D(V_e)+D(V_1).
```
The individual mixed Gauss moments $`M_q^{D(V_z)}`$ tend to $`c_E,0,0,0`$, respectively. The corresponding distributions $`T_q^{D(V_z)}`$ differ from $`T^1_q,0,0,0`$, respectively, by $`o(1)`$ in $`H^{-s}`$, $`s>1/2`$. No reduction or size condition on these bases is asserted. For $`r=1`$ we instead split the single relation into two multiples summing to it. There is only one positively oriented basis in that case.

## 2. Primes and the frequencies detected by the analytic test

Fix two distinct sufficiently large odd primes $`\ell_1,\ell_2`$, depending only on the fixed data and $`r`$. For each $`L`$ put $`X=\exp(Y^{3/2})`$. We can impose simultaneously

* (6), and $`\ell_1\ell_2\mid q-1`$,
* $`A`$ invertible on taking torus exponents modulo either $`\ell_j`$,
* every positive integer at most $`X`$ an $`\ell_j`$-th power modulo $`q`$ for both $`j`$.

Here is the argument using the adelic image calculation of [`order-uniform.md`](order-uniform.md) §§1–2. Take an element of cyclotomic character one with elliptic action $`-1`$ at both primes. Raise it to the odd power $`\ell_1\ell_2`$. Since it fixes all roots of unity, its Kummer characters on every rational number at both residual primes now vanish, while both elliptic actions remain $`-1`$. Multiply by commutators from the elliptic kernel giving independent symmetric toric shifts at the two primes. The commutators fix the same rational radicals since on this kernel the rational Kummer characters are homomorphisms. The shifts allow the residual determinant in (3) of the order note just cited to be nonzero at both places. Indeed the coefficient of the product of diagonal shifts is $`\det(-2\,\mathrm{Id}_2)\ne0`$. Apply Chebotarev at finite level with the indicated cyclotomic modulus, both residual motives and the $`\ell_j`$-th roots of all positive integers up to $`X`$. These are finitely many requirements for each $`L`$, with no upper bound on $`q`$. By that order formula with multiplier one, the tensor retains the full $`\ell_j`$-part of $`q-1`$. Hence $`I\det A`$ in a cyclic coordinate is nonzero modulo both primes, giving the asserted invertibility.

Call a torus frequency $`\rho`$ detectable modulo $`\ell_j`$ if its exponent there is nonzero. If detectable at either place, then
```math
|M_q^{[\rho]}|+\|T_q^{[\rho]}\|_{H^{-s}}=o(1)\qquad(s>1/2)         \tag{2}
```
uniformly, also for its inverse. Indeed, after integrating the section factors, the remaining Fejér product has $`\exp(O(Y))`$ monomials of modulus at most one, by the elementary prime counting bound. Their rational arguments $`c=\prod_{p\le Y}p^{j_p}`$ are powers at both places. For the two halves of $`B_q`$ the additive coefficients of (5) and (8) in the character note have arguments $`c\rho`$ and $`N/(c\rho)`$. For $`T_q^{[\rho]}(e_j)`$, $`1\le |j|\le X`$, the argument is $`N|j|/(c\rho)`$. No argument can have least signed representative of absolute value at most $`X`$, since $`-1`$ is also an odd power. By (2) of [`symbols.md`](symbols.md) and the divisor bound each coefficient is $`O_E(X^{-1/3}+q^{-1/5})`$. This absorbs $`\exp(O(Y))t^{-r}`$ uniformly. The zero mode vanishes by the augmentation of $`\Theta_q`$. At $`|j|>X`$ use the uniform $`O_E(1)`$ coefficient bound and sum the squared estimates with weights $`(1+j^2)^{-s}`$. The tail costs $`O_{E,s}(\exp(O(Y))t^{-r}X^{1/2-s})`$ in norm, proving (2).

## 3. The four determinants

Write $`q-1=n_1n_2`$ with $`n_1`$ the full $`\ell_1`$-part. Choose complementary integers $`d+e=1`$ such that $`d\equiv1\bmod n_1`$, $`d\equiv0\bmod n_2`$. For any $`a\in C`$,
```math
(1-[da])(1-[ea])\in\bigcap_{k\ge1}J_C^k.                        \tag{3}
```
Indeed $`n_1(1-[da])\in J_C^2`$ and $`n_2(1-[ea])\in J_C^2`$. For an element $`x`$ of order dividing $`n`$, $`n(1-[x])`$ equals $`1-[x]`$ times $`n-\sum_{j=0}^{n-1}[jx]\in J_C`$. Iteration and Bézout with $`n_1^k,n_2^k`$ give (3). In particular the product vanishes identically under every prime-power order character.

For $`r=1`$ take $`\Psi=(1-[dA_{11}])(1-[eA_{11}])=D(d)+D(e)-D(1)`$. All three nonconstant terms are covered by (2), proving (1). The two relations $`dU,eU`$ give the original tensor on addition.

Now take $`r\ge2`$. Choose $`V_0\in\mathrm{SL}_r(\mathbb Z)`$ so that $`A'=AV_0`$ is lower triangular in $`C`$. At each distinguished residual prime prescribe a lower triangular exponent matrix with diagonal $`b_1,\ldots,b_r`$, product $`\det A`$ at that prime, and entry $`A'_{21}=b_1`$ there. Choose the diagonal so that
```math
k b_1+\sum_{j\in S} b_j\ne0
 \quad\bigl(0\le k\le2,\ S\subseteq\{2,\ldots,r\},\
                      (k,S)\ne(0,\varnothing)\bigr).                \tag{4}
```
Indeed take $`b_1,\ldots,b_{r-1}`$ freely nonzero, solving for $`b_r`$. After clearing their product each forbidden equality is a nonzero polynomial of bounded degree, with distinct monomials. The finite-field polynomial zero bound allows simultaneous avoidance at each sufficiently large prime.

For existence of $`V_0`$, use a cyclic coordinate modulo $`q-1`$. At either distinguished prime power, $`A`$ is invertible, so lift the prescribed triangular matrix keeping determinant exactly $`\det A`$ by solving for its last diagonal entry. At other prime powers, triangularize using invertible column operations. At each step move a least-valuation entry of the remaining row to the pivot position and clear the entries to its right, leaving zero rows alone. Scaling a column by a unit makes the total change have determinant one. Combine by the Chinese remainder theorem and lift to $`\mathrm{SL}_r(\mathbb Z)`$. The reduction is surjective because over a local residue ring elimination by elementary matrices suffices, including determinant-one unit scalings in pairs, and elementary matrices lift separately on each factor.

Let $`V_z=V_0(1+zE_{12})`$, so the second column acquires $`z`$ times the first. The matrix in $`D(V_z)`$ is block lower triangular with leading $`2`$-by-$`2`$ block. Put $`a=A'_{11}`$, $`c=A'_{21}`$, $`b=A'_{22}`$. Its leading determinant is
```math
(1-[a])(1-[b+zc])-(1-[za])(1-[c]).
```
It is multiplied by $`\prod_{j=3}^r(1-[A'_{jj}])`$. At $`z=0`$ only the first product remains, with constant term one, and all nonempty subset sums have nonzero exponent by (4). At $`z=d,e,1`$ choose a distinguished prime where $`z\equiv1`$. There the exponents of the factors in the two products are $`(b_1,b_2+b_1)`$ and $`(b_1,b_1)`$. Again every nonempty subset sum, including any later diagonal factors, is nonzero by (4). The two constant terms now cancel. This proves the moment and distribution assertions by (2).

Finally the signed combination over $`0,d,e,1`$ acts only on the second column by determinant linearity. Its entry in row $`j`$ is
```math
-[A'_{j2}](1-[dA'_{j1}])(1-[eA'_{j1}]).
```
Thus (3) gives membership in every augmentation power. The norm bound follows by expansion. This completes (1).

### A joint moment with the archimedean determinant

Let $`A_0\in\mathbb Z[C]`$ have bounded $`\ell^1`$ norm and only frequencies detectable at one of the two primes outside the identity. This includes the four determinants and $`\Psi`$. Let $`\omega(A_0)`$ be its identity coefficient. With $`D`$ the random matrix in §3 of the character note, put $`z=(1,\det D)^{\mathsf t}`$, $`z_0=(1,R_E)^{\mathsf t}`$. Then
```math
\begin{aligned}
 \mathbb E_q[\chi(A_0)zz^*]&=\omega(A_0)\mathbb E_q[zz^*],\\
 \frac{\mathbb E_q[B_q(\chi)\chi(\Theta_q A_0)zz^*]}{(it)^r}
   &=\omega(A_0)c_E z_0 z_0^*+o(1).
\end{aligned}
```
The first identity is exact for large $`L`$. The second uses a complex weight, so ordinary mean-square convergence alone would not justify it.

Indeed the entries of $`zz^*`$ expand in the $`Z_f`$ of (4) there with bounded integral frequency arrays $`f`$ and total coefficient norm $`O_E((mt)^{-2r})=O_E(L^{1/8})`$. Integrating the sections replaces each $`Z_f`$ by $`p_f\chi(w_f)`$. Every $`w_f`$ has all prime factors below $`Y`$, so a detectable $`\rho`$ still gives zero in the unweighted character mean and satisfies the exponential estimate in the proof of (2) with $`c`$ replaced by $`cw_f`$. At the identity use (4) and (15) with $`j=1`$ of the character note. These cover both halves of $`B_q`$ because $`\chi(U_q(e_1))=\tau(\chi)/q`$. They give the integral of
```math
\frac{g(u)}{2\Omega_E(it)^r}
 \left(L(E,1+i\theta)+(-1)^rN^{-i\theta}L(E,1-i\theta)\right)
 z(\theta)z(\theta)^*
```
up to $`o(1)`$, where $`z(\theta)`$ uses $`|w_{ij}|^{i\theta}`$ in place of $`\chi_i([m]W_{ij})`$. In fact dropping $`p_f`$ has cost $`O_E(L^{1/8} t^{-r}/J)`$ after integration, and the exponential errors absorb all polynomial losses. For $`|u|\le Lt/2`$ the vectors $`z(\theta)`$ are uniformly bounded by (1) of the character note and converge pointwise to $`z_0`$. Taylor expansion gives the stated limit by dominated convergence. Outside this range rapid decay of $`g`$ absorbs the polynomial bounds on the vertical strip and on the determinant. In particular the off-diagonal joint moment for $`\Psi`$ recovers $`c_E R_E`$. This is a product formula and leaves the ratio of the two constants undetermined.

## 4. Scope of the comparison

For any integer $`v`$, replace $`\Theta_q`$ by the group-ring element
```math
\Theta_q\bigl(1-v(\Psi+\Psi^\#)\bigr).
```
It has the original values at **all** prime-power order characters and agrees in every augmentation quotient after clearing the original common denominator. It retains evenness and the Fricke inversion relation since the multiplier is inversion invariant. Its coefficients are still $`O_{E,v}(\log q)`$, by the bounded convolution norm and the modular-symbol bound. Yet the limits of its two tests are
```math
(1-2v)c_E,\qquad (1-2v)c_E(\delta_0-dx)\quad\text{in }H^{-s},\ s>3/2,
```
by (1) and (14) of the character note. This modified element need not satisfy Manin relations or arise from any modular form. The individual mixed moments in §1 use the original modular symbol throughout. The ambiguity concerns how to use a finite tensor in this analytic test. It leaves open a comparison exploiting a distinguished representative or the full modular structure.

## 5. A different perturbation with the genuine symbol and unchanged arithmetic marginals

This assertion uses another sequence of primes. In addition to (6) require $`\log q\ll_E Y^4`$, available by applying Linnik's least-prime theorem to the class one modulo
```math
N2^{\lceil Y^4/\log 2\rceil}\prod_{p\le Y}p^H .
```
The log modulus is comparable to $`Y^4`$. There are no Kummer conditions in this section.

Put $`G=\mathcal G_q/\langle-1\rangle`$ with $`\mathcal G_q`$ as in §6 of the character note, and let $`C'=C/\{\pm1\}`$ be its common torus. Write $`x`$ for a uniform character of $`G`$, with $`\chi=x|_{C'}`$. Denote the weight (2) there by $`W(u,x)`$. Let $`\mathcal U\subseteq G`$ be any inversion-stable list containing the identity with $`|\mathcal U|\le 2^{H/4}`$, possibly depending on $`q`$. Write $`G_{p'}`$ for the prime-to-$`p`$ part.

There exists a real function $`B^*(\chi)`$ of sup norm at most $`q^{-1/2+o(1)}`$ such that $`W(u,x)(1-\lambda B^*(\chi))`$ is a normalized positive tilt for each fixed real $`\lambda`$ and all large $`L`$. For every fixed $`u`$, its expectations of
```math
x(a)\Phi(x|_{G_{p'}})
                 \qquad (a\in\mathcal U,\ p\le Y\text{ prime})       \tag{5}
```
are **exactly** those under $`W`$ for every function $`\Phi`$. Yet with $`u`$ integrated as usual,
```math
\frac{\mathbb E^*_{q,\lambda}\chi(\Theta_q)}
                          {(it)^r}\longrightarrow-\lambda c_E.     \tag{6}
```
In particular all individual primary laws are preserved, as is the joint law of any collection of components omitting at least one prime $`p\le Y`$. The list can include the supports of any chosen bounded number of finite regulator representatives, the section and lift characters, and all monomials in $`\det D`$ and $`|\det D|^2`$ from (3) of the character note. These are exact expectation assertions about (5). The whole character law can still change.

To prove this let $`S\subset G`$ contain all frequencies of $`W(u,\cdot)`$ for all $`u`$, taking the inversion-stable set of products in the Fejér expansion. Both $`|S|`$ and $`\|W\|_\infty`$ are $`\exp(O_E(Y))`$. In primary coordinates let
```math
D_p=\{(sa)_p:s\in S,\ a\in\mathcal U\}\cap C'_p,\qquad
 D_*=\{c\in C': c_p\in D_p\text{ for some prime }p\le Y\}.
```
Since $`|C'_p|\ge p^H/2`$, we have
```math
|D_*|/|C'|\le\sum_{p\le Y}2|S||\mathcal U|p^{-H}
                               \le e^{-\gamma H}
```
for some $`\gamma>0`$. Remove from $`B_q`$ exactly the Fourier frequencies in $`D_*`$, obtaining $`B^*`$. Inversion symmetry keeps it real. For any term of (5), expand $`\Phi`$ with frequencies in $`G_{p'}`$. A constant term after multiplication by $`WB^*`$ would need a surviving torus frequency with $`p`$-coordinate $`(sa)_p^{-1}\in D_p`$, impossible. This gives exact preservation and normalization.

The projection onto a specified $`p`$-frequency on $`\widehat{C'}`$ is an average against a character over that dual component, with sup norm at most one as an operator. Thus
```math
\|B^*\|_\infty\le q^{-1/2}\prod_{p\le Y}(1+|D_p|)
              \le q^{-1/2}\exp(O_E(HY))=q^{-1/2+o(1)}.
```
Also every Fourier coefficient of $`B_q=\Re\tau(\bar\chi)/q`$ has magnitude at most $`2/q`$ by grouping residues up to sign, so Parseval gives
```math
\|B_q-B^*\|_2\ll q^{-1/2}e^{-\gamma H/2},\qquad
 \|\chi(\Theta_q)\|_2\ll_E \sqrt q\log q .
```
The latter uses the cusp bound in the proof of (1) of [`symbols.md`](symbols.md). These norms are for the uniform character law. By Cauchy–Schwarz the replacement error in the weighted mixed moment is
$`O_E(\exp(O_E(Y)-\gamma H/2)\log q)=o(t^r)`$, using the chosen upper bound on $`q`$. Now (7) and (8) of the character note give (6).
