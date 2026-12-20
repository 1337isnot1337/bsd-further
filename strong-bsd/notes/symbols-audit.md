# Check of the modular symbols and height comparisons

**PROVED** denotes a derivation using ordinary established results named below. **CONDITIONAL** flags an extra hypothesis or an imported result whose application is contingent. **UNVERIFIED** includes the unverified literature discussion. **WRONG** flags a false inference, whether or not proposed by the author. **OPEN** marks the missing research statements. Numerical observations carry no asymptotic inference.

**Verdict.** **PROVED** for the analytic formula and fixed arithmetic normalization. **CONDITIONAL (b)** for vanishing of the real difference, equivalent to strong BSD given rank equality and finite Sha. **OPEN** for the general integral leading comparison. **WRONG** to identify the raw power tensor with the integral leading term or to deduce the real comparison by reducing it. At conductor 389 and $`q=11`$ the integral test passes while the cleared real difference has nonzero reduction. I reproduced 108 single and 528 mixed comparisons with no mismatches. They can constrain a proposed integer multiplier modulo explicitly computable orders, with no determination of its real normalization.

Source key and SHA-256 prefixes for the audited versions

* F = [`fricke.md`](fricke.md) (6567eeba), S = [`symbols.md`](symbols.md) (905793f0)
* A = [`rational.md`](rational.md) (14aa1a81), T = [`transfer.md`](transfer.md) (5e8855ca), C = [`reciprocity.md`](reciprocity.md) (3cd77cd8)
* FT = [`finite-tests.md`](finite-tests.md) (44cf2114), MX = [`mixed-tests.md`](mixed-tests.md) (eecb53c3), AU = [`augmentation.md`](augmentation.md) (5bd3aa35)
* Context from [`LEDGER.md`](LEDGER.md) (state and R2.1), [`PROGRESS.md`](PROGRESS.md) and [`scale-integral.md`](scale-integral.md) §5c.

## 1. F (1)–(3), S sampling and F §5

**PROVED.** Take $`r=\operatorname{ord}_{s=1}L(E,s)>0`$ throughout this section. No assumption about the algebraic rank, RH or Sha is necessary. Besides modularity I use the classical Hecke relations, Hasse bound and Weil bound for Kloosterman sums. Write $`e(z)=\exp(2\pi i z)`$, $`f=\sum a_n e(nz)`$ normalized, $`F(z)=2\pi i\int_{i\infty}^z f=\sum a_ne(nz)/n`$, $`S(x)=\Re F(x)/\Omega_E`$ at cusps. Here $`\Omega_E=\int_{E(\mathbb R)}|\omega_E|`$, including all components, and $`C_E=[s^r]L(E,1+s)`$. The input is the newform primitive itself. A modular parametrization pulling back $`\omega_E`$ to $`c_\phi 2\pi i f dz`$ requires division by $`c_\phi`$ when converting periods back to this primitive. No $`c_\phi`$ multiplies (1).

Put $`c=N^{-1/2},\,d=r-1`$. The functional equation sign is $`(-1)^r`$ by the first nonzero Taylor term. The weight-two Fricke sign is its negative $`\epsilon=(-1)^d`$ (the extra sign comes from $`i^2`$). The integration constant in $`F(-1/(Nz))=\epsilon F(z)`$ is zero since $`F(0)=L(E,1)=0`$.

The distribution $`T=\Re F/\Omega_E`$ at the boundary has Fourier coefficients $`a_{|j|}/(2|j|\Omega_E)`$ for $`j\ne0`$ and mean zero. A periodic primitive is continuous since $`\sum |a_n|/n^2<\infty`$ by $`|a_n|\le\tau(n)\sqrt n`$. Define interval integrals by parts with this primitive, including endpoint terms. Applying the same construction to the complex primitive and composing with the Fricke map on compact positive intervals gives the boundary law by distributional differentiation and division by the nonzero Jacobian. Evenness gives $`T(c^2/x)=\epsilon T(x)`$.

For $`\Re s<1`$, $`J(s)=\int_c^\infty T(x)(x/c)^s\,dx/x`$ is holomorphic by parts with a bounded primitive. Split $`[c^2/R,R]`$ at $`c`$, invert the lower half and let $`R\to\infty`$. On $`1/2<\Re s<1`$ each integrated cosine on any such interval is bounded by $`O_s(n^{-\Re s})`$ by scaling, using integration by parts beyond 1. The series is thus dominated, with insertion on compact intervals justified by the continuous primitive. The cosine Mellin integral gives
```math
J(s)+\epsilon J(-s)=\Gamma(s)\cos(\pi s/2)(\sqrt N/(2\pi))^s L(E,1+s)/\Omega_E .
```
Continue to zero. The pole of $`\Gamma`$ lowers the first degree by one and $`1+\epsilon(-1)^d=2`$. Hence the required pairing is exactly that with $`w(x)=\mathbf1_{x>c}2\log^d(x/c)/(d!x)`$. Lower powers of the same parity pair to zero. This proves (2), (3) and the monic polynomial variant, with no extra $`2\pi`$, sign or factorial.

**PROVED. Sampling detail.** For a unit $`a\bmod q`$, choose $`Aq-NaC=1`$. The map $`\left(\begin{smallmatrix}A&a\\NC&q\end{smallmatrix}\right)W_N`$ sends infinity to $`a/q`$ and $`C/q+i/(Nq^2Y)`$ to $`a/q+iY`$. Subtract the primitive at the two endpoints. This gives
```math
F(a/q)=F(a/q+iY)-\epsilon F(C/q+i/(Nq^2Y)).
```
At $`Y=1/q`$, boundedness of $`y|f|`$ gives $`|S|\ll_E\log q`$ by vertical integration. The zero frequency vanishes exactly since $`S(0)=0`$ and $`\sum_{a\bmod q}F((z+a)/q)=a_q F(z)-F(qz)`$.

At $`Y=q^{-3/2}`$, take the discrete coefficient with $`e(-ja/q)`$, $`0<|j|\le q/2`$. The first sum selects positive $`n\equiv j\bmod q`$. Restoring the omitted $`a=0`$ costs $`O_E(\log q/q)`$. For $`j>0`$ the $`n=j`$ term differs from $`a_j/j`$ by $`O_\delta(j^{1/2+\delta}q^{-3/2})`$. For negative $`j`$ there is no such term. All other terms cost
```math
\ll_\delta \sum_{h\ge1}(hq)^{-1/2+\delta}\exp(-\pi h/\sqrt q)
 \ll_\varepsilon q^{-1/4+\varepsilon}
```
for sufficiently small $`\delta`$. The inverse $`C\equiv-(Na)^{-1}`$ in the second sum gives complete Kloosterman sums of modulus $`q`$, bounded by $`2\sqrt q`$. Their normalized contribution is
```math
\ll_E q^{-1/2}\sum n^{-1/2}\tau(n)e^{-2\pi n/(N\sqrt q)}
 \ll_{E,\varepsilon}q^{-1/4+\varepsilon}.
```
Taking the real part of the function, hence averaging opposite conjugate coefficients, gives precisely $`\widehat T(j)`$ to this accuracy.

Periodize $`W(x)=\sum_{k\ge0}(w(k+x)-w(k))`$, $`0\le x\le1`$. The tail converges uniformly and $`W(0)=W(1)=0`$. Integration by parts gives $`\langle T,W\rangle=\int Tw`$, with the jump at $`c`$ included if $`d=0`$. The tail derivative is integrable. For $`d\ge1`$, $`W'`$ is BV by integrability of the piecewise second derivative and the finite jumps. For all $`d`$, $`W`$ is BV. Use the Fejér mean of degree $`\lfloor q/2\rfloor`$. A translation by $`u`$, $`|u|\le1/2`$, changes the grid in mean absolute value by at most $`(|u|+1/q)\operatorname{Var}W`$, by counting grid arcs through each point of the variation measure. Integration against $`O(\min(q,1/(qu^2)))`$ costs $`O(\log q/q)`$, hence $`O_E(\log^2 q/q)`$ after the symbols. In the continuous pairing the cost is $`O_{E,\varepsilon}(q^{-1/2+\varepsilon})`$ by summing $`j^{-3/2+\delta}\min(1,j/q)`$. Sampling the polynomial costs only another logarithmic factor in the frequency estimate. Truncate to $`0\le k<q`$ using $`\int_{q-1}^\infty |w'|\ll_E q^{-1}\log^d q`$, drop the constants by the mean and extend the upper end by $`m=\lfloor qc\rfloor`$ terms. Both changes together cost $`O_E(q^{-1}\log^{d+1}q)`$. The factor $`1/q`$ cancels the $`q`$ from $`1/x`$. Thus
```math
\sum_{\substack{m<n\le m+q^2\\ q\nmid n}}
 \frac{2 S(n/q)}{d!\,n}\log^d\!\frac n{qc}
 = C_E/\Omega_E+O_{E,\varepsilon}(q^{-1/4+\varepsilon}).
```
This proves the stated rate including rank one, without a claim of optimality.

## 2. F (4), A (1)–(5) and F (5)

**PROVED.** Let $`D>0`$ be fixed with $`DS(a/q)\in\mathbb Z`$. For example $`2|c_\phi|`$ works for an integral Manin constant and the coprime cusps here. All are equivalent to 0 on $`X_0(N)`$, whose primitive vanishes. The differences multiplied by $`c_\phi`$ are periods. Twice the real part is a real period, and in the two-component case the period lattice is rectangular and the full real length twice the real period. Use the multiplicative group $`V_q=\mathbb Z_{(q)}^\times`$ of rational $`q`$-units and tensors over $`\mathbb Z`$. The homomorphism $`l(x)=\log|x|`$ induces $`l^{\otimes r}(\otimes x_j)=\prod l(x_j)`$ with ordinary multiplication in $`\mathbb R`$. This extends to rational scalars. Reduction into $`(\mathbb F_q^\times)^{\otimes r}`$ requires integral tensors first. Rationalizing this target kills it.

F uses, in the range of (1),
```math
U(n)=\frac{(d!q^4+1)n}{d!q^4 n-2q^3+1},\quad
 Y(n)=\frac{(q+1)n}{qm+1},\qquad
 \mathcal J_q=q^2\sum DS(n/q)\,U(n)\otimes Y(n)^{\otimes d}.
```
Both entries reduce to $`n`$, occur with $`q`$ copies per residue and have numerator and denominator $`O_r(q^6)`$. The scalar $`q^3`$ acts as 1 after reduction. For $`n\gg_E q`$, expanding the two factors after dividing by $`d!q^4n`$ gives
```math
q\log U(n)=2/(d!n)+O_r(q^{-3}+1/(qn^2)),\quad
 \log Y(n)=\log(n/(qc))+O_E(q^{-1}).
```
The integrated error after division by $`qD`$ is $`O_E(q^{-1}\log^{d+2}q)`$ by the symbol bound and $`\sum 1/n=O(\log q)`$. Both lines of F (4) follow.

**PROVED. Arithmetic normalization.** Now choose lifts $`P_a`$ of a basis of the free quotient of $`E(\mathbb Q)`$, with size $`r`$. Write $`H(P)=\lim 4^{-n}h_x(2^nP)`$, $`B_{ia}=(H(P_i+P_a)-H(P_i)-H(P_a))/2`$, $`R=\det B`$. In the rigidified Poincaré extension $`G_i`$ given by $`(-P_i)-(O)`$, lift $`P_a`$ to $`Z_{ia}`$. I use the canonical adelic metric on $`\mathcal O(O)`$ and its induced Poincaré metric (the theorem of the cube with rigidification). The local log norms $`\ell_{i,v}`$ are additive on the extension and restrict to $`\log|\cdot|_v`$. The negative global sum on $`Z_{ia}`$ is the height of the rigidified difference bundle. Since $`x`$ has polar divisor $`2(O)`$, the canonical height for $`\mathcal O(O)`$ is $`H/2`$. Subtracting the heights at $`P_i,P_a`$ from that at $`P_i+P_a`$ gives $`B_{ia}`$. Thus the minus sign in the log matrix is necessary.

At finite $`p`$ a compact open subgroup maps onto an open subgroup of the compact base and its log norm vanishes by compactness. A multiple of each lift differs from that subgroup by a torus point. Hence $`\ell_{i,p}(Z_{ia})/\log p`$ is rational and zero almost everywhere by integrality. Choose a common positive integer $`b`$ clearing these denominators and, for A (5), killing the images in all component groups. Put
```math
T_{ia}=\prod_p p^{b\ell_{i,p}(Z_{ia})/\log p},\qquad
 W_{ia}=[b]Z_{ia}+T_{ia}
```
in additive extension notation. This cancels every finite log, leaving $`-b B_{ia}`$ at infinity. Such a lift over $`bP_a`$ is unique up to $`\pm1`$ by the valuations of rational numbers. No $`q`$-dependent $`b`$ is needed.

Write $`h=|E(\mathbb F_q)|`$, $`h'`$ for the order generated by the reduced basis, $`I=h/h'`$. Let $`U`$ now denote an oriented basis matrix of the kernel of $`\mathbb Z^r\to E(\mathbb F_q)`$, $`\det U=h'`$. Set $`X_j=\sum_a U_{aj}P_a`$. In each row take a fixed finite set of rational sections $`s_i`$ regular, nonzero and rigidified at $`O`$, choosing at $`bX_j`$ one bounded in log norm on its fixed compact patch. Such sections exist by triviality over a semilocal ring at $`O`$ and another closed point and compactness, or by the disjoint translates below. Then
```math
w_{ij}=(WU)_{ij}-s_i(bX_j)\in V_q,\qquad
 \mathcal W_q=I\det\nolimits_\otimes(w_{ij}),\qquad
 \mathcal R_q^\circ=I\det\nolimits_\otimes(\overline{WU}).
```
The tensor determinant uses row order and alternating columns. Outside fixed exceptional primes reduction sends $`\mathcal W_q`$ to $`\mathcal R_q^\circ`$ since all $`X_j`$ reduce to $`O`$.

For A (1)–(3), present the finite base by diagonal relations $`\Delta`$ of determinant $`h`$, with point coordinates $`t`$, lift coordinates $`u`$ in the torus, and torus values $`c_0`$ of the relations on lifted generators. Then $`V=\Delta^{-1}tU`$ is integral. The Schur identity
```math
\det\begin{pmatrix}\Delta&t\\-bc_0&bu+\overline T\end{pmatrix}
 = I\det((bu+\overline T)U+bc_0 V)
```
is an integral polynomial identity in independent bottom-row variables, proved first over $`\mathbb Q`$. Substitute in the row tensor slots only afterwards. This proves A (3), also (1) on setting $`b=1,\overline T=0`$ in additive notation. A (2) is alternation before reduction. Any independent relation columns of positive determinant dividing $`h`$ work with $`I=h/\det U`$. This justifies the smaller finite witnesses even when $`h`$ and $`q-1`$ have common factors.

For A (4), $`l(w)=-bBU+O(1)`$ entrywise. A nonzero relation $`v`$ gives a nonzero point with $`q`$ dividing its $`x`$-denominator square root, so $`2\log q\le v^tBv+O_E(1)`$. Thus the shortest length is $`\gg_E\sqrt{\log q}`$. An LLL basis of fixed rank has $`\prod_j\|U_j\|\ll_r\det U`$ by size reduction and the successive lower bound on Gram–Schmidt lengths. Cofactors give $`\|U^{-1}\|\ll_E(\log q)^{-1/2}`$. Take determinants after right multiplication by $`U^{-1}`$ and use $`I\det U=h=q+O(\sqrt q)`$. This proves
```math
q^{-1}l^{\otimes r}(\mathcal W_q)=(-b)^r R+O_E((\log q)^{-1/2}).
```
Constants include all fixed choices. Scaling $`U`$ by $`q^k`$ keeps the reduction with the original prefactor and improves the error to $`O_E(q^{-k}/\sqrt{\log q})`$ with real divisor $`h q^{kr}`$. Rounding each finite correction exponent for unnormalized lifts to a multiple of $`q-1`$ instead adds $`O_E(q)`$ per log, giving the stated $`O_E(q^{1-k}/\sqrt{\log q})`$ for $`k\ge1`$.

For A (5), use $`S_i\in\{2P_i,4P_i,6P_i\}`$, section divisor $`(S_i-P_i)-(S_i)`$ and $`x(Y)=a_Y/d_Y^2`$ reduced, $`d_Y>0`$. On the connected Néron model the closure bundle is multiplicative after rigidification. Indeed the generic group-law isomorphism has vertical divisor on the product, a multiple of the irreducible special fiber, zero by evaluation at the rigidification. Integral lifts form a compact group there. The intersection at $`X=bX_j`$ with a section $`Y`$ has order $`v_p(d_{X-Y})`$ by translation and the formal parameter, zero on different components. Subtract the order at $`O`$ and negate to obtain $`v_p(w_{ij})`$ since the normalized lift has zero finite log. Consequently
```math
|w_{ij}|=\frac{d_{X-S_i}d_{P_i-S_i}}{d_{X+P_i-S_i}d_{S_i}} .
```
For even $`b`$ the remaining sign is that of $`[b]s'(X_j)/s_i(bX_j)`$ for any rigidified auxiliary section regular and nonzero at $`X_j`$, since the other factors are a rational $`b`$-th power and positive corrections. With arbitrary signs, twice the determinant is independent of them. **UNVERIFIED** for the separate historical 266-run report in A §5. My independent checks below use the same denominator theorem.

**CONDITIONAL. F (5).** Use Theorem 1.1 of [bsd-rank PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) for rank equality and Theorem 1.1 of [sha-finite PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) for finiteness, both as hypotheses. With $`d_0=|E(\mathbb Q)_{\rm tors}|`$, $`g_E=|\mathrm{Ш}|\prod c_p/d_0^2`$, subtraction gives
```math
\frac{l^{\otimes r}}q\left(\frac{\mathcal J_q}{D}
       -\frac{g_E}{(-b)^r}\mathcal W_q\right)
 = C_E/\Omega_E-g_E R+O_E((\log q)^{-1/2}).
 \tag{H}
```
No elliptic RH is used. All constants in the question are present. This is a limit theorem with an unevaluated difference. Vanishing, even along one unbounded subsequence, is equivalent to strong BSD.

**WRONG if read as exact lift independence.** The specified expressions exist. The normalized arithmetic log ignores signs and a change of original lifts at common $`b`$ with the same sections and basis. The finite normalized determinant is independent of the oriented relation basis and of the allowed section choices up to the stated signs. The real answer at fixed $`q`$ can change with the section, e.g. multiply one section locally on a smaller patch by $`1+1/x`$ where defined and nonzero, which takes value 1 at $`O`$. This changes the log at generic points. The reduced-basis and bounded-section controls suffice for the same limit. Arbitrary lifts of the finite tensor have no such invariance. Already $`2q^3\mapsto tq^3`$ for a fixed integer $`t`$ in F preserves every residue and height bound while multiplying its real limit by $`t/2`$.

## 3. Which finite statement, and what it would take to pass to the reals

**PROVED.** Write $`J_M`$ for the augmentation ideal in $`\mathbb Z[C_M]`$, $`C_M=(\mathbb Z/M)^\times`$, $`\delta(a)=[a]-1`$, and $`\Theta_M=\sum_{a\in C_M} D S(a/M)[a]`$. Write $`R_q`$ for the image of $`\mathcal R_q^\circ`$ by multiplying the $`r`$ augmentation differences. With $`B_0>0`$ fixed clearing denominators so that $`L=B_0Dg_E/b^r`$ is even integral, the prime candidate tested with these conventions is

```math
\Theta_q\in J_q^r,\qquad B_0\Theta_q\equiv (-1)^{r+1}L R_q\bmod J_q^{r+1}.
 \tag{MT}
```

**OPEN** in general. This is type (a), an integral congruence, including small prime factors. It is a specific normalization of a Mazur–Tate type test. No identification with all formulations in the literature is assumed.

For a generator $`t`$ put $`X=[t]-1`$, $`m_0=q-1`$. The ring is $`\mathbb Z[X]/((1+X)^{m_0}-1)`$. Comparing the first nonzero degree in a multiple of the relation proves $`J_q^r/J_q^{r+1}=\mathbb Z/m_0`$ on $`X^r`$. If $`\Theta_q\in J_q^r`$, write it as a sum of $`[a_0]\prod_{i=1}^r\delta(a_i)`$. The map $`[a]\mapsto a^{\otimes r}`$ is additive on the ring as a module. Applying it to these products gives the sum of all permutations by inclusion-exclusion, since every $`a_i`$ must occur. Terms with $`r+1`$ differences map to zero. In a cyclic tensor every permutation has the same value. Therefore
```math
\operatorname{red}\mathcal J_q \quad\longleftrightarrow\quad
 r!\,\Theta_q\bmod J_q^{r+1}.
```
There is no legal cancellation of $`r!`$ in general. Also (H) uses the opposite parity sign to (MT). In fact, under (MT) the reduction of the cleared **difference** in (H) corresponds to
```math
B_0\operatorname{red}\mathcal J_q-(-1)^r L R_q
 =(-1)^{r+1}(r!+1)L R_q .
```
**WRONG** to predict zero here. At 389, $`q=11,t=2,D=2,b=B_0=1`$, taking $`g_E=1`$ as a test hypothesis, the three numbers $`\Theta_q,2R_q,\operatorname{red}\mathcal J_q`$ are $`2,8,4`$ modulo 10. Thus $`2=-8`$, yet $`4-8=6`$. At 5077, $`q=7`$, the raw cube vanishes modulo 6 while $`\Theta_q=2`$. The aligned rank-two construction in §4 avoids this discrepancy.

**PROVED. Exact missing size estimate.** Put $`\Delta_q=B_0\mathcal J_q-(-1)^r L\mathcal W_q`$. A sufficient finite family of inequalities, necessary as well by (H), is
```math
|l^{\otimes r}(\Delta_q)|\le q\,\eta(q),\qquad \eta(q)\to0
 \quad\text{for all sufficiently large good primes }q.
 \tag{Size}
```
One may restrict to any unbounded sequence. This concerns the indicated lifts with the exact $`q^2`$ summation length in §1. It is type (c), a size bound. Here is a purely integer version showing the distinction from an exact integer equality. Expand $`\Delta_q`$ in signed prime valuations, ignoring the sign units, as coefficients $`n_{\mathbf p}`$ on prime tuples. Put $`A_q=\sum|n_{\mathbf p}|`$, $`H_q=1+\max\log p`$ over the support (empty maximum 0). Choose an integer $`K\ge 1+r A_q H_q^{r-1}`$, and integers $`u_p`$ with $`|u_p-K\log p|\le1`$, obtainable by rational interval bounds. Then
```math
\left|K^{-r}\sum_{\mathbf p} n_{\mathbf p}\prod_j u_{p_j}
          -l^{\otimes r}(\Delta_q)\right|\le1
```
by telescoping the products. Thus bounding the absolute integer on the left before rescaling by $`o(q K^r)`$ is equivalent. No exact zero of that integer is required. **OPEN** for this bound. Reformulating the real measurement as integer measurements supplies no proof.

**PROVED obstruction even to control by the full finite ring.** For each $`q`$ add $`k_q(1+q)^{\otimes r}`$ to an integral lift, or $`k_q\delta(1+q)^r`$ to a group-ring lift. This has zero reduction, in the latter case before taking any quotient. Choosing $`k_q`$ nearest $`\alpha q/\log^r(1+q)`$ changes the log value or degree-$`r`$ exponential coefficient divided by $`q`$ by $`\alpha+O_r(\log^r q/q)`$ for any fixed real $`\alpha`$. For even $`r`$, reflection symmetrization doubles this shift and preserves the symmetry since the lower coefficients vanish. This works with $`M`$ in place of $`q`$ simultaneously at every divisor of $`M`$. It refutes a formal bound from the finite data. It does not disprove an argument exploiting extra structure of the particular lift.

## 4. Order and mixed comparisons

**PROVED. AU (6).** At positive rank the mean over all residues and then units is zero at every $`M`$ coprime to $`N`$. Indeed the integrated Hecke relation summed over $`d\mid n`$ gives $`\sum_{d\mid n}\sum_{a\bmod d}F(a/d)=a_nF(0)=0`$. Invert the divisor sum twice. Thus order one holds. At even positive analytic rank take $`D=2c_\phi`$ as in §2. The cusp formula gives $`k_a=DS(a/M)=k_{-a}=k_{-(Na)^{-1}}`$. In $`J_M/J_M^2=C_M`$ the symbol maps for $`M>2`$ to $`\prod_{a/\pm}(Na^2)^{k_a}`$ by pairing signs and using the zero sum. Inversion pairs reciprocal factors. A fixed class with $`Na^2=1`$ contributes nothing. For $`Na^2=-1`$ the following parity argument is essential.

Take $`u=(1+Na^2)/M`$ and $`\tau=(a+i/\sqrt N)/M`$. Then $`\left(\begin{smallmatrix}u&a\\Na&M\end{smallmatrix}\right)W_N`$ fixes $`\tau`$ and $`2F(\tau)=F(a/M)`$. The quadratic $`NM\tau^2-2Na\tau+u=0`$ has content dividing 2 since $`(N,u)=(M,a)=1`$. The CM order has discriminant $`-4N`$ or $`-N`$, the latter requiring $`N\equiv3\bmod4`$. On $`\mathbb Z+\mathbb Z\tau`$, $`\alpha=NM\tau-Na=\sqrt{-N}`$ takes $`\tau`$ to $`Na\tau-u`$ and kills $`1/N`$ on the quotient. The kernel has order $`N`$, hence is the specified cyclic group. By the class polynomial theorem the curves of a fixed order are conjugate. So are the pairs because the endomorphism conjugates up to sign, fixing its kernel as a subgroup. For $`-4N`$, $`F(i/\sqrt N)=0`$ by Fricke. For $`-N`$ use $`(1+i/\sqrt N)/2`$, whose double primitive is $`F(1/2)=0`$ by Hecke at 2. Since $`\phi`$ is rational and $`\phi(\infty)=O`$, all these CM images are $`O`$. Thus $`c_\phi F(a/M)`$ is twice a period and $`k_a`$ is even. This proves $`\Theta_M\in J_M^2`$, including the 2-part. At $`M=1,2`$ the mean suffices. On an odd prime power the only possible plus-fixed sign class is unique and its coefficient is even by the mean. Pairing the half sum under inversion gives product $`\bar N^{-\sum_{a/\pm}k_a/2}=1`$ in the sign quotient, proving the half-sum variant. This settles the required **order** at rank two for this normalization. It gives no leading term.

**PROVED. MX (1)–(5) as formal rules.** For squarefree $`M`$ away from $`N`$ write $`h_M=\prod_{p\mid M} h_p`$. Define $`A_M=\sum_{d\mid M}(-1)^{\omega(M/d)}\nu_{d,M}\Theta_d`$, where $`\nu`$ sums all lifts of a residue. Removing the one nonunit lift from the primitive Hecke identity gives $`\pi_{pd,d}\Theta_{pd}=(a_p-[p]-[p]^{-1})\Theta_d`$. Provided all $`\Theta_e`$, $`e\mid d`$, have order at least $`r`$, omitted coordinates contribute $`-(p-1)`$ and included coordinates $`a_p-2`$ in degree $`r`$. Thus $`\pi A_{pd}=-h_p A_d`$ there. The product presentation of §2 gives $`R_M=(h_M/\det U)\det\delta(\overline{WU})`$ with the kernel for all primes. Projecting away $`p`$ kills its bottom relation entries, so the top diagonal block supplies $`h_p`$, giving $`\pi R_{pd}=h_p R_d`$. These are MX (2) and (4).

Split each ring additively as $`\mathbb Z[1]\oplus J_p`$ and tensor. Support on more than $`r`$ factors is automatically in $`J_M^{r+1}`$. For the remaining supports use inclusion-exclusion of projections followed by embeddings by the identity in missing coordinates. These preserve all powers. Projecting raw symbols by Hecke proves the order assertion for all divisors from tests at at most $`r`$ primes. Then the two projection formulas prove the same reduction for $`B_0 A_M=(-1)^{r+\omega(M)} L R_M`$ in degree $`r`$. **OPEN** for the general validity of that equality, as distinct from the reduction of tests.

**PROVED. MX (6)–(7).** In degree two the mixed part is $`J_p\otimes J_q`$ modulo terms with a square on either side, hence $`\mathbb Z/g`$, $`g=(p-1,q-1)`$. Write $`e_p`$ for coordinates in a generator of $`C_p`$. The single-factor transfers have no mixed term by order two. The analytic coordinate is $`\sum_{a\in C_{pq}}k_a e_p(a)e_q(a)`$. For matrices $`T_p=(e_p(\overline{[h_p] W_{ij}}))`$, the arithmetic coordinate is
```math
T_{p,11}T_{q,22}-T_{p,12}T_{q,21}
 +T_{q,11}T_{p,22}-T_{q,12}T_{p,21}.
```
Indeed choose one bottom row at each prime in the formal Schur determinant. Each local row is multiplied by its own $`h_p`$, clearing the corresponding inverse relation matrix before substitution. Multiplying by 2 kills every sign ambiguity. No unit assumption on $`h_p\bmod g`$ occurs.

**PROVED. MX (8)–(10), AU (7)–(8).** Assume both ranks are 2. For squarefree $`M>1`$, every $`p\mid M`$ sufficiently large and $`p\ge X\to\infty`$, $`k=\omega(M)\le X^{1/4-\delta}`$, $`0<\delta<1/4`$, do the following.

1. For $`1<d\mid M`$ use all fractions in the $`d`$-grid. In §1 take $`Y=d^{-3/2}`$ and separate the transformed terms by reduced denominator $`e\mid d`$. By Weil the cost for $`e`$ is bounded by
```math
\frac{\tau(e)\sqrt e}{d}
 \sum_{n\ge1}\frac{\tau(n)(n,e)^{1/2}}{\sqrt n}\exp(-2\pi n/(N Y_e)),
 \qquad Y_e=e^2/d^{3/2}.
```
Insert $`\sum_{b\mid(n,e)}\sqrt b`$ as upper bound on the gcd factor. Summation over $`n=bj`$ costs $`O_{E,\varepsilon}(\tau(e)Y_e^{1/2+\varepsilon})`$ inside by exponential decay, valid also for $`Y_e<b`$. Maximizing at $`e=d`$ and absorbing divisor factors proves (9). The unreversed progression is the full grid. The pointwise bound is $`O_E(\log d)`$ even for smaller denominators.
2. Write $`m=\lfloor dc\rfloor,A=M^3`$, $`u(z)`$ for the positive CRT representative through $`M`$ of $`(z\bmod d,1\bmod M/d)`$. Put $`x_n=(An+u(n))/(Am+1)`$ for units, $`y_n=(An+1)/(Am+1)`$, $`v_n=y_{n+1}`$, $`h_*=(A+1)/(A+u(-N))`$. Split $`k_a=b_a+b_{-(Na)^{-1}}`$ by choosing one per two-cycle and halving fixed coefficients. Then $`\sum b_a=0`$. Use $`b'_n=b_a`$ on units in the first period after $`m`$ and zero elsewhere. For $`m<n\le m+d^2`$ form
```math
V=\sum_n b'_n([x_n]-[v_n])+(D S(n/d)-b'_n)([y_n]-[v_n]),\qquad
 Z_{d,M}=(1+\iota_{h_*})V
```
where $`\iota_h[x]=[h/x]`$. The first term is omitted off units. The identity $`(1+\iota_h)([x]-[v])=[h/x]\delta(x/v)\delta(xv/h)`$ follows by expansion. Hence $`Z_{d,M}\in I^2`$ in the positive rational $`M`$-unit ring, reducing to $`\Theta_d`$ in the embedded coordinates. This proves the pure-prime variant too, including the alternate choice of representative $`-N`$ in AU.
3. Evaluate $`\Phi_s([x])=x^s`$ on $`|s|\le1/4`$. Replacing the arguments in $`V`$ by $`n/m,(n+1)/m`$ costs $`O_E(d^{1/4}M^{-2}\log^2 d)`$ by relative errors $`O(M^{-2}/n+1/(Am))`$. The difference is $`(n/m)^s(-s/n+O(n^{-2}))`$. Replacing $`m`$ by $`dc`$ and discarding the Taylor remainder costs $`O_E(d^{-3/4}\log^2 d)`$. Sample as in §1 with $`\mathbf1_{x>c}(x/c)^s/x`$, uniformly BV after periodization since the tail derivative is $`O_E(x^{-7/4})`$. This gives $`-DsJ(s)`$ up to $`O_{E,\varepsilon}(d^{-1/4+\varepsilon})`$. The reflected contribution is $`DsJ(-s)`$ to the same accuracy since $`h_*^s=1+O_E(M^{-2})`$. By §1 their sum has $`s^2`$ coefficient $`-D C_E/\Omega_E`$, with the same error by Cauchy's formula.
4. Multiply $`Z_{d,M}`$ by $`(-1)^{\omega(M/d)}(\varphi(d)+1)`$ and by a group sum lifting the omitted factors, then sum over $`d>1`$ to obtain $`Z_M^*`$. Degree two on the $`d`$-factors is killed by $`\varphi(d)`$, so reduction is $`A_M\bmod J_M^3`$. In the real second coefficient only the augmentation of the group sum matters. The signed sum of $`\varphi(M/d)(\varphi(d)+1)/M`$ is $`(-1)^{k+1}(2\prod(1-1/p)-\prod(1-2/p))`$ by expanding the products and removing $`d=1`$. The parenthesis tends to 1. Summed errors cost $`O_{E,\varepsilon}(\prod(1+p^{-1/4+\varepsilon})-1)=o(1)`$ for $`\varepsilon<\delta`$. This proves MX (8).
5. Write $`W_M^*=(h_M/\det U)\det\delta(|w_{ij}|)`$. Twice its reduction is $`2R_M`$ in degree two. In §2 replace $`q`$ by $`M`$ in the denominator argument since the columns reduce to $`O`$ everywhere on its support. With $`h_M/M=1+O(k/\sqrt X)`$, this proves MX (10).

**CONDITIONAL. MX (11).** Add finite Sha. For $`Y_M=B_0 Z_M^*-(-1)^k L W_M^*`$, the matched finite condition is precisely $`\rho Y_M\in J_M^3`$. The missing bound $`|[s^2]\Phi_s(Y_M)|=o(M)`$ even just on an unbounded prime sequence is equivalent to strong BSD by the two limits. Changing $`v_n`$ to $`y_{n+t}`$ multiplies the leading difference by fixed positive integer $`t`$, preserving every finite value. Thus even with matched signs and factorials the issue in §3 persists.

## 5. Independent numerical audit

**CONDITIONAL computer-assisted verification** on the standard modularity, Manin–Drinfeld, Mazur prime-isogeny and semistable optimal Manin constant results (Česnavičius Theorem 1.2 as cited in FT, bibliographic attribution **UNVERIFIED** offline), and correct interval arithmetic. **PROVED** for the combinatorial deductions from the recovered integers. Neither gp nor sage was on PATH. I used independent C++17 with FLINT/Arb at 128 bits and Python integer and fraction arithmetic. I took the point lists and witness columns and translate indices from [`finite-tests.tsv`](../checks/finite-tests.tsv) (55d3adc9) as inputs and compared the remaining values and [`mixed-tests.tsv`](../checks/mixed-tests.tsv) (047c2c6c). I did not import the other note’s symbol routine, recovered periods, or point arithmetic. Here is the reproduction procedure.

* For $`y^2+y=x^3+B x^2+C x+D_1`$, take triples $`(0,-1,0),(1,-2,0),(0,-7,6)`$ and point lists $`((0,0)), ((0,0),(1,0)), ((1,0),(2,0),(0,2))`$ in conductor order. The discriminants are $`37,389,5077`$, respectively. Count solutions directly over each prime field through $`8N`$, including the singular cubic at $`N`$ for its coefficient. Generate $`a_n`$ by Hecke recurrence. For each possible prime isogeny degree $`2,3,5,7,11,13,17,19,37,43,67,163`$ I confirmed an irreducible Frobenius polynomial modulo that degree at a different prime in $`2,3,5,11`$. Thus no rational prime isogeny or nontrivial rational torsion exists. Removing a maximal full multiplication kernel from an isogeny leaves a cyclic kernel, hence the models are isomorphic to the optimal models. Use $`|c_\phi|=1`$.
* Bisect the three roots $`e_1>e_2>e_3`$ of $`x^3+B x^2+C x+D_1+1/4`$ to dyadic intervals of width $`2^{-35}`$ using integer signs. Enclose the full period $`2\pi/\operatorname{AGM}(\sqrt{e_1-e_3},\sqrt{e_1-e_2})`$. The cusp 0 has torsion image, hence image $`O`$. Check $`8(1+a_N)F(i/\sqrt N)/\Omega_E`$ contains 0 as its unique integer, so $`F(0)=0`$ by Fricke including its integration constant. For the Fourier series at height $`y`$ bound the omitted tail by $`2z^{8N+1}/(1-z)`$, $`z=e^{-2\pi y}`$, before multiplication by coefficients.
* Sum $`a_n z^n/n`$ into buckets $`n\bmod N`$, transform by complex ball DFT and take real parts at $`t`$ minus those at $`-t^{-1}`$ at height $`1/N`$. This is the cusp integral by the matrix with first column $`(t,N)^t`$. Multiplying by $`4/\Omega_E`$ gave 5,500 unique even integers. For a continued-fraction path start with denominators $`0,1`$. At each new adjacent denominator pair $`w,v`$ add $`a_N\,2S((w/v\bmod N)/N)`$ when $`v`$ is invertible modulo $`N`$, and zero when $`v=0\bmod N`$. Indeed the oriented edge has bottom row $`(v,\pm w)`$, whose coset is represented by $`(1,\pm w/v)`$ or the identity for $`v=0`$, and evenness removes the orientation sign in the argument. Fricke gives $`-\epsilon=a_N`$. All 186 unit values on the five small primes over the three models agreed with direct ball evaluations of the two-cusp formula at $`Y=1/(q\sqrt N)`$.
* Recompute $`h`$, check the relation determinant $`\delta>0`$ divides $`h`$, do rational chord and tangent arithmetic and check the curve equation and denominator squares, including $`q\mid d_{X_j}`$ and the translate units. Compute §2's unsigned ratios for $`b=1`$. For the least primitive root $`t`$ form $`a_j=\sum_a 2S(a/q)\binom{e_q(a)}j`$ for $`0\le j\le r`$. Check $`a_0=0`$, then for $`1\le j<r`$ require divisibility by $`q-1`$ and subtract $`(a_j/(q-1))X^{j-1}((1+X)^{q-1}-1)`$ before advancing. The last coefficient modulo $`q-1`$ is the class $`\theta`$. Compare to $`(-1)^{r+1}2(h/\delta)\det(e_q(w_{ij}))`$. This also verifies FT's difference-equation test, since multiplication by the cyclic generator minus 1 has image the zero-sum vectors and kernel the constants.

**PROVED from the computed data.** First five primes for each requested conductor, in the coordinates just defined. All columns after the generator are residues modulo $`q-1`$ except the final additive order. The raw column is $`\sum 2S(a/q)e_q(a)^r`$.

| $`N`$ | $`q`$ | $`t`$ | $`\theta`$ | $`2R_q`$ | raw | order |
|---:|---:|---:|---:|---:|---:|---:|
|37|7|3|4|4|4|3|
|37|11|2|8|8|8|5|
|37|13|2|10|10|10|6|
|37|17|3|2|2|2|8|
|37|19|2|8|8|8|9|
|389|7|3|2|4|4|3|
|389|11|2|2|8|4|5|
|389|13|2|2|10|4|6|
|389|17|3|10|6|4|8|
|389|19|2|10|8|2|9|

At 37 take the plus sign, at 389 the minus sign. The full rerun gave the following results.

| Test | Checked | Nonzero | Mismatches | LCM of orders |
|---|---:|---:|---:|---:|
|37, primes 7–151 except 37|32|31|0|4927924472070600|
|389, primes 7–199|43|43|0|832745376047944005847200|
|5077, primes 7–151|33|31|0|1642641490690200|
|389, all pairs from 7–151|528|116|0|70450380|

I recomputed the 75 further power-moment comparisons at $`\ell\in\{3,5,7,11,13\}`$, $`\ell>r,\ell\mid q-1,\ell\nmid h_q`$, against $`(-1)^{r+1}2r! R_q`$. There were 59 nonzero, 16 zero. For pairs I computed $`T_p`$ directly from the denominators at $`h_pP_j`$, then summed 2,724,604 unit terms at composite moduli. Exactly 96 pairs distinguish the overall sign. At $`7,19`$ I get the row-major matrices $`(4,2,2,3)`$, $`(3,9,0,2)`$, and both sides are $`4\bmod6`$ after the arithmetic factor 2. The 33 single and 528 pair tests imply all $`2^{33}-1`$ nonempty products by §4. These are dependent consequences. I separately checked the mean, both symmetries, parity and coefficient splitting at all 1,993 moduli $`3\le M\le2000`$ prime to 389. I found 1,212,706 unit symbols, 2,158 inversion-fixed coefficients, 1,346 of them nonzero, all even, matching MX.

**PROVED multiplier interpretation.** In these examples the program tests multiplier 1, without a Sha input. At a single prime passing with 1, another integer $`z`$ passes exactly when
```math
z\equiv1\bmod (q-1)/\gcd(q-1,2R_q).
```
The paired version replaces $`q-1,2R_q`$ by $`g,2r_{pq}`$. The mixed LCM divides the single 389 LCM. Thus e.g. $`389,q=11`$ tests the multiplier modulo 5 only. Only **CONDITIONAL** on (MT) for the actual arithmetic multiplier, the point list being a full basis and the stated period, torsion and component factors, does this imply the corresponding Sha congruence. The discriminants have valuation one at the unique bad prime so the reductions are $`I_1`$ and the component factors are 1. The finite computations themselves use no basis saturation. With nontrivial fixed clearing factors it is the order of the **multiplied** class that counts.

**Numerical check, HEURISTIC as evidence of convergence.** The reference is $`c/\mathrm{omega}`$ from [`numerics/curves.json`](../numerics/curves.json), with no substitution of a regulator for the analytic value. The sharp sums at 1009 and 4001 and the corresponding rational lifts are direct double-precision sums. For the larger primes group by $`x=a/q+\mathbf1_{a/q<c}`$ and sum $`\log^d((x+j)/c)/(x+j)`$ for $`0\le j<q`$. I used 128 direct terms then Euler–Maclaurin with the first, third and fifth derivatives, primitive $`\log^{d+1}(x/c)/(d+1)`$. The accelerated sharp sums agreed with the direct sums within $`10^{-12}`$ at both smaller primes. No certified rounding bound on this table is claimed.

| $`N`$ | $`q`$ | F (1) | F (4) | $`C_E/\Omega_E`$ |
|---:|---:|---:|---:|---:|
|37|1009|0.107968972|0.107970088|0.051111408|
|37|4001|0.057287422|0.057287472|0.051111408|
|37|100003|0.056433077|—|0.051111408|
|37|1000003|0.052084439|—|0.051111408|
|389|1009|0.135005008|0.136996418|0.152460178|
|389|4001|0.140444504|0.142107780|0.152460178|
|389|100003|0.149642547|—|0.152460178|
|389|1000003|0.150375702|—|0.152460178|
|5077|1009|0.287157442|0.293072063|0.417143559|
|5077|4001|0.353285283|0.354398012|0.417143559|
|5077|100003|0.403365023|—|0.417143559|
|5077|1000003|0.427459469|—|0.417143559|

All overlapping entries agree to the shown precision. In particular the early rank-one discrepancy is large. These numbers do not test the exponent or certify an equality involving Sha.

## 6. Polynomial transfer, T (1)–(5)

**PROVED for fixed data.** Take one fixed list of multiplicatively independent positive rationals $`a_i`$, one fixed nonzero homogeneous integral polynomial $`P`$ of degree $`m\ge1`$, and the point basis and normalized $`W`$ above. At $`q`$ require vanishing for **every** sufficiently large odd $`\ell\mid q-1,\ \ell\nmid h_q`$, at
```math
H_{ij}=h_q^{-1}\lambda(\overline{[h_q]W_{ij}}),\qquad
 z_i=\lambda(\bar a_i)
```
with any surjective $`\lambda:\mathbb F_q^\times\to\mathbb F_\ell`$. Changing $`\lambda`$ scales all variables together. The set of passing primes has upper proportion zero. I give the details because testing one chosen factor of $`q-1`$ is a different assertion.

1. The extension obtained from the $`r`$ Poincaré rows with common elliptic base has torus of rank $`r`$. Above the $`r`$ point columns $`bP_j`$ use the $`W_{ij}`$. Choose $`\ell`$-division lifts of these columns, a basis of the elliptic torsion plane and lifts of that basis to the extension torsion. The action on extension torsion and column divisions, with column differences taken in extension torsion, has blocks
```math
g=\begin{pmatrix}\chi I&L&K\\0&T&U\\0&0&I\end{pmatrix},\qquad\chi=\det T .
```
Indeed the kernel of the extension torsion map is $`\mu_\ell^r`$ and the elliptic image of each division difference is the Kummer cocycle of $`bP_j`$. For $`\chi=1,\det(T-I)\ne0`$, adjust the middle part of a column by $`-(T-I)^{-1}U`$. Its Galois difference is now purely toric, $`K-L(T-I)^{-1}U`$. At Frobenius multiply the adjusted division by $`h_q`$. Its base is fixed by Frobenius, hence killed by $`h_q`$, and it is now a toric division of $`[h_q]W_{ij}`$. This recovers exactly $`H`$ under the common Kummer convention $`x\mapsto x^{(q-1)/\ell}`$. Conjugation scales these and the rational Kummer values by the same cyclotomic factor.
2. On the kernel of the elliptic action the $`P_i`$-Kummer columns $`x_i`$ range over the full $`r`$-fold plane for all large $`\ell`$. By Serre open image, or CM open image over the endomorphism field and interchange of eigenlines over $`\mathbb Q`$, the module is simple with scalar commutant. The central scalar $`-1`$ kills the inflation obstruction since a central element acts trivially on cohomology and $`-1-1`$ is invertible here. A proper submodule of the direct sum would then give a nonzero scalar combination with zero Kummer class over $`\mathbb Q`$, impossible by the free basis and the Kummer sequence. The off-diagonal extension action $`L_i`$ on this kernel is pairing with $`x_i`$ by the Weil pairing up to the common choice of sign. To see this, divide the dual point $`P_i`$ by $`\ell`$. Pullback of that extension by $`[\ell]`$ is the original one, giving a splitting on $`E[\ell]`$ by the rigidified fiber over zero. Changing the division by a dual torsion point changes this splitting by its Cartier dual character, precisely the Weil pairing. The column cocycle $`U`$ is $`b x_j`$.
3. On this kernel commutators are central shifts of $`K`$ by the matrices
```math
\pm b\big(e_\ell(x_i,y_j)+e_\ell(x_j,y_i)\big)_{ij}
```
in additive coordinates, by block multiplication. Taking one nonzero column in each tuple gives each elementary symmetric direction including the diagonal since $`2b`$ is invertible. All rational Kummer coordinates vanish on these commutators since they are homomorphisms on $`\chi=1`$. Multiplication by the shifts therefore gives a uniform upper triangle along each orbit with all lower data fixed. No independence of the rational variables from the elliptic action is needed.
4. On $`\chi=1`$ the singular condition has probability $`O_E(1/\ell)`$ by counting trace 2 in $`\mathrm{SL}_2`$ (choose diagonal entries with sum 2 and solve for the product of off-diagonal entries), or by counting in a norm-one Cartan where only 1 works. The other CM component has trace zero. Rational coordinates are jointly uniform by Kummer theory over $`\mathbb Q(\mu_\ell)`$, since independence modulo powers follows from an exponent minor and persists by taking norms. Avoid the prime factors of one nonzero coefficient of $`P`$. Regard $`P`$ as a polynomial in the upper triangle. A chosen nonzero coefficient in the rational variables vanishes with probability $`\le m/\ell`$. When it does not vanish and the elliptic block is nonsingular after subtracting 1, the shift orbit gives another bound $`m/\ell`$ by polynomial root counting. Thus the unconditional probability of $`\chi=1`$ and either singularity or vanishing is $`O_{E,m}(\ell^{-2})`$.
5. For a fixed finite block of large $`\ell`$, ordinary Chebotarev and a union bound give an upper proportion $`O(\sum\ell^{-2})`$ for these exceptional events. The proportion of primes missing the whole block is $`\prod(1-1/(\ell-1))`$ by CRT and Dirichlet. Send the upper endpoint to infinity first, then the lower. This proves fixed-data T (1)–(3).

**PROVED.** The normalized vectors viewed in the powered Poincaré fibers are symmetric up to rational units at every finite place, hence up to sign. Multiplication in either variable by $`h_q`$ gives torus outputs agreeing after raising to $`h_q`$ by the two partial laws. Thus $`H`$ is symmetric at the indicated exponents. The determinant in §2 projects to $`h_q\det H`$ since $`h_q`$ is invertible there. Consequently $`h_q F(H,z)=d_1\lambda^{\otimes r}\mathcal R_q^\circ`$, for a common degree-$`r`$ homogeneous $`F`$, fixed $`d_1\ne0`$, and all tests at positive upper proportion, forces $`F=d_1\det`$ by applying the preceding result to their difference. Substitution gives T (5), $`d_1(-b)^r R`$, without a transcendence conjecture. A rational-only predictor with or without the prefactor $`h_q`$ fails. Even after conditioning on $`T,U,L,z`$ the determinant has a nonzero top term in the symmetric shifts. A further consequence is that two distinct fixed rational multipliers cannot pass the same comparison on a common set of positive upper proportion after fixed nonzero clearings. The difference would annihilate a nonzero multiple of this determinant at all tests.

**CONDITIONAL. Growing-data T.** Assume just the ERH assertion Theorem 1.1, label r:main, of [The / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex). Keep degree fixed, common data on $`X<q\le2X`$, $`s=o(\log X/\log\log X)`$ independent rationals of log height $`\le X^c,\ 0<c<1/2`$, coefficients $`\le\exp((\log X)^A)`$ in absolute value, fixed $`A\ge1`$. Take $`(\log X)^{A+3}<\ell\le(\log X)^B`$ with fixed $`B>A+3`$. A nonzero exponent minor has log absolute value $`O(s(\log X+\log(2s+2)))`$ by Hadamard. Its prime divisors and those of one nonzero coefficient have reciprocal mass $`o(1)`$ here. Bad input primes cost $`O(sX^c)`$ even by counting all prime factors.

The joint field has degree at most $`\ell^{O_r(1)+s}=X^{o(1)}`$. Outside the fixed support, $`\ell`$ and the rational supports, torsion and division are unramified by good reduction and étaleness. The log radical is $`X^{c+o(1)}`$. The local different bound $`e-1+e v_p(e)`$ gives log discriminant at most $`X^{c+o(1)}`$ including the degree factor. For clarity, a conjugacy class indicator for $`g`$ in the Galois group $`G`$ is $`|\langle g\rangle|/|Z_G(g)|`$ times induction of the point indicator from $`\langle g\rangle`$. Fourier expansion on that cyclic group has coefficient norm sum 1. Its Hecke characters on the fixed field satisfy ERH by factorization of the top zeta and holomorphy of nontrivial factors in the strip. The conductor-discriminant formula bounds base discriminant times conductor norm by the top discriminant. The standard smooth explicit formula with fixed compactly supported weight away from zero now costs $`O_w(X^{1/2}(\log|\Delta|+[F:\mathbb Q]\log(2X)))`$ per character with top field $`F`$. Indeed the Mellin transform decays faster than any power and the zero count per unit height is bounded by the log analytic conductor. Prime powers cost $`O(X^{1/2+o(1)})`$ and ramified terms $`O(X^{c+o(1)})`$. Summing over classes and retained primes costs $`X^{1/2+c+o(1)}=o(X)`$. This proves the needed effective Chebotarev bound also for the last variant in T.

The exceptional main terms cost $`O(X\sum\ell^{-2})=o(X)`$. With a fixed nonnegative smooth majorant of $`[1,2]`$ as log-prime weight, count retained divisors of $`q-1`$. The same computation for cyclotomic fields of orders $`\ell`$ and $`\ell\ell'`$ gives mean $`\mu+o(1)`$, variance at most $`\mu+o(1)`$, $`\mu=\log(B/(A+3))`$, by the prime harmonic sum and CRT for distinct primes. Chebyshev bounds the missed proportion by $`O(1/\mu)`$ after taking the limit. Now send $`B`$ to infinity. Thus T (4)–(5) hold at every sufficiently large successful scale with a fixed positive lower proportion. Elliptic and symmetric-power RH alone are not the Dedekind input used here.

## 7. C (17) and transfer for fixed rational functions

**PROVED. C (1)–(3), (7)–(10), (17)–(18).** Use a rational section of divisor $`D_i=(-P_i)-(O)`$ here, allowing its pole at $`O`$. Set $`S_u=t_{P(u)}^*`$, $`P(u)=\sum u_jP_j`$, $`u\in A_0=\mathbb Z^r`$. For $`V`$ over $`Y`$, $`L_i(V;X)=V+s_i(X)-s_i(X+Y)`$ has divisor $`D_i-t_Y^*D_i`$ and satisfies $`L_i(V+V')=L_i(V)t_Y^*L_i(V')`$ by cancellation. Its log equals the local log of $`V`$ plus $`g_i-t_Y^*g_i`$ for $`g_i=\ell_{i,\infty}(s_i)`$. Logs of these sections are in every finite $`L^p`$ by their local logarithmic singularities. At good reduction with $`Y`$ reducing to zero the section terms cancel at the generic point. Thus
```math
F_i(u)=L_i(\textstyle\sum_j u_j Z_{ij})^b\prod_j T_{ij}^{u_j}
```
is a multiplicative 1-cocycle for translation by $`P(u)`$, crucially without scaling the translation by $`b`$. Its real log is $`-b\sum B_{ij}u_j+b(g_i-S_u g_i)`$.

Form the tensor $`\mathscr C`$ by summing over permutations $`\sigma`$ with their signs the tensor in row order of $`S_{\sum_{k<i} e_{\sigma(k)}}F_i(e_{\sigma(i)})`$. For the version on columns $`u_j`$ replace the basis vectors in both occurrences. This is the cup cocycle evaluated on an oriented triangulated cube. To check the identity integrally, the coboundary vanishes since each consecutive merged step expands by the cocycle identity and cancels its two adjacent face contributions. In the homogeneous bar complex modulo a finite-index subgroup $`A'`$, the translated unit cubes over $`A_0/A'`$ and the positive basis parallelepiped of $`A'`$ are cycles. They give the same fundamental class. Indeed sending each ordered vertex tuple affinely to its lattice simplex gives the map to $`\mathbb R^r/A'`$ inducing the identity on deck groups between spaces with contractible covers. Both cycles have degree one there. Their difference is a boundary, giving C (18) after taking $`A'`$-coinvariants, without dividing by an index.

Take $`A'`$ the simultaneous relation kernel modulo $`M`$. Its action after reduction is trivial. Each $`F_i(u_j)`$ becomes the actual constant $`\overline{(WU)_{ij}}`$. Thus summing **simultaneous** translations over the image subgroup gives the determinant, then summing over cosets supplies exactly its index. The constant subgroup splits because the quotient embeds in a free divisor group. At infinity replacing each log cocycle by its constant part changes the cup product by a coboundary by the cochain product rule. Products are integrable by Hölder and Haar integration is translation invariant, hence kills this change on the unit cycle. This proves both identities
```math
\mathcal D_M(\mathscr C)= R_M^{\rm ten},\qquad
 \mathcal I(\mathscr C)=(-b)^r R.
```
Here $`\mathcal D_M`$ is the unnormalized sum over the product of all finite point groups, and $`\mathcal I(\bigotimes_i f_i)=\int_{E(\mathbb R)}\prod_i\log|f_i(x)|\,dx`$ uses real Haar of mass 1. There is no $`h_M^{r-1}`$ or $`r!`$ factor.

Let $`\Gamma=\sum\mathbb ZP_i`$ and take rational functions with divisor supported there. In $`\mathbb Z[\Gamma]`$ with augmentation ideal $`\mathfrak a`$ the principal divisors are exactly $`\mathfrak a^2`$ by degree and Abel sum, with rational descent by Riemann–Roch. Translation ratios span $`\mathfrak a^3`$ on divisors. The basis modulo this cube is $`-([-P_i]-1)([-P_j]-1)`$, $`i\le j`$, by the Laurent polynomial expansion. It is realized by $`L_i(Z_{ij})`$. Positive constants survive the quotient because their Haar log detects them. Thus $`f^b`$ is, up to sign and translation ratios, a unique positive constant $`c_f`$ times powers $`n_{ij}`$ of $`F_i(e_j)`$. For $`m(f)=\int\log|f|`$ and $`\mathcal N_q(f)=\prod_{R\in H_q}t_R^*\bar f`$, $`H_q=E(\mathbb F_q)`$, this gives
```math
b\,m(f)=\log c_f-b\sum n_{ij}B_{ij},\qquad
 b h_q^{-1}\lambda(\mathcal N_q(f))=\lambda(\bar c_f)+\sum n_{ij} H_{ij}.
```
The norm is constant by degree zero on one finite orbit. Section terms telescope by permutation, constants are raised to $`h_q`$, and translation ratios disappear. These are the same integer linear form at the two evaluations.

**PROVED. C (19)–(22).** For a fixed tensor $`T=\sum d_\nu\bigotimes f_{\nu j}`$ on these supports, constancy of $`\mathcal D_q(T)`$ as a function tensor at a positive upper proportion of primes implies $`\mathcal I(T)=m^{\otimes r}(T)`$. Zero norm there implies zero integral. Here is the argument with the nonconstant tests made explicit.

Expand each log as its mean plus the sum of $`m_P(f)=\operatorname{ord}_P f`$ times a translate by $`-P`$ of a Green function with singularity $`+\log|z|`$ and mean zero on the real group. Indeed subtracting the singularities leaves a harmonic function on the compact complex torus by degree zero, hence a constant. For nonempty selected slots $`S`$ the integral of the product of Green functions depends only on the simultaneous translation orbit $`\mathcal O`$ of their marked points. Up to a fixed power of $`b`$ the coefficient is
```math
\sum_\nu d_\nu \sum_{(P_j)\in\mathcal O}
    \prod_{j\in S} m_{P_j}(f_{\nu j})\prod_{j\notin S} b\,m(f_{\nu j}).
```
Distinct relevant difference tuples remain distinct modulo all large primes. Apply valuations at one marked tuple to the selected slots of the finite norm and the normalized norm exponent above to the others. These functionals are legitimate on the supported subgroup since the quotient embeds in the free group on complementary places. Constancy kills the valuation contraction. Exactly one translation puts a contributing tuple at the mark. Consequently the polynomial obtained by substituting the displayed linear forms vanishes at every indicated exponent, with no multiplicity. When all slots are selected the integer itself vanishes. When none is selected one needs zero norm, and the extra factor $`h_q`$ is invertible. Choose independent generators for the finitely many positive constants. By §6 each polynomial is zero identically, giving the desired real identities. For the augmentation-quotient version apply the symmetrization of §3, dividing by $`r!`$ only in the real conclusion. Subtracting $`L_0\mathscr C`$ from $`B_0T`$ proves C (20). **CONDITIONAL** for varying scales on the growing-data hypotheses of §6, common tensor per scale, common bounds on these polynomials and $`o(X/\log X)`$ exceptional primes for support collisions or bad inputs. One failed real identity would select just one nonzero witness polynomial per offending scale. With $`X^{o(1)}`$ support points of height $`O(X^{1-\delta})`$, collisions cost $`O(X^{1-\delta+o(1)}/\log X)`$ by applying the denominator bound to every nonzero difference of differences.

**PROVED. Scope of C §§8–10.** The extension to arbitrary fixed geometric support concerns **complex Haar** in general, real Haar also when all support points are real. The following verifies why the field change and orbit refinement work.

* For the norm $`N_n`$ along $`[n]`$, the product over its geometric deck group gives $`[n]^*N_nf`$, the divisor is pushed forward and the complex mean multiplied by $`n^2`$. This commutes with generic reduction off a fixed finite set by the finite étale determinant of multiplication. It changes translations by $`R`$ to translations by $`nR`$. For support in $`\Gamma+E[n]`$ apply this in complementary slots. Selected slots still use geometric valuations, with each geometric orbit split into finite rational translation orbits and one mark per part. Summing the contractions counts each tuple once. The multiplier $`n^{2(r-|S|)}`$ is harmless over the reals. A torsion-supported divisor becomes zero after this pushforward. Thus if each term has one such slot, the empty-set polynomial vanishes when rational-log variables are set to zero, whereas a nonzero multiple of the arithmetic tensor retains the nonzero multiple $`(bn^2)^r\det H`$ after the $`h_q`$ division. This proves the stated obstruction also for the translated factors whose norm has constant divisor. A translation of a torsion divisor has this property by degree zero.
* For arbitrary support take a finite Galois field $`K`$ containing all points and endomorphisms. On a subset still of positive upper proportion fix Frobenius representative $`\sigma`$ of order $`s`$ by choosing primes above the rational ones. These give degree-one primes of $`L=K^{\langle\sigma\rangle}`$, still of positive upper proportion among its primes by the prime ideal theorem. Use a finite-index free lattice $`\Lambda\subset E(L)`$. If CM is defined over $`L`$, take a CM-field basis $`P_i`$ modulo torsion over $`\mathbb Q`$ with their $`\alpha P_i`$ added for a trace-zero integral endomorphism $`\alpha^2=-D'`$. Choose $`c`$ killing the torsion of $`E(K)`$ and the quotient $`E(L)/\Lambda`$. Put $`m=sc`$, $`Y_P=c\operatorname{Tr}P`$, $`Z_P=mP-Y_P`$. The $`Z_P`$ lie in $`cE(K)\cap\ker\operatorname{Tr}`$, torsion-free with no $`\sigma`$-invariants.
* With $`\operatorname{div}f=\sum d_P[P]`$, $`\sum d_P[Y_P]`$ has degree and Abel sum zero. Each $`\sum_{Y_P=Y} d_P([Z_P]-[O])`$ is invariant and its Abel sum is in the zero invariant subgroup. Thus each divisor is principal over $`L`$. Choosing functions $`\psi_j`$ for a basis of the latter divisors across the finite input gives C (26), $`N_m f=f_0\prod(t_{-Y}^*\psi_j)^{d_{f,Y,j}}`$ with $`f_0`$ supported on $`\Lambda`$ in divisor. Constants are absorbed in $`f_0`$. At infinity take the mean over **all embeddings** of $`L`$. On rational input this gives $`m^2 m_{\mathbb C}(f)`$. For $`f_0`$ the earlier linear form uses $`\log|N_{L/\mathbb Q}c_{f_0}|/[L:\mathbb Q]`$ and absolute heights. A common even auxiliary power clears finite log denominators and principalizes the ideals by the class group exponent, giving zero finite logs. This proves the averaged normalization of (24), (27).
* At the chosen prime, distinct $`Z,Z'`$ cannot coalesce modulo rational translations for large $`q`$, else the fixed nonzero $`(\sigma-1)(Z-Z')`$ reduces to zero. The orders of $`v_j=\mathcal N_q(\bar\psi_j)`$ at these marks therefore reproduce the original integer coefficient matrix. Choose an invertible square minor $`M_0`$. For $`\ell\nmid\det M_0`$ start with $`J_0=b h_q^{-1}\lambda`$ on the leading coefficient at $`O`$ in a local rational parameter. Add $`\sum_j(M_0^{-1}\mathbf v(u))_j(y_j-J_0(v_j))`$ on input $`u`$, with $`\mathbf v`$ the selected valuations. The resulting additive rule sends $`v_j`$ to free variables $`y_j`$ and leaves constants alone. Compose with $`\mathcal N_q N_m`$, which is translation invariant on the input. This proves (28) since each $`Y`$ reduces to a rational point. Applying the previous marked contractions gives polynomial identities coefficientwise in the $`y_j`$. No independence of the archimedean $`\psi_j`$-means is being assumed.
* For (23), (25) the extra CM rules follow by transposition and adjunction of $`\alpha`$ to $`-\alpha`$ on the rigidified bundle, also isometries. The $`P_i,\alpha P_j`$ block is skew, its diagonal canonically trivial after squaring via the self-dual identification, and the $`\alpha P_i,\alpha P_j`$ block is $`D'`$ times the original. Choose lifts compatibly in these identifications. Multiplication in both variables gives the same rules at eligible odd exponents. Over $`L`$ the Kummer argument of §6 applies when CM is absent or not defined there. When CM is defined there the full Cartan acts for all large $`\ell`$. A proper submodule of the tuple of planes admits a nonzero relation over the residual CM algebra, by simplicity in the inert case or by projecting to an eigenspace in the split case. This contradicts Kummer independence since the CM basis spans up to finite index. The commutator shifts on distinct indices give independently the pair $`e_\ell(x,y),e_\ell(x,\alpha y)`$ by choosing $`y,\alpha y`$ linearly independent (possible for large $`\ell`$ since $`\alpha`$ is nonscalar), and the diagonal symmetric shift alone on equal indices. Thus the symmetric and skew variables have full shifts. The finitely generated subgroup of constants modulo roots of unity is independent modulo all large powers of prime exponent by the finite generation of the corresponding group of $`S`$-units. The cyclotomic block count over $`L`$ still factors for large primes, since the cyclotomic compositum of a finite block outside the discriminant has intersection with $`L`$ unramified at all finite primes, hence trivial over $`\mathbb Q`$. Apply §6 coefficientwise, then specialize $`y_j`$ to the averaged log means. This also covers the split case $`\sigma=1`$. On real supports the Green expansion for complex mean integrates to the same single-slot mean on the real group because the divisor has degree zero and all its translates are real. The orbit cancellations then apply to the real product integral as well. There is no such real assertion here for unrestricted nonreal divisors.

**PROVED limitation of both transfers.** The finite equality required in C is in the function-field tensor or its augmentation quotient, before any scalar contraction discarding all marked valuations. And the input must be the same tensor on a positive upper proportion, or one tensor per dyadic scale with the uniform bounds. In F the coefficients $`DS(n/q)`$, endpoints, arguments and number of terms all depend on the very prime being tested. MX has the same issue. No reduction to a common small list of constants and common polynomials has been supplied. Even the real factor $`1/q`$ cannot be inferred by observing that $`q\equiv1\bmod\ell`$. The altered widths of §§2–4 have identical finite tests at every modulus. One can always use the arithmetic determinant as a common finite representative **assuming** (MT). This says nothing about whether that representative has the analytic real value. A common rational-only polynomial of the required type would in fact be impossible by §6. The narrower uniform statement in the overview is correct. I have not audited unrelated dyadic or order-growth claims of the companion notes.

## 8. Classification and the order question

**PROVED as logic, CONDITIONAL on rank equality and finite Sha for (H).** There are two research gaps, but the identification of each with a separate half of §5c in the ledger is **WRONG** as a deduction.

1. The general integral comparison (MT) and MX (5) are **OPEN**. The order part already holds at ranks one and two with the specified denominator. The leading congruences use the arithmetic number $`g_E`$ as input. They do not even mention $`M_E=C_E d_0^2/(\Omega_E R\prod c_p)`$ as a rational coefficient. They are not the valuation assertions $`(P_p)`$ on that number. Uniqueness of a common rational coefficient, proved in §6, does not identify the real leading coefficient as that rational number.
2. Vanishing in (H), or the size bound for MX (11), is **(b)**, equivalent to the entire formula, hence to (R) **and** all $`(P_p)`$ for positive $`M_E`$. Indeed a positive rational with zero valuation at every prime is 1. Bare rationality has no reduction or interpolation property for the chosen lifts. At the level of formal lift information the kernel construction even allows different prescribed rational multipliers of the real regulator. This is a counterexample to inferring real normalization from reductions, not to BSD for the specified modular form.

**PROVED. An aligned version in all ranks, conditional on the order assumption.** AU (1)–(5) give a useful precise alternative to the raw F tensor. For clarity, put $`G(s)=s(J(s)+(-1)^{r+1}J(-s))`$ so $`[s^r]G=C_E/\Omega_E`$. The width-two difference of AU uses $`(q^3(n-1)+n)/(q^3m+1)`$ against $`v_n=(q^3(n+1)+1)/(q^3m+1)`$. As in §4, Taylor expansion and BV sampling give $`-2DsJ(s)`$ on $`|s|\le1/4`$ to $`O_{E,\varepsilon}(q^{-1/4+\varepsilon})`$, for any number $`K\asymp q`$ of complete periods. Reflection with sign $`(-1)^r`$ gives $`-2DG(s)`$, and the reduction of the unreflected sum is $`K\Theta_q`$. With width one, take twice the sum for $`K=(q+1)/2`$ minus the sum for $`K=q`$, plus the signed reflection of twice that for $`K=(q-1)/2`$ minus that for $`K=q-1`$. This has reduction $`\Theta_q`$ and real limit $`-DG(s)`$.

Here are the details for enforcing order $`r`$ if $`\Theta_q\in J_q^r`$. For a group-ring sum $`B=\sum b_i[u_i]`$ of mass $`O(q^3)`$ and numerator and denominator $`\le q^a`$, subdivide each $`u_i`$ into $`q^6`$ successive ratios $`y_{ij}`$ along the geometric progression from 1 to $`u_i`$, rounding intermediate points to the nearest $`1+qz/(q^{a+8}+1)`$ with $`z\in\mathbb Z`$. Only the last ratio can reduce nontrivially. Logs are $`O_a(q^{-6}\log q)`$ since relative rounding is $`O(q^{-7})`$. Subtract from $`B`$ the sum of coefficients below degree $`r`$ in $`\sum b_i\prod_j(1+T\delta(y_{ij}))`$. For $`r\ge2`$ this leaves an element of $`I^r`$ with zero reduction. On a fixed disk the removed terms evaluate to the log Taylor polynomial through $`r-1`$ with total error $`O_{a,r}(q^{-1})`$ allowing dependence on the disk and mass constant. Indeed repeated indices cost at most $`O_r(\sum |y_{ij}^s-1|^2(1+\sum |y_{ij}^s-1|)^r)`$ per word, $`O_{a,r}(q^{-6}\log^{r+2}q)`$, which also absorbs the linearization error.

Write $`\rho B=\delta(t)^r H`$ using a generator $`t`$, fixing one coefficient of $`H`$ to zero by the group sum. Iterated cyclic differences give $`\|H\|_1\le(q-1)^r\|\rho B\|_1`$ by bounding the range by the total variation and using zero mean for positive differences. Restore that expression by lifting $`a`$ to $`1+(a-1)/(q^6+1)`$, including the generator. Its evaluation costs $`O(q^{3-4r})`$, and the support and heights remain polynomial by the truncated expression. For $`r=1`$ no correction is needed. Applied to the width-one lift, the lower Taylor coefficients are already small by Cauchy and the order of $`G`$. This gives $`\mathcal A_q^\sharp`$ as in AU (5). With $`\mathcal V_q=I_{\rm index}\det\delta(|w_{ij}|)`$ where $`I_{\rm index}=h/h'`$, the finite comparison is
```math
\rho\big(B_0 q\mathcal A_q^\sharp-(-1)^{r+1}L\mathcal V_q\big)\in J_q^{r+1}.
```
Here $`q`$ acts as 1 on degree $`r`$ and $`L`$ kills signs. The corresponding real degree-$`r`$ coefficient divided by $`-B_0Dq`$ tends to $`C_E/\Omega_E-g_E R`$. This is a matched formulation in every rank, again with the **OPEN** size bound $`o(q)`$, even if the finite membership is granted.

**UNVERIFIED literature recollection, no browsing.** I recall Ota's work on Kato's Euler system and the Mazur–Tate refined conjecture giving order-of-vanishing results under hypotheses, using higher derivatives of Euler-system classes. I would check the coefficient localization, residual image, reduction and Tamagawa conditions, allowed auxiliary primes, full versus sign-quotient group, and passage from a Selmer rank to this exact integral symbol before importing any result. I do not recall an unrestricted all-prime integral theorem in this normalization. I recall Burns–Kurihara–Sano relating the leading Mazur–Tate conjecture to a generalized Perrin–Riou assertion for Kato derivatives. FT identifies their Theorem 4.1 as conditional on Hypothesis 2.2 and the **algebraic** version and flags BSD in Lemma 3.5 when comparing that version with the analytic one. I have not checked those references. In particular one cannot here assume either the equivalence of those versions or an identification of their normalization with MX. Invoking a comparison already using BSD to recover the archimedean identity would be circular.

**PROVED limitation, OPEN literature scope.** I know no deduction from Kato's cyclotomic main-conjecture divisibility plus rank equality and finite Sha to $`\Theta_M\in J_M^r`$ for all the relevant tame $`M`$ without residual or local hypotheses. The rank-two proof above needs no such divisibility. The distinction is algebraic. A characteristic ideal controls height-one information in an Iwasawa algebra. A lower bound on the power of the cyclotomic variable, even if obtained for a characteristic generator, is not an assertion about integral augmentation coefficients in every tame group ring. The cyclotomic specialization can forget the tame factor altogether. For example $`([a]-1)T^0`$ on a cyclic tame factor of prime order $`p`$ dies on projecting that factor to 1, but represents a generator of $`J/J^2=\mathbb Z/p`$. Multiplying by $`p`$ puts it in $`J^2`$. The same example with the $`(r-1)`$-st power works one degree below $`r`$. Moreover rationalizing the finite group ring makes all positive augmentation powers equal by the averaging idempotent. These examples refute formal cancellation or descent from the projected or rationalized order. They are not examples of elliptic curves violating the order conjecture. A separate integral derivative or control theorem retaining each relevant primary component is required by such an argument.

**CONDITIONAL assessment of the December inputs.** The two Theorems 1.1 cited in §2 give coincident ranks and make the full $`p^\infty`$-Selmer corank equal to the rank by the Kummer exact sequence. Finiteness supplies a well-defined integer for the proposed multiplier. Neither statement supplies an equality of integral Euler-system derivatives with a regulator. Corollary 1.4 and Theorem 1.10 of [rh-sym PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) concern a weighted prime-power sum and a finite-width energy bound. Their rank terms do not give the tame group-ring coefficients or a bound of the form (Size). Dedekind ERH helps with uniform detection in §6, with no construction of a common input. These are scope statements about the arguments verified here. I make no independence claim about consequences of those hypotheses by other methods.

## 9. Fake-data audit F1–F3

**PROVED.** Use exactly the substitutions in R2.1 and §5 of [`lattice-audit.md`](lattice-audit.md). A covariance statement means a proved formula remains valid for recomputed data even if both of its sides change. A fake local embedding does not specify a new rational curve, a new rational function or new lifts. Where needed I distinguish the coherent local transformation from changing just one argument.

| Identity or test | F1, enlarge Sha by $`(\mathbb Z/n)^2`$ | F2, finite-index subgroup | F3, negate one local embedding |
|---|---|---|---|
| S sampling, F (1)–(4), AU analytic and order identities, MX (1),(2),(6),(8),(9) | blind | blind, same rank | blind |
| A (1)–(5), FT denominators, MX (3),(4),(7),(10), C (1)–(3),(7)–(10),(17),(18) | blind | covariant for the new point list and its Gram matrix | simultaneous inversion preserves the local tensor under transport |
| T (1)–(5), C fixed-tensor detection | blind | valid again for independent points, excluding fixed index primes in the residual proof | unchanged under simultaneous transport, no theorem for arbitrary inconsistent local data |
| F (5), MX (11), the aligned limit of §8 as **difference** identities | still true with $`g_E`$ replaced throughout | still true with the recomputed factors | scalar limits unchanged |
| FT and MX tested residues with multiplier fixed by the program | blind as computations | recomputing the right side can break the equality | unchanged under simultaneous inversion |
| (MT), MX (5) **with the predicted multiplier** | sensitive modulo the order only | sensitive modulo the order only | unchanged under simultaneous inversion |
| Vanishing of the real difference | sensitive for every $`n>1`$ | sensitive for every index $`i>1`$ | unchanged with heights and Sha held fixed |

**F1 detail.** A passing predicted nonzero class of order $`o`$ remains a pass exactly when $`o\mid n^2-1`$, with clearing fixed. For example $`n=2`$ fails at $`389,q=11`$, and $`n\equiv1`$ modulo all the finite LCMs passes every recorded row. The unbounded-prime uniqueness argument in §6 excludes any fixed different multiplier under a common positive-proportion hypothesis. Its premise is unproved for the actual analytic symbol.

**F2 detail.** Let the free projection have determinant $`j>0`$, retained torsion size $`d'`$ and total index $`i=j d_0/d'`$. Then $`R'=j^2 R`$, $`g_E'=(d_0/d')^2g_E`$ at fixed Sha, so $`g_E'R'=i^2g_E R`$. For a pure integral basis change $`A`$ of determinant $`j`$, use a common $`b`$ and transport the normalized lifts by the two partial laws. The normalized vectors on new pairs are the $`A^t W A`$ combinations up to signs in the powered fibers. In a common finite presentation the relation columns are unchanged on the base, the point columns transform by $`A`$, the torus rows by $`A^t`$, and coordinate changes by relations are determinant-preserving column operations. Thus the arithmetic class scales by $`j^2`$ after killing signs. The same conclusion at eligible exponents follows from $`H'=A^t H A`$. For generators differing also by torsion, clear its exponent first or restrict to primes away from it. No integral cancellation at a torsion prime is being used. This already gives a concrete fake by replacing $`P_1`$ with $`2P_1`$ in the torsion-free list at 389. At $`q=11`$ the predicted signed coefficient $`2\bmod10`$ becomes $`8\bmod10`$. At index congruent to 1 modulo all the orders a finite table can again be blind.

**F3 correction.** The scalar BSD assertion uses $`C_E,\Omega_E,R,d_0,\prod c_p,|\mathrm{Ш}|`$, all fixed by this substitution. It cannot by itself see F3. If the one map $`E(\mathbb Q)\to E(\mathbb Q_p)`$ used in both places is negated, then both $`P_i`$ and $`P_j`$ are negated. The rigidified Poincaré bundle pulls back under $`(-1,-1)`$ to itself, acting identically on the torus by the two partial inverse laws. Relations are unchanged and the reduced toric values of $`WU`$ are unchanged. The denominator formula makes this visible as $`d_{-Y}=d_Y`$ with the translate negated too. For a fixed tensor on the curve this transport amounts to changing the variable by inversion and permuting the translation sum. A literal change only in one local map while holding the same points in the old fibers is generally undefined, since those fibers project to the old bases.

If instead one fixes the dual row points and negates only the column input with its lift, each local torus coordinate is inverted, so its exponent is negated. The pure determinant at that prime acquires $`(-1)^r`$, and a mixed component with exactly one occurrence acquires $`-1`$. At $`7,19`$ the mixed prediction changes from $`4`$ to $`2\bmod6`$. Exactly 96 computed pairs would reject this change **if one of their two primes alone is flipped**, not 96 failures for one fixed prime. Thus the sign sensitivity in the ledger is correct for a one-sided modification. **WRONG** for a simultaneous negation of the single embedding used in both arguments. Likewise none of these local transformations proves a new theorem about the global realization of a fake datum.

## 10. Additional compatibility check requested during the audit

**PROVED under the setup of [`character-holonomy.md`](character-holonomy.md) (4c01f815), CONDITIONAL on rank equality and finite Sha for (11), and on (12) for (13).** In this paragraph $`\Theta_q`$ is unscaled. I checked the signs, weights and compatibility in §§4–6 as follows.

For its parameters $`Y=e^L,H=\lceil Y^2\rceil,J=\lceil L^2\rceil,t=L^{-1/(8r)},m=\lfloor L^{1/(16r)}\rfloor,\log q\ge e^{4L}`$, the section denominators at $`mbP_j`$ give $`\log\operatorname{ht}(w_{ij})=O_E(m^2)`$ and $`\log|w_{ij}|=-mbB_{ij}+O_E(1)`$ by §2. Conditional character extension is uniform on a torsor under the finite elliptic dual. Row frequencies through $`J+L^{1/2}+2`$ cannot have a nonzero vanishing point combination by the denominator lower bound $`2\log q`$. Prime frequencies have log height $`O(HY\log(2Y))=o(\log q)`$, so even-character orthogonality forces equality to 1 over the positive rationals in the normalization. This proves exact mass one. The first Fejér moment of a section gives $`1-1/(J+1)`$. For a rational torus entry $`w`$, the prime factors give phase $`e^{it\log|w|}`$ up to mean error $`O_E((L^{-1}+H^{-1})m^2)`$ by the Fourier transform of the Schwartz weight and the Fejér factors. Thus the squared error for the scaled determinant is
```math
O_E\big(((L^{-1}+H^{-1})m^2+J^{-1})/(mt)^{2r}\big)=o(1)
```
by multilinearity on bounded unscaled entries. The deterministic scaled entry is $`B_{ij}+O_E(1/m+mt)`$ because the numerator is $`1-\chi_i([m]W_{ij})`$. This checks the positive sign of the arithmetic limit.

For the Gauss half with $`\tau(\bar\chi)`$, uniform even-character orthogonality at frequency $`c`$ yields $`2A_q(c)`$ in the notation of S, since the two Gauss arguments are $`\pm ca`$. In the extension-weighted version row integration leaves $`p_e\chi(w_e)`$ by the same frequency bound, $`\log\operatorname{ht}w_e=O_E(L^{1/2}m^2)=o(L)`$. In the prime expansion there are $`q^{o(1)}`$ terms. Nonintegral positive frequencies of height $`q^{o(1)}`$ have least absolute representative $`\ge q^{1-o(1)}`$ by clearing denominators, negligible by §1 together with the sampling error. For integral $`n`$, Fourier support gives $`|\log(n/w_e)|\le L/2`$. All primes of $`n,w_e`$ are then below $`Y`$ and the required exponents sum in absolute value to $`O_E(L)`$. Omitting Fejér coefficients costs $`O_E((L/H)e^{L/4+o(L)})=O_E(e^{-L})`$. The resulting finite sum equals the smoothed $`w_e^{i\theta}L(E,1+i\theta)/\Omega_E`$ integral by shifting the smoothing variable down by $`iL`$, expanding at real part 2 and shifting each term back. Compact smooth Fourier support gives the requisite strip decay. This checks (4)–(5).

On the progression (6), for $`c=a/b'>0`$ in the prime product, $`ab'`$ divides $`\prod_{p\le Y}p^H`$, so $`k=(1-q)/(ab')`$ is divisible by $`N`$. The displayed parabolic in that note has determinant 1, trace 2, sends 0 to $`(b')^2k/q`$ and $`(b')^2 k\equiv b'/a\bmod q`$. Its primitive increment vanishes at its fixed cusp. Hence the unmodified expectation is zero. For the conjugate Gauss half the arguments are $`\pm(ca)^{-1}`$ in the symbol index $`a`$. Substitution by $`-(Na)^{-1}`$ gives $`2(-1)^r A_q(N/c)`$, hence $`(-1)^r N^{-i\theta}L(E,1-i\theta)/\Omega_E`$ after smoothing. The two central terms agree since $`(-1)^r(-i)^r=i^r`$, and $`Lt\to\infty`$ suppresses the Schwartz tails. The tilt $`1-\lambda\Re\tau(\bar\chi)/q`$ divided by its mean therefore contributes **minus** $`\lambda`$ times $`C_E/\Omega_E`$ after division by $`(it)^r`$, and preserves the determinant limit as its relative change is $`O_\lambda(q^{-1/2})`$.

In the pushout the row characters agree on the common torus and hence descend. In degree $`r`$ the image of $`\mathcal R_q^\circ`$ is $`h_q\det\delta(W_{ij})`$ by column alternation on the original relation basis. No injection on augmentation quotients is needed. The determinant in (10) has image $`(-m)^r\det\delta(W_{ij})`$. The first term of (10) contributes $`(-1)^{r+1}D_0 g_E m^r h_q\det\delta(W_{ij})`$ after clearing by $`D_0`$ and using (12), since $`q`$ acts by 1 on the incoming degree-$`r`$ quotient. This cancels exactly, proving (13). For unspecified lift signs choose $`D_0g_E`$ even or retain actual signed lifts. With $`\lambda=1`$, (11) is $`-C_E/\Omega_E+g_E R`$ since $`h_q/q\to1`$. I find no sign discrepancy. **OPEN** for the finite premise and the required smallness of the expectation. The variation with $`\lambda`$ proves that positivity and (13) alone do not imply smallness.

**PROVED fake-data check for this extension.** The two individual character moments are blind to F1 and covariant for the free sublattice in F2. In (10)–(11) the arithmetic contribution scales as in §9 after the explicit coefficient is changed. For F3 the pushout law is carried along by simultaneous inversion on both arguments, transporting the sections too. A flip at only one fixed prime cannot change an asymptotic as $`q\to\infty`$. The finite implication (12) to (13) is formal for any multiplier. Its premise has the multiplier sensitivity of (MT) with the stated clearing, and the pushout may lose information.

## Decision

**CONDITIONAL (b).** The real vanishing assertion is strong BSD under the two named hypotheses. **OPEN.** The most useful single next step is to prove the signed integral degree-two leading congruence at conductor 389 for every good prime $`q\ge7`$, using the two displayed points and the full cyclic quotient, including its 2-part. Order, normalization, and the criterion distinguishing the proposed multiplier from every other fixed rational one are already available. A proof of that finite statement would still require a separate argument to connect it to the real leading coefficient.
