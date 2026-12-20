# Independent audit of pair periods and finite Kummer averages

This is a check of [`pair-period.md`](pair-period.md) and [`finite-kummer.md`](finite-kummer.md). Throughout $`H(P)=\lim 4^{-j}h_x(2^jP)`$, $`R_E`$ is the determinant for this quadratic form, $`d=\#E(\mathbb Q)_{\rm tors}`$, $`b=\Omega_E\prod c_p`$, and $`C_E=L^{(r)}(E,1)/r!`$. There is no further height factor of $`2^r`$.

**OPEN.** The normalization checks supply no identification of the higher-rank quotient with the order of Sha.

## A. Pair periods

### A(i). Local factors, (1) and (3)

**PROVED.** The corrected $`1+1/p`$ is necessary. The scalar $`1/(4\zeta(2)^2s)`$ is consistent with the desired absolute normalization. Its use for the leading term is conditional on the analytic hypotheses of A(iii).

Write $`D=[u,v]`$, $`w=tu+v`$, and $`x=w/\rho`$, where $`|\rho|=\|w\|`$ in the Euclidean or local maximum norm. The projective measure pulled back to $`t`$ is $`|D|\,dt/|\rho|^2`$, by differentiating the fractional linear map. The brackets supply $`|t|^{-2s}|D|^{-4s}|\rho|^{4s}`$. Since $`F(x)=f_g(t)t^2D^2/\rho^4`$, the gamma factor is unchanged by this square and the absolute-value power contributes
```math
|t|^{2s-1}|D|^{2s-1}|\rho|^{2-4s}.
```
Multiplying gives $`L_v=|D|_v^{-2s}J_v`$. This uses the original columns in the brackets. For fixed rational $`g`$, $`\prod_v |D|_v=1`$, so the factors cancel once all finite divisors of the numerator and denominator are included. The cancellation need not hold uniformly in a moving sum over pairs at a finite prime cutoff.

At a prime put $`q=p^{-1},\ z=p^{-s},\ z'=q/z,\ R=z'/z`$, and $`\beta=(1-z^2)/(1-(z')^2)`$. Write $`W=\beta U_p(F,s)`$, and use projective probability $`\mu`$. For a primitive column $`u`$ the bracket depth $`j`$ has tail probability $`p^{1-j}/(p+1)`$ for $`j\ge1`$. Summing the geometric series gives
```math
k_u(x)=a|[u,x]|^{-2s},\qquad
 a=(1+q)\frac{1-R}{1-(z')^2}=1-\beta R=(1+q)\beta a_p^*,\qquad
 \langle k_u\rangle=1.
```
Since $`d\lambda_p=(1+q)d\mu`$, two kernels cost $`a^2`$ but only one measure changes. Hence
```math
V_p=\langle W k_u k_v\rangle=(1+q)\beta^3(a_p^*)^2 L_p(u,v),\qquad
 c_p^*L_p(u,v)=\frac{1-qz^2}{1-q}m_p^{-2} V_p.
```
In these formulas $`L_p(u,v)`$ is the projective integral, distinct from the elliptic Euler factor $`L_p(E,1+s)`$. Omitting the factor $`1+q`$ would put a divergent reciprocal product into the split answer.

### A(ii). Real place, (4)

**PROVED.** With the real gamma normalization of [`triple-orbit.md`](triple-orbit.md) (1), $`s G_\infty(+1,s)\to2`$ since $`\Gamma_{\mathbb R}(1)=1`$, while $`G_\infty(-1,s)\to\pi`$. On the projective circle $`sU_\infty`$ therefore tends to $`2\mathbf1_{F>0}|F|^{-1/2}`$ in $`L^{3/2}`$ by simplicity of the zeros. For unit columns either bracket factor tends to 1 in $`L^6`$ uniformly by rotation, using $`12s<1`$. Hölder gives convergence of their product in $`L^3`$ even on approach to the diagonal. Removing the two column norms now gives
```math
sL_\infty=(\|u\|_2\|v\|_2)^{-2s}
 \left(2\int_{F(x,1)>0}\frac{dx}{\sqrt{F(x,1)}}+o(1)\right).
```
The quartic of [`ideal-reflections.md`](ideal-reflections.md) has $`F(x,1)=(2y+a_1x+a_3)^2`$ on the curve. The two sheets over positive values of $`F`$ contribute the factor two in this integral. All positive intervals are included, giving the integral of $`|\omega|`$ on **all** of $`E(\mathbb R)`$, including the second component when it exists. The projective measure already uses angles modulo sign. No additional circle or component multiplier applies.

### A(iii). The pair sum, (2)

**CONDITIONAL** on positive rank, analytic rank equality, and the elliptic prime estimate in §5 of [`split-sign.md`](split-sign.md). Specifically I use
$`\sum_{p\le x}a_p\log p/\sqrt p\ll_E\sqrt x\log^2(2x)`$.
These are the analytic assumptions of the note. In terms of the supplied unrefereed inputs they use the December rank manuscript Theorem 1.1 ([bsd-rank PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf)) and the usual explicit-formula consequence of the elliptic RH manuscript Theorem 1.1 ([rh-sym PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf)). The latter states RH for the completed function. The displayed prime sum is an additional deduction. The former explicitly leaves the leading coefficient undetermined in general. No finiteness or BSD leading-term hypothesis is needed.

Here is a direct calculation independent of the principal eigenfunction expansion. Use the reference product
```math
E_p(s)=\frac{c_p}{(1-q^2)^2}(1-qz^2)^2 L_p(E,1+s)^{-1},\qquad
 \mathcal E(s)=\frac{\zeta(2)^2\prod_p c_p}{\zeta(1+2s)^2 L(E,1+s)}.
```
Partial summation of the assumed estimate gives ordinary prime-order convergence of the first powers for fixed $`s>0`$. Higher powers converge absolutely by Hasse, and continuation from $`\Re s>1/2`$ identifies the product. Thus $`\prod E_p(s)=\mathcal E(s)\sim4\zeta(2)^2(\prod c_p)s^{2-r}/C_E`$. At every fixed prime $`E_p(0)=c_p n_p/[p(1+q)^2]`$. Here $`n_p=pL_p(E,1)^{-1}`$ counts the nonsingular points. To see that $`E_p(0)=\langle W_0\rangle`$, observe that on the split locus $`W_0=2|F|_p^{-1/2}/(1+q)`$, elsewhere zero, with one more $`1/(1+q)`$ in projective probability. The two sheets recover minimal local volume $`c_p n_p/p`$, including at 2. Simple roots give the same Hölder bounds as at infinity, so $`c_p^*L_p(u,v)/E_p(s)\to1`$ uniformly for primitive local columns at each fixed prime.

**PROVED local expansion.** At odd good primes of the quartic put $`B=(1-q)/(1-(z')^2)`$, $`C=(z-z')/(1-(z')^2)`$. At a unit direction of character $`\chi`$, $`W=B+\chi C`$. On a root residue disk the conditional mean is exactly $`B`$. Indeed, conditional valuation $`j\ge1`$ has probability $`(1-q)q^{j-1}`$, with uniform unit part. For $`j=2k+1`$ the weight is $`\beta R^{-k}`$, and for $`j=2k`$ its mean is $`B R^{-k}`$. The sum is $`(1-q)(\beta+qB/R)/(1-q^2/R)=B`$. Therefore
```math
M=\langle W\rangle=B-\frac{a_p}{p+1}C .
```
When $`u,v`$ belong to different unit residues, $`k_u-a,k_v-a`$ have disjoint supports, and
```math
V_p=a^2 M+a(1-a)(W(u)+W(v)).
```
Expanding at $`0<s\le1/32`$, with $`\delta_p=z'-qz`$, gives
```math
M=1-a_p z/p-q+O(p^{-3/2+2s}),\qquad
 \log\frac{c_p^* L_p(u,v)}{E_p(s)}
 =(\chi_u+\chi_v-2)\delta_p+O(p^{-3/2+8s}).
```
In fact $`1-a=\beta R`$, $`(1-a)C=\delta_p+O(p^{-2+4s})`$, and $`m_p=1+\delta_p+O(p^{-2+2s})`$. The factor $`(1-qz^2)/(1-q)`$ changes the $`-q`$ in the mean to $`-qz^2`$, as required by $`E_p(s)`$. For a fixed rational pair, any nonsquare has a nonprincipal quadratic character. The reciprocal prime sum on its inert primes diverges by the prime number theorem in progressions. Since $`\delta_p=(p^s-p^{-s})/p`$, the product is then zero. Split pairs have an absolutely summable residual log product.

For uniformity on the exceptional primes, the weighted mass of a depth-$`j`$ ball is $`O(p^{-j+\lfloor j/2\rfloor})`$. This follows from the valuation law just used, or the bound on $`W`$ on disks that leave a root earlier. Off the first disk $`k_y=a`$. On depth $`j\ge1`$ use $`p^{2sj}-1\le j(1-z^2)p^{2sj}`$. Summing even and odd shells gives $`\langle W|k_y-1|\rangle\ll\beta p^{-1+4s}`$ and $`\langle W(k_y-1)^2\rangle\ll\beta^2p^{-1+8s}`$. Thus the difference of the log ratio from its value for two separate split unit residues is $`O(s\log p\,p^{-1+8s})`$ even at collisions, by Cauchy–Schwarz and the preceding formula for $`V_p`$. The reference value may simply be defined algebraically by using $`B+C`$ twice. Its log tends to zero at fixed good primes and is dominated by the summable error above. The finitely many other fixed places have uniform convergence.

For $`H_0=h(u)+h(v)`$, where $`h`$ is log maximum norm on primitive columns, the log size of the integer $`F(u)F(v)[u,v]\ne0`$ is $`O_E(1+H_0)`$. Splitting its prime divisors at $`1+H_0`$ gives total exceptional error $`O_E(s\sqrt{1+H_0})`$, using $`p^{-1+8s}\le p^{-3/4}`$. The result on split pairs is
```math
\mathcal P_s(g)=\frac{b}{C_E}s^{-r}
 \exp\{-2sH_0+o(1)+O_E(s\sqrt{1+H_0})\}.
```
The real $`L_\infty`$ contributes one $`1/s`$ and (1) contributes a second $`1/s`$ and divides out $`4\zeta(2)^2`$. This explains the normalization without assuming a split pair has a uniform relative error at arbitrarily large height.

**PROVED lattice constant.** The error in the exponent is controlled by changing 2 to $`2\pm\epsilon`$ and a bounded factor tending to one for fixed $`\epsilon`$. Each split nonbranch rational direction corresponds to exactly $`P,-P`$. The excluded fixed points under negation are the finitely many rational 2-torsion points, including $`O`$. Since $`h(x(P))=H(P)+O_E(1)`$, Gaussian summation for the free lattice of covolume $`\sqrt{R_E}`$ gives
```math
Q(\alpha s)=\sum_{\text{split nonbranch }u}e^{-\alpha s h(u)}
 \sim\frac d{2\sqrt{R_E}}\left(\frac{\pi}{\alpha s}\right)^{r/2}.
```
All torsion translates occur before division by two. The right torus fixes the order of the columns, so the required sum is $`Q(\alpha s)^2-Q(2\alpha s)`$. There is no division by the Weyl group. The diagonal is $`O(s^{-r/2})`$, negligible for $`r>0`$. Taking $`\alpha\to2`$ gives exactly $`\frac14(\pi/2)^r d^2/R_E`$ after multiplication by $`s^r`$. This proves the asserted conditional (2).

### A(iv). Triple regularization and (10)

**PROVED for the cancellation. CONDITIONAL for the limit** on A(iii) and the regularization of [`triple-orbit.md`](triple-orbit.md) §§1–3. Write $`\mathcal I=\prod_v^{\rm reg} I_v`$. The reference triple is ordered, its stabilizer trivial, and in projective variables the three Haar denominators change the three bracket powers from $`1-2s`$ to $`-2s`$. No factor $`3!`$ occurs. At finite places $`\tau_p=\operatorname{tr}K_p^3=\langle W_1W_2W_3 k_{12}k_{23}k_{31}\rangle`$ with three independent probability variables. At infinity $`\tau_\infty=(a_\infty^*)^3 I_\infty`$. The completed zeta reflection cancels the product of the $`a_v^*`$, and the two inverse powers of $`\beta`$ per operator give
```math
\mathcal I^{1/3}
 =\left(\frac{\zeta(2s)}{\zeta(2-2s)}\right)^2
  a_\infty^* I_\infty^{1/3}\,\mathcal E(s)
  \prod_p\frac{\tau_p^{1/3}}{E_p(s)}.
```
This agrees with the trace-ratio prescription there by cancelling $`\nu_p`$ before multiplying. To check convergence, the weighted Hilbert–Schmidt squared error on subtracting the constant kernel $`a`$ is $`O(p^{-1+4s})`$ by integrating the depth tails using $`\langle(P_j W)^2\rangle=O(j+1)`$ for the depth-$`j`$ conditional mean, by the same valuation law. The nonleading eigenvalue cubes therefore sum absolutely to $`O(p^{-3/2+6s})`$. With the principal eigenvalue estimate (5) of [`ideal-reflections.md`](ideal-reflections.md), the displayed ratio has uniformly summable deviations from 1. At each fixed prime the kernel goes to rank one, so the product of ratios tends to 1. Likewise $`s^3 I_\infty\to\Omega_E^3`$ by the integrable real kernels, and $`s a_\infty^*\to1`$. The zeta quotient squared tends to $`1/(4\zeta(2)^2)`$. This gives $`s^r\mathcal I^{1/3}\to b/C_E`$. The denominator in (10) uses its **square**. Thus
```math
4(2/\pi)^r\,
 \frac{\tfrac14(\pi/2)^r (b/C_E)d^2/R_E}{(b/C_E)^2}
 =\frac{C_E d^2}{bR_E}.
```
There is no residual period, completion factor or power of two.

## B. Finite Kummer witnesses and the average

### B(i). Equivalence (1)

**PROVED using classical scalar homotheties, Chebotarev and local Kummer theory.** This proof concerns the chosen Selmer groups of an actual elliptic curve. No global finiteness of Sha is used.

As in §8 of [`kummer-reflections.md`](kummer-reflections.md), use the scalar homothety theorem in the form that the $`\ell`$-adic image contains an open subgroup of scalar units for each $`\ell\mid k`$. Intersect the joint image with sufficiently deep principal congruence groups. Its projections have finite index in the individual images. This closed subgroup of the product of pro-$`\ell`$ groups is the product of its projections because powers of each tuple with exponents tending to 1 at one prime and 0 at the others isolate a coordinate. Hence one can choose $`L_0`$, supported on and divisible by all primes of $`k`$, giving both scalars $`c=1+kL_0,\ b_0=1+L_0`$ in the joint image. They are central in the **torsion image**. They need not be central in the larger field cutting out the cocycles.

Let $`n=k^2L_0,\ M=E[n]`$, and let $`\Gamma`$ be the finite Galois group defining the torsion action and representatives of all of $`\mathcal S_n`$. Such a common group exists by finiteness of $`\mathcal S_n`$ and continuity of the finite affine actions. It also works for every $`\kappa_n(P)`$ up to coboundary. For an unramified prime outside $`S`$, reduction identifies $`E(\mathbb Q_p)/n`$ with $`E(\mathbb F_p)/n`$ because the formal kernel is uniquely $`n`$-divisible. By Kummer injectivity a local difference vanishes exactly when its unramified cocycle has $`u(g)\in(g-1)M`$ at Frobenius. This test is unchanged by adding a coboundary or conjugating $`g`$. Chebotarev gives a prime in each conjugacy class outside all excluded primes. Thus **one common lift** $`\eta`$ matching the local tests implies that at every $`g\in\Gamma`$ at least one of $`u_\pm=\eta\pm\kappa_n(P)`$ passes. The sign may vary.

Here is the descent in detail. On $`K=\ker(\Gamma\to\operatorname{Aut}M)`$ the two cocycles are homomorphisms whose kernels cover $`K`$. A group cannot be the union of two proper subgroups, by multiplying an element exclusive to each. One cocycle $`u`$ descends to the torsion image. If its projection $`[kL_0]u`$ vanishes in $`H^1(\mathbb Q,E[k])`$, we are done. Otherwise $`u`$ must fail the test at both scalars. Indeed if it passed at either, subtraction of a coboundary would set its value there to zero. Commutation then annihilates the new cocycle pointwise by $`kL_0`$ or $`L_0`$, hence its projection vanishes. This uses projection to the smaller module, which is stronger than annihilation in cohomology with values in $`M`$.

The other cocycle $`v`$ must now pass at every lift of $`c`$ and $`b_0`$. Comparing lifts $`g,ag`$ of $`c`$ with $`a\in K`$ shows $`v(a)\in kL_0M=E[k]`$. Thus $`[k]v`$ descends to the torsion image with values in $`kM=E[kL_0]`$. At $`b_0`$ it passes in this smaller module, because $`v(g)\in L_0M`$ at a lift. Subtract a coboundary in $`kM`$ and commute with $`b_0`$ to obtain pointwise annihilation by $`L_0`$. This is precisely vanishing of the projected class of $`v`$ in $`E[k]`$. This explains the spare factor $`k`$ in $`n`$. In the other direction take $`\eta=\pm\kappa_n(P)`$, using functoriality of Kummer under $`[n/k]`$.

**CONDITIONAL finite example** on the reported PARI two-descent, with the reduced witness calculation checked directly. For 37a1, $`y^2+y=x^3-x,\ k=2`$, PARI 2.19.1 returned rank bounds $`[1,1]`$, Cassels-pairing rank 0 and trivial torsion. Thus its two-descent gives $`\dim_{\mathbb F_2}\mathcal S_2=1`$. At 17 the curve has 18 points, eight nonsplit projective directions and $`(0,0)=P`$ has order 18. In order for $`j=0,\ldots,9`$, the abscissas of $`jP\bmod17`$ are
```math
\infty,0,1,16,2,13,6,7,9,10 .
```
The remaining eight repeat in reverse by negation. Thus $`\mathcal S_2\to E(\mathbb F_{17})/2`$ is injective. This prime satisfies the ordinary size exclusions of [`finite-pairs.md`](finite-pairs.md) §1. Take $`S`$ without 17. For every allowed $`L_0`$, $`n`$ is a power of two and $`nE(\mathbb F_{17})=2E(\mathbb F_{17})`$. Hence $`\Sigma=\{17\}`$ suffices for (1) by projection. A lift of the desired label exists by rational Kummer, and the opposite label already fails at this prime. This is a direct reduced test, with no claim that one prime meets every conjugacy class of the full auxiliary field. A full Chebotarev set can include 17 since good primes away from $`n`$ are unramified for the torsion and the Selmer cocycles.

### B(ii). Equation (14) and synthetic replacements

**PROVED.** The numerical factor $`\#\mathrm{Ш}[k]^{-1}`$ is exactly the fraction of labels supported by rational points. The support assertion itself uses B(i). The finite Fourier masks need not be independent of the Selmer data.

I checked the passage from the Fourier average as follows. With the notation of [`finite-kummer.md`](finite-kummer.md) §5, the local transform of $`p\mathbf1_{[u,x]=0}-1`$ is the indicator of the nonzero part of the same line. Thus two columns give the common-line test divided by $`N_p`$. At the fixed witness modulus the simultaneous mask is invariant under scalar units, so the CRT twists cost no factors. For the parity average the Dirichlet series for $`b_m`$ has local series $`(1+(B_p-1)x)/(1-x)`$. Convolving by 1 cancels the extracted $`1/\zeta`$ and taking the difference of summatory functions at $`T,T/2`$ gives exactly the weight $`e_T`$. With two principal characters the divisor main term leaves $`T\log 2`$. A single principal character only gives a linear main term, which cancels. For two split columns the surviving local factor is $`1+(B_p-1)/p`$, equal to $`1,0,p-1`$ when zero, one, or both columns vanish modulo a prime outside $`S\cup\Sigma`$, respectively. This gives $`C_W^\circ`$.

For the error, away from determinant and nonzero quartic divisors, the first residual coefficient is $`O(p^{-1/2})`$ by Hasse, and higher ones are $`O(j+1)`$ in degree $`j`$. At primes dividing nonzero quartic values away from the determinant, the absolute product at $`1/2+\epsilon`$ costs $`O_\epsilon((UV)^\epsilon)`$ by quartic growth. At determinant primes the norm is $`O(p^{1/2-\epsilon})`$ if at least one column survives and $`O(p^{3/2-\epsilon})`$ otherwise. Absorbing constants for large primes, the latter costs can be charged to $`|[u,v]|^{1/2}\gcd(\operatorname{cont}u,\operatorname{cont}v)^{1/2}`$. Together with the hyperbola decomposition and Pólya–Vinogradov for conductors $`O(U^4),O(V^4)`$ this gives (11)–(13). Summing over the common content divisors costs $`\sum l^{-7/2}`$. The two-dimensional sums in each column add two to each exponent. The convolution inverse is absolutely summable against $`(ab)^{-2}`$ because the nonconstant local norm $`(p-1)/(p^2-1)^2`$ is less than one and summable. Its tail against $`(ab)^{-3}`$ beyond the square of side $`T`$ is $`O(T^{-1})`$. Thus (10) gives integrated error
```math
O_\epsilon\left(X^{-\delta/2+(17+\delta)\epsilon}+X^{-8-\delta}\right)
 \quad(T=X^{14+\delta}),
```
which tends to zero for sufficiently small $`\epsilon`$.

The angular moment in [`finite-pairs.md`](finite-pairs.md) (10) also has the stated scale. The opposite angular frequencies $`j=0,2,4`$ of the two radial integrals each give $`j/(2\pi)`$, by differentiating the Laplace transform of $`J_j`$ at zero after radial damping and using $`\int\rho(a)\,da/a=1`$. Thus the factor is $`\sin^2\theta(\cos4\theta-\cos2\theta)/(2\pi^2)`$. The balancing map sets the first projective moment to zero. Nonatomicity then gives $`8\pi^2 I_\xi=1+3|m_2|^2-|m_3|^2>0`$.

Put $`a_k=k^r\#E[k](\mathbb Q)`$. By (1), a label off $`\mathcal A_k`$ contributes zero on the primitive split side. For a label on it the mask selects $`e_\xi`$ rational cosets of $`kE(\mathbb Q)`$, with $`e_\xi=1`$ for self-opposite labels and 2 otherwise. Each coset retains $`d/\#E[k](\mathbb Q)`$ torsion translates and the free lattice scales by $`k`$. Two signed primitive columns per direction correspond to two rational lifts away from finitely many branch points. Hence the count to log norm $`u`$ is
```math
\frac{e_\xi d}{a_k\sqrt{R_E}}v_r u^{r/2}(1+o(1)).
```
The two signs have the same real $`x`$-pushforward. Translation in lattice balls yields Haar probability on the relevant closed coset. The bounded log-height error has no effect. In the double integral, strips of width $`\sqrt{\log X}`$ at the log-radius endpoints have negligible relative count, and the determinant square and Schwartz bounds make the tails exponentially decreasing in log radius. The interior moment tends uniformly to the angular test. Thus the leading pair count is the square of this coefficient times $`I_\xi`$, with no Gaussian $`\pi^r`$ in place of $`v_r^2`$. Multiplication by $`a_k^2/(e_\xi^2 I_\xi)`$ leaves $`v_r^2 d^2/R_E`$ for each supported label. The sole remaining group-size factor is
```math
\frac{|\mathcal A_k|}{|\mathcal S_k|}=\frac1{\#\mathrm{Ш}(E)[k]}
```
by the Kummer exact sequence. The averaging does insert this index. The Fourier calculation has not deduced it from analytic data.

**PROVED qualification to the replacement test in [`lattice-audit.md`](lattice-audit.md) §5.** Retaining the exact support assertion (1) and adding empty labels changes the result only by the index. But preserving local images alone is insufficient. For example, at $`k=2`$ adjoin a locally invisible $`\mathbb Z/2`$ to $`\mathcal S_2`$ with rational labels still in the first summand. Keep $`\mathcal S_n`$ and give $`q`$ second component zero. The new labels have empty masks and the average halves. Alternatively adjoin a locally invisible $`\mathbb Z/n`$ upstairs as well, with the new projection onto $`\mathbb Z/2`$ given by reduction, equivalently multiplication by $`n/2`$ into the order-two subgroup. Now both copies of every label have identical masks, real measures and sign multiplicities, so the average stays unchanged despite the doubled index. This violates (1). Both replacements preserve the local images, even jointly. Thus (14) is index-only **after** the global witness property has been secured. Arbitrary groups with the same local images do not share that property.

## C. Numerical check of (10)

### Direction of the drift at sufficiently small $`s`$

**CONDITIONAL** on A(iii) with the prescribed regularization in A(iv). In rank one there is a secondary term with a definite sign. Write $`e_2=\#E(\mathbb Q)[2]`$, including $`O`$, $`A=d(\pi/2)^{r/2}/(2\sqrt{R_E})`$ and $`\mathscr R(s)`$ for the entire ratio on the left of (10). For $`r=1`$,
```math
\frac{\mathscr R(s)}{C_Ed^2/(bR_E)}
 =1-\frac{e_2+2^{-1/2}}{A}\sqrt s+O_E(s\log(2/s)).
```
In particular a sequence of values above the limit cannot continue to approach it from above all the way to zero in rank one. This prediction uses no identification of the limit with Sha.

**PROVED estimates for this refinement.** For the separated split unit baseline of A(iii) the residual Euler product is $`1+O_E(s)`$. Indeed the explicit formula in $`z,z'`$ has the same summable error on the complex disk $`|s|\le\epsilon=1/100`$, by the indicated expansion with $`|z|\le p^\epsilon,\ |z'|\le p^{-1+\epsilon}`$. Use Cauchy's estimate on a smaller disk. Finitely many exceptional places and the real integrals with the poles and norms removed have the same linear rate by holomorphy and the uniform Hölder bounds. For the moving exceptional primes one can sharpen the preceding divisor estimate to
```math
O_E\big(s(1+H_0)^{8s}\log(2+H_0)\big).
```
Indeed $`\sum_{p\le X}\log p/p=O(\log(2X))`$ by Chebyshev, and above $`X=1+H_0`$ use the total log divisor bound as before. In averaging the exponential of this error use $`|e^u-1|\le |u| e^{|u|}`$, absorbing the exponential by the earlier $`O_E(s\sqrt{1+H_0})`$ bound. Since
```math
\sup_{H\ge0}(1+H)^{8s}\log(2+H)e^{-sH/2}=O(\log(2/s)),
```
the relative error in the Gaussian sum is $`O_E(s\log(2/s))`$.

For completeness the triple residual product also has linear rate, as can be seen without differentiating a spectral expansion. At odd good primes put $`w=p^{2s}`$, and write a bracket power as $`1+\Delta_{ij}=w^{\ell_{ij}}`$ with $`\ell_{ij}`$ the depth of coincidence. Work throughout on $`|s|\le\epsilon`$. From the unit weights and the simple-root means,
```math
\langle W_1W_2\Delta_{12}\rangle
  =q(w-1)(1+z^2)+O(p^{-3/2+8\epsilon}).
```
Indeed the depth-one increment has mass $`\langle(P_1 W)^2\rangle/(p+1)`$ before multiplication by $`w-1`$, where $`P_j`$ denotes conditional expectation on depth-$`j`$ disks. The mean square here is $`1+z^2+O(p^{-1/2+2\epsilon})`$ by summing the two unit characters and at most four root disks. Depths $`j\ge2`$ cost $`O(\sum_{j\ge2}(j+1)p^{-j+4j\epsilon})`$, since $`\langle(P_j|W|)^2\rangle\ll(j+1)p^{2j\epsilon}`$. This bound follows by splitting valuations $`h<j`$, each with mass $`O(p^{-h})`$ and weight $`O(p^{h(1/2+\epsilon)})`$, and summing the geometric tail on a root ball before squaring.

Two or more increments require all three residues equal. The unit disks together contribute $`O(p^{-2+6\epsilon})`$. On a first-level root disk the conditional $`L^{3/2}`$ norm of $`W`$ is $`O(p^{1/3+2\epsilon})`$. Valuation one has bounded weight, and $`h\ge2`$ costs $`O(p^{1-h}p^{3h(1/2+\epsilon)/2})`$ in the $`3/2`$ moment. After removing the first digit, the product of distance factors has bounded $`L^3`$ norm by Hölder and $`18\epsilon<1`$. The root disks thus cost $`O(p^{-3}p^{1+6\epsilon}p^{6\epsilon})`$. Expanding the three brackets gives
```math
\tau_p=a^3\left[M^3+3M q(w-1)(1+z^2)\right]+O(p^{-3/2+12\epsilon})
       =E_p(s)^3+O(p^{-3/2+12\epsilon}),
```
using $`a=1-q(w-1)+O(p^{-2+4\epsilon})`$ and $`wz^2=1`$. The fixed-prime value of the ratio is one at zero. Uniform convergence and Cauchy's estimate prove the rate. The remaining analytic and gamma factors after removing the indicated poles or zeros have linear relative error as well.

Finally with the canonical height the single-direction sum with exponent $`-2sH(P)`$ is $`A s^{-r/2}-e_2/2+O_E(e^{-c/s})`$ by lattice Poisson summation. Subtracting the ordered diagonal at $`2s`$ from the square gives the relative correction $`-(e_2+2^{-r/2})s^{r/2}/A+O_E(s^r)`$. The bounded height replacement costs $`O_E(s)`$ relatively. For $`r=1`$ the correction dominates the error just proved. For $`r=2`$ this argument alone does not determine the sign of the drift.

### Finite-$`s`$ evaluation

**HEURISTIC numerical verdict.** I evaluated both ingredients at positive $`s`$, including the real and finite kernels. The data are consistent with the specified benchmark 1 on both curves. The samples for 37a1 cross 1 and then turn. Those for 389a1 move down toward 1. They give no evidence for a residual constant. Neither an infinite tail bound for these numbers nor a verification of $`\#\mathrm{Ш}=1`$ is claimed.

The columns are
```math
A_s=\frac{s^{2r}\sum^*\mathcal P_s}{(\pi/2)^r b d^2/(4C_E R_E)},\qquad
 B_s=\frac{s^r\mathcal I^{1/3}}{b/C_E},\qquad
 \mathscr R(s)=4(2/\pi)^r\frac{\sum^*\mathcal P_s}{(\mathcal I^{1/3})^2}.
```
All three columns use unrounded positive-$`s`$ values. $`C_E`$ and the regulator enter the normalization of the first two columns. The last uses the raw pair and ambient results. Digits shown allow comparison of runs, without certifying the last digits.

| Curve | $`s`$ | $`A_s`$ | $`B_s`$ | (10) at $`s`$ |
|---|---:|---:|---:|---:|
| 37a1 | $`1/32`$ | 0.616367 | 0.733938 | 1.144249 |
| 37a1 | $`1/50`$ | 0.719907 | 0.818192 | 1.075391 |
| 37a1 | $`1/80`$ | 0.802026 | 0.881170 | 1.032927 |
| 37a1 | $`1/200`$ | 0.900695 | 0.950273 | 0.997426 |
| 37a1 | $`1/500`$ | 0.949298 | 0.979738 | 0.988969 |
| 37a1 | $`1/2000`$ | 0.980291 | 0.994887 | 0.990392 |
| 389a1 | $`1/32`$ | 0.688511 | 0.745438 | 1.239049 |
| 389a1 | $`1/50`$ | 0.785450 | 0.825788 | 1.151811 |
| 389a1 | $`1/80`$ | 0.858824 | 0.885994 | 1.094063 |

**HEURISTIC interpretation.** For 37a1 the coefficient of $`\sqrt s`$ above evaluates to $`-0.615871`$. At $`1/2000`$ this gives a leading displacement of $`-0.01377`$, against an observed $`-0.00961`$. The values at $`1/32`$ through $`1/80`$ are on the opposite side of the limit. No monotonicity assumption is safe here.

**CONDITIONAL evaluation method.** I used the split support proved under A(iii) before truncating anything. In particular the computation never sums the finite prime test over all rational directions. I used primitive integer columns $`u_i`$ for the resulting nonbranch abscissas, $`h_i=\log\|u_i\|_2`$, and $`\theta_i`$ with unit representative $`(\sin\theta_i,\cos\theta_i)`$ up to sign. Put $`D_p=c_p^*L_p(u_i,u_j)/E_p(s)`$, and $`M_{ij}=sL_\infty`$ for the two **unit** columns. The evaluation formula was
```math
S_s=\frac{\mathcal E(s)}{4\zeta(2)^2s^2}\sum_{i\ne j}
            e^{-2s(h_i+h_j)}M_{ij}\prod_p D_p(i,j).
```
I used A(iv) for $`\mathcal I^{1/3}`$, with $`\tau_p`$ computed by integration. In particular the shared reference product uses PARI's $`L(E,1+s)`$ at the actual argument, never $`C_Es^r`$. The regularization is essential to interpreting the ambient number.

**PROVED integration rules.** At a prime, condition on residue disks down the projective tree. The top has $`p+1`$ equal children, subsequent nodes have $`p`$. Let $`w=p^{2s}`$. On an ordinary constant disk with value $`W=c`$ the internal single, pair and triangle moments, before the bracket constants $`a`$, are $`c,c^2 t_2,c^3 t_3`$ with
```math
t_2=\frac{1-1/p}{1-w/p},\qquad
 t_3=\frac{p(p-1)(p-2)+3wp(p-1)t_2}{p^3-pw^3}.
```
These follow by distinguishing three different children, two equal, or all equal. On a general disk average over child assignments, multiplying by $`w`$ for every internal edge whose ends are in the same child and using the corresponding child moments on each group of equal child indices. This gives the triangle trace after multiplication by $`a^3`$ at the top. For the pair with two fixed endpoints use depths $`j_i,j_j`$ of the integration variable from the endpoints, and $`\ell=v_p([u_i,u_j])`$. The integrand multiplier is exactly
```math
w^{j_i+j_j}=1+\sum_{h=1}^{\ell}(w^{2h}-w^{2h-2}){\bf1}_{j_i\ge h}
 +w^\ell\sum_{h>\ell}(w^h-w^{h-1})({\bf1}_{j_i\ge h}+{\bf1}_{j_j\ge h}).
```
Thus only single-disk means are needed. Once the disk weight is constant the tail is geometric. This gives all pairs by lookup in the exit depths from the root disks and the mutual depth.

For both models $`y^2+y=x^3+A x^2+B x`$, the odd simple-root disks use A(iii) and scaling by $`R^{-k}`$ on valuation $`2k`$ or $`2k+1`$. The conductor prime has discriminant valuation one, hence no lift of the double residue root modulo $`p^2`$ and weight $`\beta`$ there. Indeed such a lift would force the discriminant valuation to be at least two by translation to the double root. At 2 the affine values are $`1\bmod8`$ since $`x^3+A x^2+B x`$ is even on both models. In the infinity chart $`F(1,t)=4(t+At^2+Bt^3+t^4/4)`$, and the parenthesis is an isometry on $`2\mathbb Z_2`$ by taking differences. For $`v_2(t)=2k+1`$ use $`\beta R^{-k}`$. For $`v_2(t)=2k`$, the unit part of the parenthesis in classes $`1,5\bmod8`$ gives $`R^{-k-1}(1\pm z)/(1\pm z')`$, respectively. Classes $`3,7`$ give $`\beta R^{-k}`$. These are the split, unramified and ramified discriminant cases of the local gamma factor.

At infinity use the Fourier coefficients of $`|\sin\theta|^{-2s}`$ on angles modulo $`\pi`$. The beta integral and integration by parts give
```math
c_0=\frac{\Gamma(1/2-s)}{\sqrt\pi\,\Gamma(1-s)},\qquad
 c_{\pm n}=c_{n-1}\frac{n-1+s}{n-s}\quad(n\ge1).
```
With $`m_j=\int e^{2ij\theta}sU_\infty(F,s)\,d\theta`$, $`T_{nl}=m_{n-l}`$, $`V_{ni}=c_n e^{2in\theta_i}`$, replacing the distance factors by their Fourier polynomials of degree $`K`$ gives $`M=V^*TV`$ and $`s^3 I_\infty=\operatorname{tr}[(\operatorname{diag}(c)T)^3]`$ for those polynomials. These are finite matrix identities by multiplication. The integration over a full projective circle uses no division by $`\pi`$ in $`m_j`$.

**HEURISTIC implementation and sensitivity.** I used [`numerics/gens.txt`](../numerics/gens.txt) and [`numerics/curves.json`](../numerics/curves.json) for the bases and benchmarks. They give $`(0,0)`$ for 37a1 and $`(0,0),(1,0)`$ for 389a1. PARI computed the rational columns exactly. The first three $`s`$'s for each curve used canonical height $`\le420`$ (90 and 1689 directions), residual primes $`\le5003`$, and $`K=512`$. The additional rank-one rows used height $`\le12000`$ (484 directions), primes $`\le997`$, and $`K=96`$. The root recursion stopped at the largest sampled root depth plus $`10+\lfloor56/\log p\rfloor`$, with zero mass beyond it. I used double precision for the moment sums, Gauss–Jacobi quadrature with exponents $`s-1/2`$ and $`4K+60`$ nodes per interval between consecutive real roots including infinity. The two real masses at zero agree with 5.98691729246 and 4.98042512171. At $`s=1/32`$ and abscissas 0 and 1, separate quadrature split at both endpoints and every branch gave 6.162558 and 5.138667 for $`M_{ij}`$, versus 6.162612 and 5.138657 at $`K=512`$. As another check, sampling residue representatives for the same pair, omitting singular representatives, gave $`V_2=1.109768`$ at depth 18 versus 1.109819 by recursion for both curves. At 3, depth 11 gave 1.293371 and 1.125955 versus 1.293920 and 1.126975.

Maximum absolute changes in the three columns when reducing just one cutoff were as follows.

| Range | Reduced cutoff | $`A_s`$ | $`B_s`$ | $`\mathscr R(s)`$ |
|---|---|---:|---:|---:|
| First three scales, both curves | primes 997 | 0.000338 | 0.000173 | 0.000089 |
| Same | $`K=128`$ | 0.000140 | 0.000055 | 0.000091 |
| Same | height 300 | 0.000892 | 0 | 0.001136 |
| Additional rank-one scales | primes 397 | 0.000057 | 0.000040 | 0.000020 |
| Same | $`K=48`$ | 0.000045 | 0.000021 | 0.000007 |
| Same | height 8000 | 0.000125 | 0 | 0.000126 |

**UNVERIFIED.** The cutoff differences are rounded upward and measure sensitivity only. No rigorous numerical error bars or higher-rank Sha calculation follow. The remaining comparison is an independent evaluation of (10) as a global arithmetic count. The label average in (14) by itself cannot supply it.
