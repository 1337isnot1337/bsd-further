# Independent constant checks for the two counting methods

The references below are [`ideal-mean.md`](ideal-mean.md) and [`saturated.md`](saturated.md). No strong BSD identity in higher rank is assumed or established.

## A. Section algebras and the two limiting operations

**PASS — PROVED by exhaustive finite calculation for the requested coefficients.** All 16 in-hypothesis cases agree exactly for $`j=0,1,2`$. Both controls with $`p=m=3`$ agree too. The latter are outside the hypothesis of (1). **PASS — CONDITIONAL for the two global normalizations** on the input counting, order-zeta and continuation statements listed below.

### Enumeration independent of the deformation argument

**PROVED.** Use $`E:y^2=x^3+Ax+B`$, with the indicated pairs in the table, and the bundle $`\mathcal O(mO)`$. All reductions used are smooth. I counted the affine solutions over the residue field and added the origin to compute $`n_p`$. I looped over the actual projective coefficient vectors modulo $`p^2`$ by fixing the first unit to 1, with earlier coordinates in $`p\mathbb Z/p^2`$ and later coordinates arbitrary. Each represents exactly $`p(p-1)`$ primitive sections. For $`m=2,3,4`$ the bases are the first $`m`$ of $`1,x,y,x^2`$. This includes zeros at infinity and multiple zeros.

Here are reproducible details of the ring and submodule calculation. Write $`V_i=H^0(E,\mathcal O(iO))`$, using the pole-order basis $`0,2,3,\ldots,i`$ with monomials $`x^j,x^jy`$. For a section $`f`$ take
```math
U=V_{m+1}/\langle f\rangle,\qquad W=V_{2m+2}/fV_{m+2}.
```
These are the sections of the restrictions to its zero scheme of a line bundle and its square, by vanishing of $`H^1`$ in the two positive residual degrees. Both have rank $`m`$. Form products $`U\times U\to W`$ by replacing $`y^2`$ by $`x^3+Ax+B`$ and eliminating the indicated relations by unit pivots. Choose $`h\in U`$ by trying projective residue vectors until multiplication $`M_h:U\to W`$ is invertible. Such a generator exists on the finite semilocal scheme. Then $`M_h^{-1}M_i`$, for multiplication $`M_i`$ by each basis vector of $`U`$, are the regular multiplication operators in a trivialization. This works without factoring any divisor.

The unit ideal contributes 1. Every index-$`p^j`$ ideal contains $`p^j`$ times the algebra. For index $`p`$ enumerate every projective row over $`\mathbb F_p`$. For index $`p^2`$ enumerate both quotient types.

* For the elementary quotient enumerate two-row reduced echelon matrices over $`\mathbb F_p`$, each with increasing pivot columns and identity pivot submatrix. Count the kernel if right multiplication of either row by every operator stays in the row span.
* For the cyclic quotient enumerate primitive projective rows modulo $`p^2`$. Reject an unstable reduction first, then test every lift of every surviving row against the operators modulo $`p^2`$. Row-span membership is equality after reconstruction from the pivot coordinate.

The tests are necessary and sufficient by freeness of the chosen quotients over their respective coefficient rings. Operators for tests killed by $`p`$ may be reused on all lifts. No ideal count or lifting probability from (1) or (2) was used.

There were 323,126 projective sections modulo $`p^2`$. A second pass enumerated all 127,583,894 projective coefficient vectors at exponents $`a=8,4,3`$ for $`m=2,3,4`$, respectively, using the exact counts cached at their reductions modulo $`p^2`$. Each of the four integer totals below scaled by $`p^{(a-2)(m-1)}`$ in every row. Multiplying all totals by $`\varphi(p^a)`$ gives the counts without quotienting by units. Higher precision cannot affect these coefficients.

For the comparison only, put $`b_0=1,\ b_j=n_p(p^j-1)/(p-1)`$ for $`j>0`$. Multiplication of the three relevant factors on the proposed right hand side gives
```math
[z^0,z^1,z^2]\quad 1,\qquad \frac{n_p b_{m-1}}{b_m},\qquad
 \frac{n_p b_{m-1}+b_2 b_{m-2}}{b_m}.
```
In the table $`N`$ counts sections modulo units, $`I`$ the total index-$`p`$ count, $`E_2,C_2`$ the elementary and cyclic index-$`p^2`$ counts, and the last columns are the observed means $`I/N,(E_2+C_2)/N`$. All comparisons used integers or reduced fractions.

| $`p`$ | $`A,B`$ | $`a_p`$ | $`m`$ | $`N`$ | $`I`$ | $`E_2`$ | $`C_2`$ | mean 1 | mean 2 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|3|-1,0|0|2|12|12|12|12|1|2|
|3|-1,0|0|3|117|144|144|144|16/13|32/13|
|3|-1,0|0|4|1080|1404|1728|1404|13/10|29/10|
|3|-1,1|-3|2|12|21|12|21|7/4|11/4|
|3|-1,1|-3|3|117|252|252|252|28/13|56/13|
|3|-1,1|-3|4|1080|2457|3024|2457|91/40|203/40|
|5|-1,0|-2|2|30|40|30|40|4/3|7/3|
|5|-1,0|-2|3|775|1200|1200|1200|48/31|96/31|
|5|-1,0|-2|4|19500|31000|36000|31000|62/39|134/39|
|5|1,1|-3|2|30|45|30|45|3/2|5/2|
|5|1,1|-3|3|775|1350|1350|1350|54/31|108/31|
|5|1,1|-3|4|19500|34875|40500|34875|93/52|201/52|
|7|-1,0|0|2|56|56|56|56|1|2|
|7|-1,0|0|3|2793|3136|3136|3136|64/57|128/57|
|7|-1,0|0|4|137200|156408|175616|156408|57/50|121/50|
|7|-1,1|-4|2|56|84|56|84|3/2|5/2|
|7|-1,1|-4|3|2793|4704|4704|4704|32/19|64/19|
|7|-1,1|-4|4|137200|234612|263424|234612|171/100|363/100|

**PROVED independently for $`j\le2`$ for every $`m\ge2`$, without requiring $`p\nmid m`$.** An index-$`p`$ quotient corresponds to a rational residue point in the divisor. A cyclic index-$`p^2`$ quotient is canonically $`\mathbb Z/p^2`$ as a unital algebra, since its unit has additive order $`p^2`$. It corresponds to a point of the divisor modulo $`p^2`$. Each of the $`n_p`$ residue points has $`p`$ lifts on the smooth curve. Evaluation at a fixed point is onto since the bundle has degree at least two. With $`s_i=(p^i-1)/(p-1)`$, the probability of vanishing at a residue point is $`s_{m-1}/s_m`$, and vanishing at a specified lift costs another $`1/p`$. Thus both means are $`n_p s_{m-1}/s_m`$. An elementary quotient corresponds to a length-two subscheme contained in the special divisor. On a smooth curve these are effective degree-two divisors. There are $`n_p s_2=b_2`$ by counting degree-two classes and their linear systems. For $`m>2`$ the probability of containment of a fixed one is $`s_{m-2}/s_m`$ by Riemann–Roch. For $`m=2`$ the only such subscheme is the entire special divisor. This yields $`b_2 b_{m-2}/b_m`$ in either case, as required. **UNVERIFIED** here for higher coefficients outside the coprimality hypothesis.

### Constant accounting

**CONDITIONAL.** I use the local-mean and analytic factorization statements (1), (3), (4) in [`ideal-mean.md`](ideal-mean.md), the divisor measure in [`divisor-count.md`](divisor-count.md) (1), (5)–(7), the order specialization in [`order-ideals.md`](order-ideals.md) (4), and the height asymptotic in the ideal-mean note §4. This checks their combination, without presuming the two limiting operations commute.

* At infinity the radial integral $`2/m`$ and identification of the two signs give $`1/m`$. The split ordering divides by $`m!`$ at **each** imposed place including infinity. The minimal real differential contributes the full period $`\Omega`$, with both components if present. At finite imposed places a unit scalar has measure $`1-1/p`$. Removing their primitive-density factors from $`1/\zeta(m)`$ gives precisely $`k_{m,S}`$. With $`b=\Omega\prod c_p`$, the remaining factor is $`V_S^{m-1}`$ where $`V_S=b\prod_{p\in S}L_p(E,1)^{-1}`$.
* At an unforced prime, evaluating the extracted local factors of (4) at $`z=1`$ gives $`(n_p/p)^{m-1}(1-1/p)`$ since $`T_m(1)=0`$ and $`\sum e_j=-1`$. The ratio to this of the true local value is $`(1-p^{-m})^{-1}`$. At an imposed prime the split factor and the missing $`\zeta(js)`$ factors give $`m!`$, the missing inverse elliptic factors restore $`L_p(E,1)^{m-1}`$, and the $`\zeta(1+js)`$ corrections give $`(1-p^{-1})^{-1}`$. Thus the total finite correction is
```math
\zeta(m)\prod_{p\in S}\frac{(1-p^{-m})m!\,L_p(E,1)^{m-1}}{1-p^{-1}}.
```
Multiplication by $`k_{m,S}V_S^{m-1}`$ leaves $`b^{m-1}/(m\,m!)`$.
* The $`m-1`$ uncompleted zeta values supply $`(-1/2)^{m-1}`$. The shifted zeta factors contribute $`s J_m`$ with $`J_m=\prod j^{-e_j}`$. The elliptic factors contribute $`s^{-r(m-1)} C_E^{-(m-1)}((m-1)!)^{-r}`$, using positive integer shifts. Hence (7) has the indicated coefficient, with **$`(b/C_E)^{m-1}`$** before removing $`b`$.
* Specializing first, the order index cancels one power of the discriminant height. Complete splitting forces the trivial torsor. With $`P_m=-\sum_{i<m}P_i`$, the independent free-point variables have quadratic matrix $`(m/2)(I+\mathbf1\mathbf1^\top)\otimes G`$, where $`G`$ has determinant $`R_E`$. The scalar block determinant before scaling is $`m`$. Gaussian integration thus gives $`m^{-r/2}(2\pi/m)^{r(m-1)/2}R_E^{-(m-1)/2}`$. The dependent last torsion coordinate is fixed. Multiply by $`d^{m-1}`$, divide by $`m!`$ once, and retain $`(-1/2)^{m-1}`$. This verifies (9). For $`m=2`$ the two coefficients become $`-b/(4C_E)`$ and $`-(\pi/2)^{r/2}d/(4\sqrt{R_E})`$.
* After the roots and squaring in (10) the quotient of the component sums is $`h_m bR_E/(d^2 C_E)`$, $`h_m=\#\mathrm{Ш}[m]`$. This matches the exponential of saturated (14) with $`k=m`$ in the **torsor index**, independent of the saturated embedding degree. Neither $`e^\gamma`$ nor $`\sqrt2`$ belongs in the Laurent coefficients. They enter the finite-cutoff normalization checked below.

## B. Saturated counts, local masses and the Laplace transform

**PASS — PROVED** for the local constants, the finite table and the §5 exponent arithmetic. **PASS — CONDITIONAL** for (12)–(14) on the stated short-radius, allocation, prime-product and rank inputs. No factor discrepancy. The local constants are eventual at additive primes. At small exponents the exact valuation correction can differ from its limiting value.

### Local densities and §5

**PROVED.** Use the projective rank-one criterion (3) of [`saturated.md`](saturated.md). Its algebraic content is that a primitive flattening with minors zero over a local ring has a unit pivot, hence is a pure tensor by symmetry. Surjectivity of the section products and generation of the ideal sheaf by cubic relations then give the embedded curve. These hypotheses follow on the integral cubic by the degree bound $`l\ge4`$, as in §2 of that note. An embedded point over $`\mathbb Z/p^e`$ has $`\varphi(p^e)`$ primitive representatives. With $`B_e=\#\mathcal W(\mathbb Z/p^e)/p^e`$, division by $`p^{me}`$ gives
```math
D_{\ge e}=(1-p^{-1})p^{-(m-2)e}B_e,\qquad
 D_{=e}=(1-p^{-1})p^{-(m-2)e}\big(B_e-p^{-(m-2)}B_{e+1}\big).
```
These are densities among all vectors. Smooth lifting gives $`B_e=n_p/p`$ at every good prime. In general the limiting value is exactly $`c_p n_p/p`$. To see the eventual equality, cover the compact zero set in primitive normalized plane charts by finitely many disjoint open boxes with coordinates $`(z,F)`$, one free coordinate and the equation. The nonzero partial derivative used in this change has constant absolute value on each box after refinement. The compact complement has bounded equation valuation. For large $`e`$ the tube $`F\equiv0\bmod p^e`$ in each box therefore has area $`p^{-e}\int |dz/F_{\mathrm{other}}|_p`$. For a cubic the chart change preserves this residue differential up to sign, so summing gives the minimal invariant measure. The smooth disks of the identity subgroup each have mass $`1/p`$, and there are $`c_p`$ translates. Thus at additive primes $`a_p=0,\ n_p=p`$, and **the factor in (13) is $`c_p`$**. This requires the minimal model and includes lifts of singular residue points.

**PROVED by an independent finite count.** For $`y^2=x^3-25x`$, I made a histogram of squares modulo $`q=p^e`$ by iterating $`0\le y<q`$, and summed the bin at $`x^3-25x\bmod q`$ over every $`x`$. Points over infinity were counted on the chart $`Y=1`$ by solving $`v=u^3-25uv^2`$ for each $`u\in p\mathbb Z/q`$. This contraction gives $`q/p`$ points. The following includes the entire table in §7 plus larger exponents.

| $`p`$ | $`\#\mathcal W(\mathbb Z/p^e)`$ in increasing exponent order |
|---:|---|
|2|3, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072|
|3|4, 12, 36, 108, 324, 972, 2916, 8748|
|5|6, 50, 250, 2500, 12500, 62500, 312500, 1562500|
|7|8, 56, 392, 2744, 19208, 134456|

A second independent enumeration checked all 168 minors of the $`4\times8`$ matrix, lifting primitive solutions one digit at a time from the full initial residue space. In pole orders $`0,2,3,\ldots`$, row $`i`$, column $`j`$ uses $`z_{i+j}`$ unless both orders are odd, when it uses $`z_{i+j}-25z_{i+j-4}`$. Primitive cone counts at 2 for $`e=1,\ldots,5`$ were $`3,16,64,256,1024`$. At 3 for $`e=1,2`$ they were $`8,72`$. Dividing by $`\varphi(p^e)`$ recovers the indicated projective counts.

**PROVED also for every higher exponent on this example.** The discriminant is $`10^6`$, whose valuations 6 at 2 and 5 imply minimality there. Both reductions are cuspidal. Smooth points account for $`p^e`$ solutions at each additive prime.

* At 2 the singular point has odd $`x`$ and even $`y`$. At $`e=2`$ it contributes four solutions. For $`e\ge3`$, $`4\mid y`$ since $`8\mid x(x-5)(x+5)`$. Write $`x=\pm5+4u`$ according to the class modulo four. Then $`(x^3-25x)/8=25u\pm30u^2+8u^3`$ is a permutation modulo every power of two by simple lifting. Each admissible $`y`$ gives two lifts of $`u`$ per sign, hence $`2^e`$ additional points.
* At 5 the singular branch has $`x=5u,y=5v`$. At exponents two and three it contributes $`25,125`$ points. For $`e\ge4`$ put $`v=5w`$, so $`u^3-u=5w^2\bmod 5^{e-3}`$. The three simple roots modulo 5 each lift uniquely to that precision. Each $`w\bmod 5^{e-2}`$ therefore gives $`3\cdot 5^2`$ choices of $`u\bmod5^{e-1}`$. This adds $`3\cdot5^e`$ points.

It follows that $`B_e=2`$ from $`e=2`$ at 2 and $`B_e=4`$ from $`e=4`$ at 5. Thus $`c_2=2,c_5=4`$. At 5 and exponent three the removal of excess valuation is by $`1-2\cdot5^{-(m-2)}`$ relative to the base condition. This finite difference is compatible with the eventual statement.

**PROVED normalization.** For large $`t`$ every fixed bad prime has stabilized. The exact-density product at primes in $`M`$ is
```math
M^{-(m-2)}\prod_{p\le X}(1-p^{-1})(1-p^{-(m-2)})\,c_p n_p/p .
```
The reciprocal product of the first two factors in (13) is therefore necessary. There is no extra $`1/\zeta(m)`$, since primitivity is already imposed at these primes and any common vector factor outside $`M`$ would divide the minors. For $`p>X`$ the exceptional cone has size $`1+(p-1)n_p=O(p^2)`$ modulo $`p`$ at good reduction. The convergent density tail is $`1+o(1)`$, with the uniform sieve needed for actual ball counts.

**PROVED check of the sieve estimates in §5.** At an exponent-one good prime, summing over unit scalars gives $`p`$ times the hyperplane section count minus $`n_p`$. This is $`O_m(p)`$ unless every frequency coordinate is divisible by $`p`$, in which case it is $`O(p^2)`$. The prime powers with exponent at least two have combined log size $`O(\sqrt X\log X)`$ by the trivial prime count. The fixed exceptions and an extra raised prime of $`M`$ also cost $`M^{o(1)}`$. The transform is thus bounded by $`q M^{o(1)}\gcd(q,h_1,\ldots,h_m)`$ in the cases of (10). For the optional single arbitrary prime near $`X`$ one may pay a further $`O(X^m)`$, absorbed there. In Poisson summation the nonzero frequencies divisible by $`d`$ contribute a weight sum $`O((q/(dY))^m)`$ by rapid decay. Summing with weight $`d`$ over $`d\mid q`$ cancels the prefactor $`(Y/q)^m`$ up to a constant since $`m>2`$. The resulting $`O_f(qM^{o(1)})`$ per modulus is consistent with (10).

A nonzero $`l`$-minor polynomial exists by taking $`l`$ point evaluations independent in $`B`$, also independent in $`C`$ by degree. Its zero locus costs relative $`O(1/X)`$ in the main term at an auxiliary prime in $`(X,2X]`$, plus the error (10). For a nonvanishing minor an extra prime implies divisibility by $`(Mp)^{l-1}`$ by one pivot or by the all-zero reduction there. Thus only $`p\ll_f Y^{l/(l-1)}/M`$ can occur. The summed relative Poisson error is bounded by
```math
M^{m-3+o(1)}Y^{\,2l/(l-1)-m}.
```
At $`Y=M^{1-\delta}`$ its exponent is $`-(l-3)/(l-1)+\delta(m-2l/(l-1))+o(1)`$, negative precisely in the stated open range. This also gives $`2-m\delta>1`$, allowing the $`M^{1+o(1)}`$ cost of the excess tests inside $`M`$. Fixed-prime inclusion-exclusion and the two convergent tails $`\sum_{p>Z}p^{2-m}`$, $`\sum_{p>X}p^{2-m}`$ complete the squeeze after sending $`Z`$ to infinity. The Euclidean unit ball has volume $`v_m`$, division by two identifies the signs, and summation over the $`h_k`$ components gives (2). This does not extend the range of (7).

### Short-radius and transform constants

**CONDITIONAL on the short-radius classification and allocation bounds** in §§3–4 of [`saturated.md`](saturated.md) and (2) in [`allocations.md`](allocations.md). Put $`s_m=\sqrt{m(m-4)}`$, $`x=2w`$. The pair form is
```math
q=\tfrac m2(H(P)+H(Q))-H(P-Q).
```
In orthonormal height coordinates the block per free direction has diagonal $`m/2-1`$, off-diagonal 1, determinant $`s_m^2/4`$. The volume of the $`2r`$-ball is $`\pi^r/r!`$. The pair lattice has covolume $`R_E`$, the two torsion choices contribute $`d^2`$, and unordered distinct pairs divide by two. The diagonal has smaller dimension because $`r>0`$. Thus the pair count to level $`x`$ has leading coefficient
```math
A=\frac{d^2}{2R_E}\frac{\pi^r}{r!}\left(\frac2{s_m}\right)^r
```
times $`x^r`$. The allocation statistic is the full log ratio, with admissible interval of length $`2(x-q)_+`$ to leading order. The two relative signs multiply by another 2, as the global sign was already quotiented out. Hence the normalizer $`\sqrt{2\pi Xt}/(4\cdot 2^J)`$ in $`D_t`$ leaves the sum of $`(x-q)_+`$, asymptotic to $`A x^{r+1}/(r+1)`$. This produces exactly the stated $`\pi^r/(r+1)!`$ and $`(2/s_m)^r`$.

Now $`z=\lambda_\alpha x`$ moves the upper cutoff to
$`2\pi t^{3/4-\alpha}/(s_m e^\gamma)\to\infty`$.
For fixed positive $`z`$, $`x\to\infty`$ and $`x=o(t)`$. After multiplying by $`\lambda_\alpha^r`$, the transformed integrand is bounded by a fixed constant times $`e^{-z}(1+z)^{r+1}`$ by the uniform polynomial bound on $`D_t`$. Therefore
```math
W_\alpha\sim 2\frac{A}{r+1}\Gamma(r+2)\lambda_\alpha^{-r}
 =\frac{d^2}{R_E}\left(\frac{2\pi}{s_m\lambda_\alpha}\right)^r
 =\frac{d^2}{R_E}(e^\gamma t^\alpha)^r .
```
This explains the leading 2 and the square of the Laplace rate. In $`W_{2/3}^2/W_{1/3}`$, the exponent of $`t`$ becomes $`r(2\cdot2/3-1/3)=r`$ while the common leading constant occurs once. Any $`0<a<b<3/4`$ with $`2b-a=1`$ would have the same property.

**PROVED truncation check on the leading polynomial only.** If $`D_t`$ is replaced by this monomial everywhere, the exact fraction of the infinite Laplace integral retained is $`1-e^{-z_*}\sum_{j=0}^{r+1}z_*^j/j!`$, $`z_*=\lambda_\alpha t^{3/4}`$. At $`m=12,r=1,t=2^{16}`$, it is about 0.9999999999999 for $`\alpha=1/3`$ and 0.0640591 for $`\alpha=2/3`$. The latter cutoff grows only as $`t^{1/12}`$. This illustrates why the small moduli below do not test the asymptotic regime of (12).

**CONDITIONAL check of (14).** Use the smoothed whole-prime-product formula of §2 of [`twists.md`](twists.md) and analytic rank equality, with the uncompleted convention. Under the supplied December elliptic RH Theorem 1.1 and rank Theorem 1.1 and the local symmetric-square analytic input used there, the smoothed log product of $`L_p(E,1)`$ is the average of $`\log C_E-r(\log t+\gamma)-\tfrac12\log2`$ up to $`o(1)`$. In (13) the product is inverted, since $`n_p/p=L_p(E,1)^{-1}`$ also at bad primes. Therefore division by $`W`$ removes $`r(\log t+\gamma)`$, and division by $`\sqrt2`$ removes the **positive** half-log-two. What remains is $`\log(h_k bR_E/(d^2 C_E))`$, in agreement with A. This manipulation concerns the smoothed logarithm only.

## C. Full radius scan on 37a1

**PASS — PROVED finite counts. FAIL for monotonicity**, already at $`M=6`$. The exact ratio at $`Y^2=10`$ is twice the left limit, and the ratio decreases strictly on $`6<Y^2<10`$. There is no monotonicity claim in the source note itself.

**PROVED setup.** Use $`E:y^2+y=x^3-x`$, $`k=1`$, so $`h_k=1`$, with $`l=4,\ m=12`$, the smallest allowed. Its discriminant is 37, so the only bad fiber is $`I_1`$ with component number one. Use the integral pole-order bases $`1,x,y,x^2,xy,\ldots,x^6`$ truncated in each degree. This basis matters to the Euclidean norm. Write $`n=Y^2`$ and define the extrapolated large-radius prediction and its ratio by
```math
F_X=\prod_{p\le X}(1-1/p)(1-p^{-10})\,n_p/p,\qquad
 V_M(n)=\frac{\pi^6 F_X n^6}{1440 M^{10}},\qquad
 \mathcal R_M(n)=\frac{N_t(\sqrt n)}{V_M(n)}.
```
Here $`X=2,3,4,5,7,8,9`$, $`t=\log X`$, and all primes involved are good. The point counts at $`2,3,5,7`$ are $`5,7,8,9`$, respectively. This is the formula of (2) evaluated outside its proved large-radius range. For $`m=12,l=4`$, (7) requires $`\delta<1/28`$, whereas even the upper radius of this scan has $`\delta=1/12`$.

**CONDITIONAL units.** For the rank-one control, the factor $`h\Omega_E\prod c_p R_E/(d^2 C_E)`$ is 1 under the supplied Sha finiteness Theorem 1.1 and October low-rank exact formula Theorem 1.1, using Kummer exactness and algebraic rank one. The numerical rank, period, height and coefficient checks are in [`numerics/curves.json`](../numerics/curves.json). The integer counts below require neither hypothesis. With these units, no rescaling of the displayed ratios is needed.

### Exhaustive algorithm

**PROVED.** The entries of the matrix for pole orders $`i,j`$ are $`z_{i+j}`$, except for two odd indices when they are
$`z_{i+j}-z_{i+j-4}-z_{i+j-3}`$.
The latter two terms encode $`-x-y`$. At each $`q=p^e\Vert M`$ enumerate every affine solution and evaluate the monomials. Also enumerate the chart $`[u:1:v]`$ with $`p\mid u,v`$ and $`v+v^2=u^3-uv^2`$. Put $`w=1+v+uv`$, a unit. The evaluation in pole order $`i`$ on this chart is $`u^{12-i}w^{\lfloor i/2\rfloor}`$ since $`u^3=vw`$, using the trivialization at infinity. Take every unit multiple and combine prime powers by CRT. This supplies all primitive-at-$`M`$ residues by (3). Each local list was checked for duplicates and for divisibility of all minors.

For each CRT residue choose the nearest lift of each coordinate, resolving the half-modulus tie toward the positive value. Any norm below $`M`$ allows at most the nearest lift and the other lift one modulus away in the opposite direction. Toggling a nonzero coordinate $`a`$ adds $`M(M-2|a|)`$ to the squared norm, so the recursion over subsets prunes once the radius is exceeded. Use the exact integer cap $`\lfloor M^{11/6}\rfloor`$, checked by sixth powers. Require content one and gcd of all minors **equal** to $`M`$ over the integers. Divide each histogram bin by two after checking evenness. A second run evaluating all 168 minors without early stopping reproduced every bin. The total CRT residues, integer lifts inside the ball before the final arithmetic tests, and final counts up to sign were

| $`M`$ | cap | CRT residues | lifts | $`N_t(M^{11/12})`$ |
|---:|---:|---:|---:|---:|
|2|3|5|8|1|
|6|26|70|66|17|
|12|95|280|178|50|
|60|1819|8960|2180|659|
|420|64460|483840|32994|10299|
|840|229709|1935360|75654|24460|
|2520|1721476|17418240|273508|91923|

### Every interval at the smallest moduli

**PROVED finite results.** For $`M=2`$ the count is exactly 1 throughout $`2\le n\le2^{11/6}`$. The ratio falls from 19.1910 to 0.599719. For $`M=6`$, the smallest modulus with interior jumps, $`F_X=88092235/45349632`$. This table together with the $`n^{-6}`$ law between jumps gives the **entire** ratio as a function of real radius. At each row with left endpoint $`n_0`$, use the tabulated ratio times $`(n_0/n)^6`$ up to the next row. Decimals are rounded.

| Interval for $`n=Y^2`$ | $`N_t(Y)`$ | $`\mathcal R_6(n_0)`$ |
|---|---:|---:|
|$`[6,10)`$|1|999.320|
|$`[10,13)`$|2|93.2485|
|$`[13,17)`$|6|57.9566|
|$`[17,22)`$|8|15.4528|
|$`[22,25)`$|12|4.93466|
|$`[25,26)`$|16|3.05557|
|$`[26,6^{11/6}]`$|17|2.56579|

The ratio at the last endpoint is 2.18473. Even looking only at integer squared radii, the values at $`n=6,9,10`$ are $`999.320,87.7318,93.2485`$. Even if one samples **only arrival radii**, at $`M=12`$ there is an increase from $`40/V_{12}(87)=4.40409`$ to $`46/V_{12}(89)=4.41906`$, since $`46\cdot87^6>40\cdot89^6`$.

### Larger moduli across the interval

**PROVED finite results.** Each entry gives count and rounded ratio separated by a slash. Columns use $`Y=M^\beta`$, so the numerator uses the integer floor of $`M^{2\beta}`$ while the continuous denominator uses $`M^{2\beta}`$ itself. The grid is a summary of the exhaustively scanned intervals and can hide upward jumps.

| $`M`$ | $`\beta=1/2`$ | $`7/12`$ | $`2/3`$ | $`3/4`$ | $`5/6`$ | $`11/12`$ |
|---:|---:|---:|---:|---:|---:|---:|
|2|1 / 19.191|1 / 9.5955|1 / 4.7978|1 / 2.3989|1 / 1.1994|1 / 0.59972|
|6|1 / 999.32|1 / 166.55|2 / 55.518|6 / 27.759|8 / 6.1686|17 / 2.1847|
|12|1 / 15989|2 / 2664.9|6 / 666.21|12 / 111.04|23 / 17.735|50 / 3.2128|
|60|0 / 0|1 / 130120|17 / 36867|72 / 2602.4|139 / 83.735|659 / 6.6164|
|420|2 / 3.402e10|13 / 5.265e8|86 / 8.293e6|236 / 54182|1070 / 584.89|10299 / 13.404|
|840|2 / 5.443e11|19 / 6.156e9|117 / 4.513e7|328 / 150607|1669 / 912.32|24460 / 15.917|
|2520|2 / 4.409e13|30 / 2.624e11|160 / 5.554e8|383 / 527583|3790 / 2071.7|91923 / 19.940|

**PROVED fixed-modulus short limit.** The right limit at the short radius is the first column, exactly
```math
\lim_{Y\downarrow\sqrt M}\mathcal R_M(Y^2)
 =\frac{1440M^4}{\pi^6 F_X}\,N_t(\sqrt M).
```
For example, $`M=60`$ gives zero until $`n=74`$, while $`M=420`$ already has two vectors up to sign at $`n=420`$. Thus ratios in the proposed units vary greatly even at adjacent changes of the modulus.

### Short-end cross-check independent of the CRT scan

**PROVED finite identity on this basis.** For every integer $`M>1`$ the count at $`Y=\sqrt M`$ is precisely the number of coprime allocations
```math
ab=M,\qquad a\le b\le 2a,\qquad a,b>0 .
```
For the sampled moduli in order, the pairs are $`(1,2)`$, $`(2,3)`$, $`(3,4)`$, none, then $`(15,28),(20,21)`$, then $`(21,40),(24,35)`$, then $`(40,63),(45,56)`$. Their predicted squared lengths $`a^2+(b-a)^2`$ reproduce every histogram bin up to $`M`$, including the empty case at 60.

To verify this, denote the rows by their pole orders $`0,2,3,4`$. Rows $`0,2,4`$ each just select distinct coordinates. A minor between two of them has magnitude at most $`\|z\|^2\le M`$ by the two row norms in the chosen two columns. Equality would force the support into the intersection of two distinct translates of a two-element set, hence into a single coordinate. Primitivity would then force norm one. Thus all such minors vanish and those three rows span dimension at most one. If row 0 vanishes, proportionality of rows 2 and 4 forces $`z_9=z_{10}=0`$. Only $`z_{11},z_{12}`$ remain, and the minor gcd is $`z_{11}^2`$, again impossible for primitive $`z`$ of squared norm at most $`M>1`$.

Otherwise row 2 is $`u/v`$ times row 0, $`(u,v)=1,\ v>0`$, and row 4 is $`(u/v)^2`$ times row 0 by overlap. In detail, the recurrence fixes all entries through $`z_{10}`$ from $`z_0,z_3`$, which cannot both vanish. The columns indexed by 0 and 3 fix the multiplier for row 4. Integrality then gives
```math
z_{2j}=C u^j v^{6-j}\ (0\le j\le6),\qquad
 z_{2j+3}=D u^j v^{4-j}\ (0\le j\le4),\qquad C,D\in\mathbb Z .
```
The gcd of the minors is
```math
\left|C^2(u^3v-uv^3)-CDv^2-D^2\right|.
```
Indeed the minor of rows 0 and 3 in columns 0 and 3 is the signed expression times $`v^8`$. Other potentially nonzero minors multiply that minor up to sign by $`(u/v)^j`$ with $`0\le j\le8`$, both extremes attained. If $`|u|\ge1`$, then $`|u^3v-uv^3|\le u^4+v^4`$. The squared norm from even coordinates alone is at least $`C^2(u^4+v^4+v^2)`$, and the odd coordinates give at least $`D^2(1+v^2)`$. Since $`2|CD|\le C^2+D^2`$, this makes the squared norm strictly larger than the gcd. Hence $`u=0,v=1`$. Choose the global sign with $`D>0`$. Now $`C^2+D^2\le |D(C+D)|`$ requires $`0\le C\le D`$, and $`(C,D)=1`$. Taking $`a=D,\ b=C+D`$ proves the identity in both directions.

**PROVED finite lower bound. UNVERIFIED eventual nonemptiness from the data.** These data determine the right limit in radius for each fixed modulus. They do not measure a limiting constant as $`t\to\infty`$. At a nonempty short endpoint the displayed ratio is at least $`1440M^2/\pi^6`$, since Hasse gives $`F_X\le 4^{\pi(X)}\le M^2`$. Thus a finite positive target such as the arithmetic unit cannot be the limit of the raw ratio at that endpoint. This finite bound does not distinguish eventual nonemptiness from intermittent empty endpoints. A separate analysis of the number of balanced allocations would concern the fixed interval $`[-\log2,0]`$ in [`allocations.md`](allocations.md) (1). The short-radius asymptotic in saturated (1) assumes $`w\to\infty`$ and does not permit setting $`w=0`$.

**HEURISTIC numerical check of the actual small-$`t`$ Laplace integrals.** For the six moduli from 6 upward the scan covers the entire integration range. At $`M=2`$ I separately enumerated all primitive vectors up to sign with squared norm at most four, since $`2\exp((\log 2)^{3/4})\approx4.2751`$. Only the one vector at squared norm two contributed. Each histogram entry of size $`j`$ at squared norm $`n`$ contributes
```math
\frac{2\lambda_\alpha\sqrt{2\pi Xt}}{4\cdot2^J}\,j
 \left(e^{-\lambda_\alpha\max(0,\log(n/M))}-e^{-\lambda_\alpha t^{3/4}}\right)_+
```
to $`W_\alpha`$. This integrates the actual step function, without replacing it by the leading polynomial. Here the last column uses $`R_E=0.05111140824`$ and $`d=1`$.

| $`M`$ | $`W_{1/3}`$ | $`W_{2/3}`$ | $`W_{2/3}^2/W_{1/3}`$ | $`e^\gamma t/R_E`$ |
|---:|---:|---:|---:|---:|
|2|0.07981|0.09998|0.12525|24.154|
|6|0.15484|0.14658|0.13876|38.283|
|12|0.29182|0.24163|0.20008|48.308|
|60|0.17067|0.13090|0.10039|56.084|
|420|0.40814|0.28026|0.19245|67.809|
|840|0.50757|0.33765|0.22461|72.462|
|2520|0.68452|0.44026|0.28316|76.566|

These are far from the asymptotic values, consistent with the severe truncation at small $`t`$. There is no finite-scale equality here. No experiment in this audit establishes strong BSD.
