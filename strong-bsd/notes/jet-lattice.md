# Recovering distances to points from translated sections

The proposed identification of the mixed section model with literal translated jets and its iteration need independent verification. The Gaussian identity of §4 can be used separately with the ordinary point lattice and Kummer covers. All paper inputs are hypotheses. There is no evaluation of (G) here.

I used the checkout at commit `da599f2cecbc41da346df8a6f7af76ef37f27771`. I use the following source abbreviations throughout.

- **I** — [rh-sym / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex)
- **II** — [sha-finite / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex)
- **III** — [bsd-rank / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex)
- **O** — [exact-low / build/sections/01-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/01-introduction.tex)

The numbered displays (A)–(G) below are my derivations. The theorem and equation references to the papers use their printed numbering.

## 1. A quantitative comparison with the actual point lattice

Use the dual convention of III, Chapters 14–15. For an auxiliary translation $`A`$ representing the real vector $`\mu`$, set
```math
L_m(A)=\mathcal L[m(Z-A)^2].
```
Write $`J^A_P(d)`$ for the point packet of thickness $`d`$ at an algebraic point $`P`$ in this bundle, as defined in III, Definition 15.3. Let
```math
s_m(A,P,d)=
 \sup_{\substack{0\ne B\subseteq J^A_P(d)\\ B\text{ a rational cut}}}
 \operatorname{slope}(B).
```
Here a rational cut has the meaning in III. It need not be a subspace defined over $`\mathbb Q`$.

**Lemma.** The ordinary algebraic points admit vectors $`p(P)`$ in a common Euclidean space with the December translation vectors, with
```math
p(P+Q)=p(P)+p(Q),\qquad
 \|p(P)\|^2=\widehat h(P).
```
For fixed rational $`d>0`$ and sufficiently large integral $`m`$,
```math
\boxed{\displaystyle
 \frac{\|\mu-p(P)\|^2}{1+2/m}
       -O_{E,d}\!\left(\frac{\log m}{m}\right)
 \ \le\ -\frac{s_m(A,P,d)}m
 \ \le\
 \frac{\|\mu-p(P)\|^2}{1-2/m}
       +O_{E,d}\!\left(\frac{\log m}{m}\right).
}\tag{A}
```
In particular, the limiting normalized slope is exactly the squared distance to the point.

The improvement over the concluding inequality of III, §15.8, is that one can repeat the integral lift on the same point packets, increasing the coefficient of the diagonal square at each step. The number of lifts needed is logarithmic in the width.

### Proof

**Adjoining actual point families.** At internal scale $`K=D^2`$, evaluate a divided auxiliary marker $`B`$ at $`[D]P`$. At a fixed division level $`l`$ this means evaluating at $`[D/l]P`$. All the data for any finite diagram are over a fixed number field.

The resulting one-dimensional spaces with their canonical metrics give a grade-zero pencil module. Indeed a fixed basepoint-free pencil has bounded simultaneous inverse norm on the proper curve at each place, with unit bound outside a fixed finite set. These bounds disappear after division of logarithmic sizes by $`K`$. Thus the pencil sequences are integral and exact by the divisor and matrix rules of I, Proposition 5.53, especially (5.20). The degree at $`B^2`$ in the primal convention is $`\widehat h(P)`$ by the metric calculation preceding I, Lemma 6.62.

For several such points the same construction evaluates a square of a linear combination at the canonical height of that combination. It satisfies the diagonal condition of III, Lemma 12.17, since two copies of the same point have difference of height zero. That lemma puts the point families and the horizontal families of III, Theorem 13.6, in a common Euclidean space and gives joint semistability. Additivity of $`p`$ follows either by substitution of marks or by evaluating the square of $`P+Q-(P+Q)`$.

We will also use
```math
\operatorname{slope}\big(J^{B}_P(d)\subset
               \mathcal L[M(Y-B)^2]\big)
       \ge -O_{E,d}(\log M).                                      \tag{B}
```
In the literal section model the bundle is the pullback of the ordinary width-$`M`$ bundle by $`y\mapsto y-P`$. Its packet at $`P`$ becomes the origin packet, so (B) is I, (6.19).

There is an identification to check here because the mixed functor is defined by extension from split widths. For the centered line $`Q=M(Y-B)^2`$, embed its primal line into copies of a sufficiently large split line $`W`$ by a generating system of sections of $`W-Q`$. Its cokernel is positive by I, Theorem 8.7, and embeds in copies of a further split line by global generation. The two split arrows therefore present the extended value at $`Q`$ as a saturated kernel. Literal evaluation at $`[D]P`$ maps the translated ordinary section space into that kernel by the same generating system. It is integral by canonical metric compatibility and generically injective by literal ranks. Both sides have rank $`M`$ and degree zero by I, Proposition 9.14, (9.20). Hence the injection is an isomorphism. Dualizing, the jets from the split width map onto the literal jets at $`P`$ by interpolation and generation on the jet scheme. Naturality of (9.19) and the packet rank formula identify these with the mixed point packet. This justifies using (B) inside the joint system.

For the metric comparison in this step, evaluate each generating section of $`W-Q`$ on the two coordinates using the assigned divisions of $`[D]y,[D]P`$. Use the translated ordinary coordinate $`y-P`$ in the source and the metric of the auxiliary fiber in the target. The estimates in I, lines 35882–35904 and 35966, give logarithmic budgets $`O(1)+O(\log^2 K)`$ at the fixed exceptional places and nonpositive budgets elsewhere. The second arrows are between split lines and act by the ordinary Künneth formula. The first maps into their saturated kernel and has ordinary rank $`MK`$ because the generators have no common zero. The limiting rank is $`M`$. On the dual jets, generation on the jet scheme gives surjectivity onto literal jets, and (9.19) puts their image in the mixed packet of the same rank $`d`$. For the initial pencil a uniform bound on the local inverse makes the source the saturated intersection of the two inverse-image unit lattices. Equality of degrees gives exactness at the other end.

**Lower bound for the supremal slope.** Use two copies $`B,B'`$ of the actual point family. Their difference evaluates at the origin at every stage, so rigidification identifies its line with the tensor unit. Put $`M=m^2`$ and $`L=m/(1-2/m)`$. Weighted Cauchy–Schwarz gives the inequality of forms
```math
M(Z-B)^2+L(A-B')^2
 \succeq m(Z-A)^2-M(B-B')^2 .
```
The last square has zero evaluation. The comparison by jointly injective integral shortenings in I, §9.3, therefore sends the source into finitely many copies of the target, with the zero-energy factor removed. These maps preserve a packet of fixed thickness $`d`$ at $`P`$, by commutation with the two ordinary tests defining the packet. All residual marker widths remain positive for large $`m`$.

The source packet has slope at least
```math
-L\|\mu-p(P)\|^2-O_{E,d}(\log M)
```
by (B), tensoring with the auxiliary factor, and semistability. Comparison with the supremal slope of the target packet proves the right side of (A).

**Upper bound for every cut in the packet.** Take any nonzero $`B_0\subseteq J^A_P(d)`$. Tensor it with a packet of fixed thickness $`d'>0`$ in $`\mathcal L[M(Y-B)^2]`$, again with $`M=m^2`$. The resulting cut lies on the rectangular jet at $`(P,P)`$ and has slope at least
```math
\operatorname{slope}(B_0)-O_{E,d'}(\log M).
```

Put
```math
Q_0=m(Z-A)^2+M(Y-B)^2,\qquad
 Q_j=Q_0+\lambda_j(Z-Y)^2,\qquad \lambda_0=0.
```
Fix an integer $`h>d+d'`$. An increment $`S=h k^2(Z-Y)^2`$ is allowable whenever the marker part of $`Q_j-3S`$ is positive definite.

Apply the two-column construction of III, (15.13)–(15.15) and Lemma 15.16, to the row $`v=(k,-k)`$. The point relation is $`[k]P-[k]P=O`$. It gives a generically injective integral lift to the new bundle with cost at most $`C_E h`$, independently of $`k`$.

For iteration one needs the lift to remain supported on the same rectangular jet. This follows directly from the construction. In the ordinary model the first column multiplier vanishes on the jet, while the second is a unit there. Dividing the functional by the second multiplier consequently gives a lift on that very jet. The two coordinate packet tests still describe the rectangular jet after adding $`\lambda_j(Z-Y)^2`$. The required Koszul vanishings hold because the original diagonal marker block dominates the fixed losses from both tests. The resulting assertion about kernels, images and projections transfers by I, Proposition 9.14. The postcomposition in III, Lemma 15.16, multiplies this lift by an invertible generic scalar, which preserves its support. Saturation of (15.15) gives the integral lift with the claimed cost. This argument applies anew at each width.

Write $`u=(1/m+1/M)^{-1}`$. The precise positivity condition for a step is
```math
3hk^2<u+\lambda_j.
```
Choose $`k=\lfloor\sqrt{(u+\lambda_j)/(4h)}\rfloor`$. For large $`m`$ the increment is at least $`(u+\lambda_j)/16`$, and is allowable. Thus after $`O(\log m)`$ steps we have $`\lambda_j\ge m^2`$, for cumulative cost $`O_{E,d,d'}(\log m)`$.

The final ambient semistable slope, by I, (9.20), is
```math
-\min_{Z,Y}Q_j
 =-\frac{\|\mu-p(P)\|^2}{1/m+1/M+1/\lambda_j}.
```
Degree monotonicity on the composed injection proves
```math
\operatorname{slope}(B_0)
 \le -\frac{m}{1+2/m}\|\mu-p(P)\|^2+O_{E,d,d'}(\log m).
```
Fix $`d'=1`$ and take the supremum. This proves (A).

### Refinement after review

For fixed positive rational $`m`$ there is a second limit, conditional on the same transfer of section comparisons.
```math
\lim_{d\downarrow0}s_m(A,P,d)=-m\|\mu-p(P)\|^2 .
```
For the lower bound in the comparison with a literal point take $`M>2m`$, $`L=m/(1-2m/M)`$ and a source packet of thickness $`\epsilon<d`$. The cost in I, (6.19) is a *total* cost. After dividing by rank, the loss on the centered packet is at most $`C_E\epsilon\log(eM/\epsilon)`$. Let $`\epsilon\downarrow0`$, then $`M\to\infty`$. This already proves the lower bound at every admissible $`d`$.

For the upper bound fix $`M,\Lambda>0`$ rational and put $`u=(1/m+1/M)^{-1}`$. For a large fixed integer $`l`$ take $`h=l^{-2}`$, $`d=d'=h/4`$. At the original scale $`K=D^2`$, require $`2l\mid D`$ and set $`D'=D/l,\ K'=K/l^2`$. The original coordinate jets now have lengths $`K'/4`$. At a stage with diagonal coefficient $`\lambda`$, take $`k=\lfloor l\sqrt{(u+\lambda)/4}\rfloor`$, $`s=[k](z-y)`$, and $`S=h k^2(Z-Y)^2`$. The two multipliers $`U,V=X_i(s)^{K'/2}`$ shorten by $`S`$. The first vanishes on the rectangular jets since the zero of $`X_0`$ at the origin has order two. The second is invertible there.

For saturation take the pencil $`X_i([D']s)`$ on the divided marker $`(k/l)(Z-Y)`$ of class $`2S`$. In particular this uses no fractional power of a section. The marker part of $`Q-3S`$ dominates one quarter of the original diagonal marker form since $`u(Z-Y)^2\le mZ^2+MY^2`$. Subtracting the packet test widths $`5dZ^2+5d'Y^2`$ therefore still leaves positive definite marker blocks for sufficiently large $`l`$. Koszul vanishing and I, (9.19), transfer the ordinary inclusion of the old rectangular packet in the second component of the image of the new rectangular packet. The pencil gives the saturated column by I, Theorem 8.7, at $`Q+S,Q-S,Q-3S`$.

Repeat the factorization in III, lines 61889–61912, with $`D',K'`$ and integer power one. Its denominator-clearing integer has log size $`O_E(K')`$. Splitting at exponent $`K'/2`$ gives postcomposition of archimedean log size $`O_E(K')`$, of finite-place norms at most one. Pullback by $`s`$ preserves these bounds. The scalar commutes with the original coordinate tests, so the saturated lift lands in the new rectangular packet. Its cost in the original units is $`O_E(h)`$, uniformly in $`k`$. Each step gains at least $`(u+\lambda)/16`$ for large $`l`$, hence at most $`N=\lceil\log(1+\Lambda/u)/\log(17/16)\rceil`$ steps are needed. We obtain
```math
s_m(A,P,d)\le
 -\frac{\|\mu-p(P)\|^2}{1/m+1/M+1/\Lambda}
 +C_E\{d'\log(eM/d')+Nh\}.
```
Take $`l\to\infty`$ first, then $`M=\Lambda\to\infty`$. Nested packets give the limit over all decreasing depths. Each transfer used only a fixed divided marker at the time the internal scale went to infinity.

## 2. What controlled returns determine

The cuts constructed in III, Lemmas 15.11 and 15.14, satisfy, along their sequence of widths,
```math
B_m\subseteq J^A_P(d),\qquad
 \operatorname{slope}(B_m)\ge -R(\beta m+0.01),
 \qquad \beta=10^{-40},
```
with $`P`$ rational by Lemma 15.15 and $`d`$ fixed.

Applying (A) as $`m\to\infty`$ gives the stronger conclusion
```math
\boxed{\|p(P)-\mu\|^2\le\beta R.}\tag{C}
```

For the simultaneous returns in III, Theorem 14.3, the vectors are $`c_i e_i`$ and $`\min_i c_i^2/R\to\infty`$. Consequently the extracted points satisfy
```math
p(P_i)/c_i\longrightarrow e_i.
```
The real span of the point lattice is closed and has dimension $`r`$ by the rank theorem. It therefore coincides with the $`r`$-dimensional real translation space of the December construction.

This gives an exact answer to the question about several controlled translates.

* The simultaneous returns determine asymptotically the volume of the sublattice they generate.
* They do not determine its index from the return bounds alone. Even in an ordinary Euclidean space the exact returns $`c_i e_i`$ for suitably divisible $`c_i`$ are consistent with different full lattices containing those returns.

In the normalization of O, (1.1), the height is $`H=2\widehat h`$. If $`I_j`$ is the index of the points in the $`j`$-th simultaneous return in the full free group, then (C) gives
```math
\operatorname{Reg}_E
   =2^r\lim_{j\to\infty}\frac{\prod_i c_{i,j}^2}{I_j^2}.
```
The undetermined index is essential. Prescribing divisibility of the $`c_i`$, as allowed in III, Theorem 14.3, does not calculate it.

There is a way to recover the entire lattice by retaining **all** compatible individual packets. For each such packet its limiting costs at $`\mu=0,e_1,\ldots,e_r`$ recover every coordinate by polarization,
```math
\langle p(P),e_i\rangle
 =\frac{1+\|p(P)\|^2-\|p(P)-e_i\|^2}{2}.
```
This requires $`r+1`$ centers per packet. It makes no choice of a free basis. Distinct torsion translates must still be counted separately.

## 3. A finite-cover test retaining Sha

Here is a way of specifying the requisite packets by the section tests themselves, which also applies to nonsplit covers.

For $`\xi\in\operatorname{Sel}_n(E)`$, take the $`n`$-cover $`C_\xi\to E`$. After identifying $`C_{\xi,\overline{\mathbb Q}}`$ with $`E_{\overline{\mathbb Q}}`$, its descent action has the form
```math
x\longmapsto \sigma x+\xi_\sigma,\qquad \xi_\sigma\in E[n].
```
The complete linear system of the pullback of $`3[O]`$ gives an embedding over $`\mathbb Q`$ of degree $`D_0=3n^2`$. Using only the three pulled-back sections would factor through the cover map. Choose projective coordinates $`s_i`$ from the complete system, including a basepoint-free pair $`s_0,s_1`$. They become ordinary sections of $`D_0[O]`$ over a fixed number field in the geometric identification. Clear denominators by one common scalar before taking powers, excluding the finitely many exceptional primes.

Consider the following section criterion in the untranslated bundle.

1. Take a nonzero anchor cut $`T`$ at width 100.
2. Require nonzero cuts $`B_m`$ for arbitrarily large integral $`m`$, of slope at least $`-C m`$ for one fixed $`C`$, aligned with $`T`$ at diagonal thickness one.
3. At every sufficiently large prime $`q`$, for all sufficiently large $`m`$ in this sequence, require the shortenings
```math
(s_i s_j^q-s_j s_i^q)^K
```
   to kill the reduction of $`B_m`$ through duration $`(\log q)/8`$, for every pair of coordinates. Require this also of the saturated generic images under successive ordinary shortenings while the remaining width is at least $`m/2`$, with a single threshold $`m_0(q)`$ for all these images.

Identify two qualifying anchors if they are aligned at thickness four.

**Claim.** The resulting classes of anchors correspond bijectively to $`C_\xi(\mathbb Q)`$.

Here is the proof, adapting III, (15.7)–(15.12).

A rational point of the cover supplies these cuts by taking ordinary packets of thickness $`1/4`$. The slope bound follows from I, (6.19). On a good local model each displayed unpowered multiplier belongs to the sum of the point ideal and $`(q)`$. Its $`K`$-th power kills these jets modulo $`q^{\lceil K/8\rceil}`$. Ordinary shortenings preserve the packet whenever the remaining width permits interpolation, so the same is true of the saturated images.

Conversely apply III, Lemma 15.13, to the pair $`s_0,s_1`$. With the notation of (15.9), use the shortening
```math
F(s_0,s_1)^{K/(D_0 h)}.
```
Each step decreases width by one, at cost at most $`C_\xi+2S/(D_0 b^2)`$. In a block of $`2bD_0q`$ steps the exponents of the two congruence generators contribute a total of $`2K`$. Every surviving term modulo $`q^{\lceil K/8\rceil}`$ is divisible by the required $`K`$-th power of the Frobenius multiplier. The sum of the individual kernel fractions on that block is therefore at least one, exactly as in (15.12).

If all the first $`\lfloor m/2\rfloor`$ steps remained generically injective, summation of (15.11), followed by division by the number of steps and passage to large $`m`$, would yield
```math
2C+C_\xi
 \ \ge\
 \left(\frac1{16bD_0}-\frac2{D_0 b^2}\right)
 \sum_{q\in\mathcal P}\frac{\log q}{q}.
```
Take $`b>32`$ fixed. The right side is unbounded as the finite set of primes grows. Hence some shortening has a nonzero generic kernel.

Its divisor has normalized total thickness one. The projection argument of III, Lemma 15.5, and (15.2) gives $`T\subseteq J_P(2)`$ at a unique geometric point $`P`$. Reversing the comparison gives $`B_m\subseteq J_P(4)`$ for all sufficiently large $`m`$.

If the embedded projective point were not rational, some ratio of its nonzero coordinates would generate a nontrivial number field. At a prime and sector where its reduction is outside the prime field, the corresponding Frobenius multiplier is a unit on the point jets. Its shortening is injective on the reduced packet, contradicting condition 3 and the positive sector length from I, (5.21). The degree-one-prime argument of III, Lemma 15.15, now proves rationality in the descended projective embedding.

Finally two anchors supported at the same point are aligned at thickness four, by the rectangular jet ideal calculation. Alignment at that thickness for distinct supports is impossible by III, Lemma 15.5, since the resulting packets at the two distinct points would have zero intersection. This proves the claim.

In particular, the test distinguishes an everywhere locally soluble cover with no rational point. It also allows the measurement in (A) without supplying $`P`$ as an external label. For a fixed anchor compare it to cuts in the translated width-$`m`$ bundle aligned with it at thickness four. Those cuts lie in $`J_P^A(8)`$, and the entire $`J_P^A(1)`$ is admissible for this alignment. Applying (A) to both thicknesses gives the same limiting cost.

For the fixed-$`m`$ limit of §1, repeat the criterion with diagonal thickness $`e=1/j`$ and the same condition 3. Use witness widths $`m'\to\infty`$, independent of the fixed measurement width $`m`$. Use $`F(s_0,s_1)^{eK/(D_0h)}`$, with $`K`$ sufficiently divisible. The steps have width $`e`$ and cost at most $`e(C_\xi+2S/(D_0b^2))`$. In $`\lfloor m'/(2e)\rfloor`$ steps use blocks of $`2bD_0q/e`$ steps. Each complete block again contributes exponent $`2K`$, and division by $`e`$ restores the same contradiction. Each divisor has thickness $`e`$, so $`T_e\subseteq J_P(2e)`$. Point packets of thickness $`e/4`$ give the converse. Identify these anchors with the previous classes by alignment at four. For small $`e`$, the slope supremum in the translated width-$`m`$ bundle aligned with $`T_e`$ at $`4e`$ is bounded below by $`s_m(A,P,e)`$ and above by $`s_m(A,P,8e)`$. The common limit in §1 gives the exact cost without an external point label.

A point of the cover has geometric coordinate $`P`$ satisfying $`\xi_\sigma=P-\sigma P`$. Thus $`nP`$ is rational and the successful labels are precisely the negatives of the Kummer classes. By II, Theorem 1.1 and (1.1),
```math
\frac{\#\operatorname{Sel}_n(E)}
 {\#\{\xi\in\operatorname{Sel}_n(E):
             \text{the anchor test succeeds}\}}
 =\#\mathrm{Ш}(E)[n].                                                   \tag{D}
```
Thus the integral information survives the section construction provided the descent labels and individual supports are retained.

## 4. An exact two-translate theta identity

This is my strongest normalization calculation.

Let $`\Lambda`$ be the free lattice in the October metric, so its covolume is $`\sqrt{\operatorname{Reg}_E}`$. Put $`d=\#E(\mathbb Q)_{\rm tors}`$, $`h_n=\#\mathrm{Ш}(E)[n]`$. For a cover define
```math
Z_\xi(t)=\sum_{P\in C_\xi(\mathbb Q)}
               \exp(-2\pi\|p(P)\|^2/t).
```
The norm here refers to the geometric identification above. Changing the cocycle representative changes the geometric coordinates by torsion, so the sum is well defined. The preceding section gives a definition using only the anchor classes and their limiting slope costs.

For positive integers $`k`$ put $`n=k^2`$ and consider the paired average
```math
F_k(t)=\frac1{\#\operatorname{Sel}_{k^2}(E)}
       \sum_{\xi\in\operatorname{Sel}_{k^2}(E)}
                 Z_\xi(t)Z_{k\xi}(t).
```
Then
```math
\boxed{\displaystyle
 F_k(t)=\frac{d^2t^r}{\operatorname{Reg}_E\,h_{k^2}}
 \sum_{\substack{u,v\in\Lambda^*\\ u+kv\in k^2\Lambda^*}}
 e^{-\pi t(\|u\|^2+\|v\|^2)} .
}\tag{E}
```

**Proof.** Only Kummer classes contribute since the first factor vanishes for all other classes. A Kummer class supplied by a point $`Q\bmod nE(\mathbb Q)`$ gives the geometric coset $`Q/n+E(\mathbb Q)`$, up to the sign convention for the cocycle. The second factor gives the corresponding multiple of this coset.

Each free coset in $`\Lambda/n\Lambda`$ occurs $`\#E(\mathbb Q)[n]`$ times. Each theta sum on a coset contains the multiplicity $`d`$. The Kummer sequence gives
```math
\#\operatorname{Sel}_n=n^r\#E(\mathbb Q)[n]h_n.
```
Poisson summation on each coset and orthogonality of characters on $`\Lambda/n\Lambda`$ now give (E). In particular the finite rational $`n`$-torsion multiplicity cancels exactly.

For any nonzero pair in the sum, $`u`$ is divisible by $`k`$ in the dual lattice. If $`u=0`$, then $`v`$ is divisible by $`k`$. Thus every nonzero pair has squared norm at least $`k^2\lambda_1(\Lambda^*)^2`$, and the entire nonconstant part is $`O_E(e^{-c_Etk^2})`$ uniformly for $`t\ge1`$. Taking $`k`$ through factorials and using finiteness proves
```math
\boxed{\displaystyle
 \lim_{j\to\infty}\frac{F_{j!}(t)}{t^r}
   =\frac{d^2}{\operatorname{Reg}_E\,\#\mathrm{Ш}(E)}
 \qquad(t\ge1).
 }\tag{F}
```

Unlike an argument using only a selected basis of returns, (F) determines the full arithmetic covolume and Sha factor. It works even at fixed Gaussian scale. The two translates eliminate the nonconstant dual frequencies as the covering degree increases.

## 5. The remaining gap

Let $`W(T),\kappa=e^{\gamma-3/2}`$ have the definitions in [`asymptotic.md`](asymptotic.md), §1, equation (1). Put $`b_E=\Omega_E\prod_p c_p(E)`$.

The supplied explicit formula and (F) identify the outstanding comparison exactly as
```math
\boxed{\displaystyle
 \lim_{T\to\infty} e^{W(T)}
       \lim_{j\to\infty} F_{j!}(\kappa T)=b_E .
 }\tag{G}
```
Indeed the left side is $`C_Ed^2/(\operatorname{Reg}_E\#\mathrm{Ш}(E))`$.

There is a concrete obstruction to deriving (G) from the existing local rank estimates. For any fixed locally soluble cover, the good reductions have the same point counts as $`E`$. This remains true in the section tests. On the special fiber, the projective Frobenius minors at $`q=p^a`$ have as common zero scheme the reduced set $`C_\xi(\mathbb F_q)`$. The minors to the $`K`$-th powers have common divisor $`K\sum_{P\in C_\xi(\mathbb F_q)}[P]`$. At width exceeding twice their normalized degree, the pencil and interpolation calculation of III, Lemma 15.5, gives common dual kernel rank divided by $`K`$ equal to $`\#E(\mathbb F_q)`$.

Thus these local counts are identical on Kummer and non-Kummer covers. The global anchor tests distinguish them through simultaneous arithmetic compatibility. No independent equality of the resulting global mass with the product of local volumes follows from those local kernel ranks.
