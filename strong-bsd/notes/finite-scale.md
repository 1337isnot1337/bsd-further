# What the December rank paper proves at a finite scale

This reading of the rank argument concerns quantitative control at a finite scale. It leaves the leading coefficient open.

Text read: [bsd-rank PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) (III; line numbers below are lines of this file) and [sha-finite PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) ([34]). Passages read in full: III 120–440 (sketch), 617–1210 (Chapter 2, §3.1), 1546–1600, 1736–1764, 1795–1885 (§3.3.1, (3.5)), 6021–6130 (§4.1), 17555–17590, 18278–18320 (Thm 6.8), 22148–22180, 22294–22312, 23237–23347 (Defs 7.25–7.28, Thm 7.29, Cor. 7.32), 25700–25900 and the error lines of 25900–26118 (§7.8), 40980–41040, 41150–41215 (Thm 13.6), 42813–42905 (Thm 14.3), 45186–45300, 45679–45800, 45869–45925, 46020–46030 (Chapter 15), 46199–46300 (Cor. 16.9). [34]: Theorems 4.4, 17.5, 18.5 (statements). I did not read the proofs in Chapters 3–6, 8–12. The paper is unrefereed and machine-generated; "PROVED" below means "stated and proved in the paper as I read it", not "established".

Labels: **PROVED** (by the paper, with location), **NOT IN THE PAPER**, **UNCLEAR**; for my own statements **PROVED** (derivation given), **CONDITIONAL**, **UNVERIFIED**, **HEURISTIC**.

## 0. Answers in brief

| | Question | Verdict |
|---|---|---|
| Q1 | Strongest finite-$`L`$ inequality of Part I | **PROVED** in the form (3.3) with unspecified constants $`O_{E,\lambda}`$ and an unspecified threshold $`L_0(E,\lambda)`$. Explicit constants, uniformity in $`\lambda`$, and any version with $`m`$ depending on $`L`$: **NOT IN THE PAPER**. |
| Q2 | Does Part I see only $`E(\mathbb Q)\otimes\mathbb R`$? | **Confirmed (PROVED by reading).** It sees less: only an orthonormal frame, i.e. the dimension. Rationality is used through the Galois action on division points (two places). A finite-index subgroup changes nothing that I could find. |
| Q3 | Explicit height bound for the points of Part II | **NOT IN THE PAPER.** A bound can be read off Lemma 15.13 (§3 below), but its parameters are ineffective at four named steps and it is doubly exponential in them. |
| Q4 | "BSD up to a bounded factor" | **Does not follow, on either side.** The upper side $`M_E\le C(E)`$ is classical in a weak explicit form and owes nothing to the paper. The lower side $`M_E\ge1/C(E)`$ is effective Mordell–Weil and is open. |
| Q5 | Exactness by tensor powers | **No**, for three reasons given in §5. |

The scale note’s heuristic ("$`T_L`$ is roughly the number of independent points of height at most a constant times $`L`$") is not what the paper's mechanism does. If it held it would give $`c_r\le C(E)\operatorname{Reg}`$ with a constant $`C(E)`$ that must carry the whole remaining BSD factor $`\Omega\,\#\mathrm{Ш}\prod c_p/d^2`$ (§1.5).

## 1. Q1: the finite-$`L`$ content of Chapters 2, 3 and 7

### 1.1 The objects (PROVED by reading, III 708–825)

* $`S`$: finite set of primes containing 2, 3 and the bad primes. $`\mathcal P`$ its complement. $`\theta_p`$ with $`a_p=2\sqrt p\cos\theta_p`$.
* Velocity laws (Def. 2.3): for each $`p\in\mathcal P`$, random variables $`U_p(x)`$, each of law $`N(0,2)`$, with $`U_p(x-\ell_p)+U_p(x+\ell_p)=2\cos\theta_p\,U_p(x)`$, $`\ell_p=\log p`$. No joint normality is assumed.
* Layout (Defs 2.5, 2.6): a supersingular prime $`P\in\mathcal P`$ with $`\log P>20L`$; main interval $`I=[b_0,b_0+L)`$ and copy $`I'=I-2\log P`$; cells of length $`\delta\in[1/20,1/10]`$; one cut $`\xi`$ per cell; $`R=L^{1/200}`$, $`B=10^4R`$, $`C\in[R,2R]`$ per cell, $`\eta\in2^{\mathbb Z}`$ with $`\tfrac12e^{-L^{1/20}}\le\eta\le e^{-L^{1/20}}`$; profiles
```math
f=\frac{2\delta e^{-z}}{L(1-e^{-\delta})},\quad b=Be^{z/2},\quad c=Ce^{z/2},\quad g=fb,\qquad \int_If\,dx=2 .
```
* Score (Def. 2.7, (2.4), (2.5)): with $`Y_p(x)=f(x)\bigl([U_p(x)]_{c(x)}+u\eta[U_p(x)]_{c(x)/\eta}\bigr)`$, $`w_{p,j}=\ell_pp^{-j/2}`$,
```math
X=\sum_{p\in\mathcal P\setminus\{P\},\,j\ge1}w_{p,j}\int\bigl(g(x)g(x+j\ell_p)+E[Y_p(x)Y_p(x+j\ell_p)]\bigr)dx-\Bigl(\int ge^{x/2}\Bigr)\Bigl(\int ge^{-x/2}\Bigr),\qquad Q=-X/2 .
```
* Gains (Def. 7.53, (7.22), III 25773–25779): for slot $`i`$ and round $`1\le j\le N`$, $`\widehat G_{ij}=\varepsilon^{-2}\bigl(P_{ij}(R_{ij})-P^{\rm end}_{ij}(F_{ij})\bigr)`$, $`G_{ij}=\lim\widehat G_{ij}`$, $`W_j=\sum_i\ell_i(fs)_iG_{ij}`$. Here $`P`$ is a penalized height (Def. 7.1) and $`\varepsilon`$ the displacement parameter. The limits are internal (ultrafilter) limits taken "with these data fixed, before varying $`P`$, $`L`$ or the layout" (III 25725–25726).

### 1.2 The two estimates and their consequence (PROVED, III 1071–1090)

> **Proposition 3.1.** "A single exceptional set $`S`$ and a single family of laws as in Section 2.1 can be chosen so that the following holds for every integer $`\lambda\ge1`$. For every sufficiently large $`L`$ and every layout put $`L^{3/200}\le N<2L^{3/200}`$, $`N\in2^{\mathbb Z}`$, $`h_j=(j+2)/N`$, $`A_\lambda=\frac\lambda2(e^{2/\lambda}-1)`$. […]
> (3.1) $`\sum_{j=1}^NW_j\ge2r_{\rm alg}e^{-r_{\rm alg}/\lambda}-O_{E,\lambda}(L^{-1/200})`$.
> (3.2) $`NW_j\le2h_j\bigl(r_{\rm alg}A_\lambda+Q+O_{E,\lambda}(L^{-2/25})\bigr)`$.
> The errors are uniform in the layout and in $`j`$."

Since $`2\sum_jh_j=N+5`$,

> (3.3) $`Q\ge\dfrac{2N}{N+5}r_{\rm alg}e^{-r_{\rm alg}/\lambda}-r_{\rm alg}A_\lambda-O_{E,\lambda}(L^{-1/200})`$.

This is the strongest finite-$`L`$ statement in Part I. It is the chain "$`2m\le W\le m+Q`$" of the sketch with $`W=\frac N{N+5}\sum_jW_j`$.

The mean over layouts (Prop. 2.16, (2.9), proof of Thm 1.2; III 958–1048), also at finite $`L`$:

> $`E_{\rm layout}Q=r_{\rm an}(1+P^{-1})^2(1+\eta^2/3)+O_{E,S}\bigl((1+B^2)/L+e^{-R^2/8}\bigr)`$.

The error is $`O_{E,S}(L^{-99/100})`$. Combining, for every integer $`\lambda\ge1`$ and every $`L\ge L_0(E,\lambda)`$:
```math
r_{\rm an}+O_{E,S}(L^{-99/100})\ \ge\ r_{\rm alg}\Bigl(\frac{2N}{N+5}e^{-r_{\rm alg}/\lambda}-A_\lambda\Bigr)-C(E,\lambda)\,L^{-1/200}. \tag{F}
```

Relation to $`T_L`$ (PROVED from Example 2.15 and Def. 2.14, my computation): with the clipping removed, $`4T_{\rm id}(J)=-2(1+P^{-2})T_L^\flat+(\text{a term with coefficient }P^{-1}\text{ from lags near }2\log P)`$, where $`T_L^\flat`$ is $`T_L`$ without the primes of $`S`$. So $`E_{\rm layout}Q=T_L^\flat+O(1/P)+O_{E,S}(L^{-99/100})`$. The omitted primes contribute $`T_L-T_L^\flat=O_S(1/L)`$ (finitely many convergent series), so (F) is a lower bound for $`T_L`$ of the same form, with an extra $`O_S(1/L)`$.

### 1.3 Ledger of error terms

| Where | Term | Stated size | Sign |
|---|---|---|---|
| (3.3) main term | $`e^{-r/\lambda}<1`$, $`A_\lambda=1+1/\lambda+\dots>1`$ | deficit $`r(2r+1)/\lambda+O(r^3/\lambda^2)`$, constant in $`L`$ | known, lowers the bound |
| (3.3) main term | $`2N/(N+5)`$ | deficit $`10r/(N+5)\asymp L^{-3/200}`$ | known, lowers the bound |
| row, (7.25) | $`B^2N^2L^{1/20}/(\alpha L)`$ | $`O_{E,\lambda}(L^{-81/100})`$ | $`E_i\ge0`$, subtracted |
| row, (7.25) | $`B^2/N`$ | $`O_{E,\lambda}(L^{-1/200})`$, the dominant error | subtracted |
| row, (7.25) | $`B(\max_i\tau_i+\sqrt\eta)+\alpha L\eta^2`$ | smaller than any power of $`L`$ | subtracted |
| row | copy interval $`I'`$ | $`+2r e^{-r/\lambda}P^{-1}`$, dropped | nonnegative |
| column, (7.30) | partner selection, activation $`\alpha=L^{-1/10}`$, $`B^2\alpha`$ | $`O_{E,\lambda}(h_j^2L^{-2/25})`$ | one-sided bound, sign of the $`O`$ not known |
| column | squares at the supersingular prime | $`O(1/P)`$ | not known |
| mean, Prop. 2.16 | pairs sharing a cut | $`O((B^2+1)/L)`$ | not known |
| mean, §2.5 | scalar part $`\beta^2S(J)`$ | $`O_S(B^2/L)`$ | not known |
| mean, (2.9) | removal of clipping, [36, Thm 12.3] | $`O_{E,S}(e^{-R^2/8})`$ | not known |
| mean | $`(1+P^{-1})^2(1+\eta^2/3)-1`$ | explicit, tiny | positive |

All constants $`O_{E,\lambda}`$, $`O_{E,S}`$ and the threshold "every sufficiently large $`L`$" are unspecified. The paper works in an elementary extension of $`V_{\omega+\omega^2}`$ (Def. 3.12, III 1746–1761: "internal", "moderate", "negligible", "an infinite integer $`S`$" in Thm 3.26), with $`L`$ and $`\lambda`$ standard and all other parameters infinite. Constants obtained this way are existence statements. **NOT IN THE PAPER:** any numerical value, any dependence of $`C(E,\lambda)`$ or $`L_0(E,\lambda)`$ on $`\lambda`$, on the conductor, or on the points.

### 1.4 Dependence on the auxiliary choices (PROVED by reading)

* **Subdivision, origin, $`P`$, $`C`$, $`\eta`$:** the bound is uniform (Thm 2.8: "The infimum is over the prime $`P`$, the origin, the mesh, all the cuts, the choices of $`C`$ in the individual cells and the allowed values of $`\eta`$. The laws on the absolute log-frequency axis are fixed before any of these choices").
* **The points $`P_i`$:** they enter through $`\Gamma=\sum\mathbb ZP_i`$ and an orthogonal family in $`\Gamma\otimes\mathbb R`$ (III 1558–1562). They do not appear in (3.1)–(3.3).
* **Rational approximation of the orthonormal basis:** (3.5), III 1839: $`(\langle y_i,y_j\rangle_\Theta)=h_*\bigl(I_{r}+o(n^{-a})\bigr)`$ "for every standard $`a>0`$", with $`My_i\in\Gamma`$ and $`M`$ an infinite dyadic integer. The approximation error is negligible before $`L`$ is varied and leaves no trace in the finite-$`L`$ errors.
* **The number field $`K`$ of division points:** internal, Galois over $`\mathbb Q`$; "the logarithms of the degree and root discriminant […] are bounded by a fixed polynomial in $`\log M_*`$, hence by sub$`_0`$" (III 1803–1805). Negligible at the working scale; no trace in the finite-$`L`$ errors.

So the only $`L`$-dependent errors are those of the layout design (the powers of $`L`$ in the ledger).

### 1.5 Is there a version with $`m`$ depending on $`L`$? NOT IN THE PAPER.

All $`r_{\rm alg}`$ directions enter with full weight at every $`L\ge L_0`$. The reason is structural: the row estimate is a second-order Taylor coefficient at zero displacement ($`G_{ij}=\lim\varepsilon^{-2}(\dots)`$), and the translations have infinitesimal canonical height (§2.3). The heights of the $`P_i`$ affect only how large $`M`$ must be in (3.5), and $`M`$ is infinite.

Consequences for the scale-integral programme of [`scale-integral.md`](scale-integral.md) §1:

1. **(F) cannot be integrated (PROVED).** At fixed $`\lambda`$ the deficit $`r(2r+1)/\lambda`$ is constant in $`L`$, so $`\int_1^\infty(\cdot)\,dL/L`$ diverges. Letting $`\lambda=\lambda(L)\to\infty`$ needs $`C(E,\lambda)`$ and $`L_0(E,\lambda)`$ as functions of $`\lambda`$, which the paper does not give.
2. **Even an ideal version gives nothing about $`\operatorname{Reg}`$ (PROVED from the form of (F)).** The right side of (F) contains $`r_{\rm alg}`$ and unspecified constants, and no height. Integrated, it could only give $`c_r\le C(E)`$ with $`C(E)`$ built from those constants.
3. **(F) is weaker than the explicit formula.** By III Cor. 16.1 (III 46041–46046), $`T_L=r+2a/L+O_E(L^{-2})`$ with $`a=\log(2\pi/\sqrt N)+\gamma`$. For $`N\ge126`$, $`a<0`$ and $`T_L<r`$ for all large $`L`$. Any true lower bound $`T_L\ge r-\operatorname{err}(L)`$ has $`\operatorname{err}(L)\ge2|a|/L-O(L^{-2})`$, and $`\log c_r`$ is exactly the integral of this deviation. An inequality helps only if it is sharp to $`o(1/L)`$ after integration.
4. **The heuristic "$`T_L\approx\#\{`$independent points of height $`\le cL\}`$" (HEURISTIC, tested).** If $`T_L\ge m(L)-\operatorname{err}(L)`$ held with $`m(L)=\#\{i:\hat h(P_i)\le L/c\}`$ for a reduced basis and $`\int_1^\infty\operatorname{err}\,dL/L\le C`$, then Cor. 1.2 of [`scale-integral.md`](scale-integral.md) would give $`\log c_r\le O(r)+\sum_i\log^+(c\,\hat h(P_i))+C`$, that is $`c_r\le e^{C}C_1^{\,r}\operatorname{Reg}`$ when all $`\hat h(P_i)\ge1/c`$ (Minkowski: $`\prod\hat h(P_i)\ll_r\operatorname{Reg}`$). Under BSD $`c_r/\operatorname{Reg}=\Omega\,\#\mathrm{Ш}\prod c_p/d^2`$. So the heuristic can hold only with $`C\ge\log(\Omega\,\#\mathrm{Ш}\prod c_p/d^2)-O(r)`$: the constant in the error term would carry the whole remaining BSD factor, and the inequality would be "upper side of BSD up to $`e^{C}`$" with $`C`$ unknown. The heuristic is dimensionally coherent, but the paper gives no support for it: the approach of $`T_L`$ to $`r`$ is governed by $`N`$ and the zeros (item 3), and the paper's translations do not see heights.

## 2. Q2: lattice sensitivity

### 2.1 Only $`\Gamma\otimes\mathbb R`$, and only an orthonormal frame. PROVED by reading.

* III 619: "Fix $`r_{\rm alg}`$ rational points independent modulo torsion." III 1558–1560: "lifts $`P_1,\dots,P_{r_{\rm alg}}`$ of a basis modulo torsion. Write $`\Gamma=\sum_i\mathbb ZP_i`$. At each resolution we shall approximate an orthogonal family in $`\Gamma\otimes\mathbb R`$ by division points."
* (3.5) and III 1842–1846: the Gram matrix of the labels $`y_i`$ is $`h_*I`$ up to a negligible error, because "the pairing is positive definite on $`\Gamma\otimes\mathbb R`$ […] so we can orthonormalize the chosen basis. We multiply the resulting coordinate vectors by $`M\sqrt{h_*}`$, round their entries and divide the corresponding points by $`M`$."
* Def. 7.27 (III 23257–23265): "Fix a standard finite collection of labels $`y`$ with $`My\in\Gamma`$ […]. We take the free module over the dyadic rationals on these generators […] we obtain Euclidean images of the parameters by the Gram construction, dividing out the null directions." Thm 7.29: "$`P\mapsto h_P(F)`$ is a polynomial of degree at most two in the Euclidean images."

So the height estimates depend on the translating points only through their images in the Euclidean space $`\Gamma\otimes\mathbb R`$, and the frame used is orthonormal. The Gram matrix that enters is the identity. The regulator, the index of $`\Gamma`$ and the torsion subgroup do not appear.

### 2.2 Where rationality is used. PROVED by reading; three places.

1. Def. 4.2 (III 6076–6080): "On the branch $`\gamma\in\operatorname{Gal}(K/\mathbb Q)`$ define a permutation $`U`$ by applying the shear corresponding to $`\gamma^{-1}|E[M]`$ and then translating marker $`i`$ by $`\gamma^{-1}y_i-y_i`$ for every $`i`$. **These differences belong to $`E[M]`$ since each $`My_i`$ is rational.**" And: "The marker translations in $`U^j`$ account for the change of labels under Frobenius."
2. §5.4.2.1 (III 17577–17580): "we first apply the horizontal gate product […] with labels $`\gamma^{-1}y_i`$, keeping the shift $`(M/c_h)y_i`$ fixed. **Indeed, since $`My_i`$ is rational we have $`M\gamma^{-1}y_i=My_i=c_hz`$ for this shift $`z`$.** Thus […] the change of label amounts to a marker permutation."
3. §4.2.1 (III 6143–6145): "Since the horizontal base field is $`\mathbb Q`$, the weights of the horizontal places above a rational prime $`p`$ sum to one."

So rationality is used as Galois invariance of the class $`My_i`$: conjugates of a division point differ by $`M`$-torsion, which is absorbed by the marker characters. This is what makes the Frobenius recurrence (2.1) available at every prime of $`\mathbb Q`$. It is not used through the product formula for the points, a trace, or integrality. The invariant seen is $`(E(\overline{\mathbb Q})\otimes\mathbb R)^{\operatorname{Gal}}=E(\mathbb Q)\otimes\mathbb R`$.

### 2.3 If the translating points were required to be rational: nothing gains; the method does not run. PROVED from §4.1.1.

III 6039–6048: the translations are by multiples of $`z_i=(M/c)y_i`$, and
```math
\frac\eta n\hat h(jz_i)=\Bigl(\frac jB\Bigr)^2(1+o(1)),\qquad B=n^{5+o(1)}\ \text{(III 1826)} .
```
"Thus taking $`j`$ close to $`B`$ gives a step of unit rescaled height." Def. 7.27 requires $`|z|^2=\operatorname{st}(\eta\hat h(z)/n)<\infty`$. With $`n`$ infinite, every translating point has infinitesimal canonical height in the ordinary normalization, and the gains are coefficients of $`\varepsilon^2`$ as $`\varepsilon\to0`$. A non-torsion rational point has height bounded below by a standard positive number, so no rational translation is admissible. With $`M=1`$ the marker groups $`E[M]`$ are trivial and the bookkeeping of Def. 4.1–4.3 disappears, but so does the derivative. No step becomes sharper.

### 2.4 A subgroup of finite index. Nothing changes (UNVERIFIED as a universal claim, PROVED for every place I found).

I searched Chapters 3–7 for every occurrence of $`\Gamma`$, $`E(\mathbb Q)`$ and "rational" in this sense (III 1558–1559, 1637, 1835–1846, 2731, 6023, 6039–6048, 6079, 17579, 19665, 23258). In each, $`\Gamma`$ enters through $`M`$-division points with $`M`$ an infinite power of two, through $`\Gamma\otimes\mathbb Z[1/2]`$ (Def. 7.27), or through $`\Gamma\otimes\mathbb R`$. Chapter 2 asks only for independent points. Replacing $`\Gamma`$ by a subgroup of finite index, or $`E(\mathbb Q)`$ by $`nE(\mathbb Q)`$, leaves (3.5), Def. 4.2 and Def. 7.27 valid word for word. I did not read all 20,000 lines of Chapters 3–7, hence UNVERIFIED as a universal statement.

**Conclusion (fake-datum test).** Part I cannot see the regulator, the index, or torsion. It sees $`\dim E(\mathbb Q)\otimes\mathbb R`$. This is stronger than the statement in [`scale-integral.md`](scale-integral.md) §5b.

## 3. Q3: Part II quantitatively

### 3.1 What is stated. PROVED by reading.

* Thm 14.3(1) (III 42851–42856): "There are a fixed rational width $`W>0`$ and a sequence of good primes $`p\to\infty`$ and rates $`R\to\infty`$ with the following property. Simultaneously in all $`r_{\rm an}`$ real directions we can choose integers $`c_i`$ with $`|c_i|\ge R`$ and positive-rank subbundles of $`L_W(c_i)`$ […]. In particular $`\min_ic_i^2/R\to\infty`$." And III 42874: "In Part 1 we make no assertion about the fraction of the bundle occupied by a return."
* Thm 14.3(2) (III 42857–42873): "Fix a sufficiently large $`R`$, any good prime $`p`$ […]. For each positive integer $`n`$ there is $`0<\rho<10^{-4}`$ such that, for every sufficiently large prime $`q`$, […]. The threshold on $`R`$ depends only on the system and the curve. With these fixed we can take $`\rho`$ to depend only on $`p`$. The comparison then holds for every good $`q\ne p`$ with $`\rho\log q\ge2\cdot10^{-7}Rn`$, uniformly in the direction and the center."
* Thm 15.1 (III 45229–45232): "Suppose that $`a>0`$, that the three hypotheses above hold and that each $`R_i`$ is sufficiently large in terms of $`E`$. If $`\operatorname{Gram}(\mu_1,\dots,\mu_a)\succeq200a\operatorname{diag}(R_1,\dots,R_a)`$, then $`E(\mathbb Q)`$ contains $`a`$ points independent modulo torsion."
* Proof of Thm 1.3 (III 46020–46029): $`\mu_i=c_ie_i`$, "Choose a term far enough along the sequence […]".

**No statement in Chapters 13–15 mentions a canonical height** (search of III 26119–46020 for "canonical height", "Néron", "height pairing", "bounded height": no hit). Cor. 16.9 (III 46207–46210) computes a basis by unbounded enumeration and says: "We give the details needed for termination, without estimating the running time." Verdict: an explicit height bound is **NOT IN THE PAPER**.

### 3.2 The bound one can read off (PROVED by me from Lemmas 15.13 and 15.14 as stated; the paper does not state it)

Lemma 15.13 (III 45689–45696): for an integer $`b\ge2`$ and a finite set $`\mathcal P`$ of primes, with $`S=\sum_{q\in\mathcal P}\frac{\log q}q`$ and $`h=b\prod_{q\in\mathcal P}q`$, there is a nonzero integral binary form $`F`$ of degree $`h`$ with $`\log\|F\|_{\rm coeff}\le2hS/b^2`$ satisfying the congruences (15.9). In Lemma 15.14 the point $`P_*`$ is a zero of $`F(P(z))`$, $`P`$ the degree-two Weierstrass pencil ("The divisor of $`F(P(z))`$ […] Assign to each distinct zero $`P'`$ the thickness […]", III 45786–45792), and $`P_*\in E(\mathbb Q)`$ by Lemma 15.15. A rational root $`(u:v)`$ of an integral form satisfies $`\max(|u|,|v|)\le\sqrt{h+1}\,\|F\|_{\rm coeff}`$ (Gauss, Landau). With the paper's $`|\hat h-\frac12h_x|\le C_E^{\rm dup}/6`$ (III 46246–46249; $`C_E^{\rm dup}`$ the computable duplication constant),
```math
\hat h(P_*)\ \le\ \frac{hS}{b^2}+\frac14\log(h+1)+\frac{C_E^{\rm dup}}6,\qquad h=b\prod_{q\in\mathcal P}q .
```
The set $`\mathcal P`$ must satisfy (III 45766–45782) $`b\ge4n/\rho`$, every $`q\in\mathcal P`$ large enough for Lemma 15.12 and for the comparison ($`\rho\log q\ge2\cdot10^{-7}Rn`$), and $`2.92\,S/b^2>2(R+\|\mu\|^2)+C_E`$, with $`\|\mu\|^2=c_i^2\ge200\,r_{\rm an}R`$. Here $`C_E`$ is the constant of (15.11), which I did not trace.

Size: for primes in $`(q_0,X]`$, $`S\approx\log(X/q_0)`$, so $`\log X\gtrsim\log q_0+b^2(2R+2c_i^2+C_E)/2.92`$ and $`\log h\approx X`$. The bound for $`\hat h(P_*)`$ is doubly exponential in $`b^2(R+c_i^2)\ge1.6\cdot10^9\,n^2(R+c_i^2)`$.

### 3.3 The ineffective steps

1. **The system** of Thm 13.6 (extension of Thm 12.1): the $`r_{\rm an}`$ orthonormal directions are obtained from ranks of Gram matrices in a limiting category (III Def. 8.34, line 26881: "Fix a countably incomplete ultrafilter $`U`$. […] Its Serre quotient by the objects of limiting rank zero is the rank ultraproduct"). No finite scale is attached to a direction.
2. **Recurrence**, Thm 14.3(1): existence of a sequence $`(p,R,c_i)`$. The mechanism is the packing theorem [34, Thm 4.4] applied to subset sums (III 42876–42887). That theorem is quantitative in the number of endpoints ($`d\le(2+10/P)H/\log N`$), but the dependence of $`p`$ and $`R`$ on the data of the system is not stated.
3. **Comparison**, Thm 14.3(2): the threshold for $`q`$ is explicit once $`\rho`$, $`R`$, $`n`$ are known ($`\rho\log q\ge2\cdot10^{-7}Rn`$). But $`\rho`$ "depends only on $`p`$" with no formula, and the threshold for $`R`$ "depends only on the system and the curve". Neither is given.
4. **Extraction**, Lemmas 15.12, 15.14: "For every sufficiently large prime $`q`$ and then all" sufficiently large $`N`$ (III 45608). Given 1–3 and these thresholds the step is explicit (the inequality for $`S`$ above).

There is no relation in the paper between the lengths $`c_i`$, or the heights of the points found, and any analytic datum of $`E`$ other than $`r_{\rm an}`$. The quantity $`c_r`$ does not occur in Part II. Its only analytic input is [36, Thm 1.10] (energy $`\to r|q|^2`$), which contains the order of vanishing and no leading coefficient.

## 4. Q4: "BSD up to a bounded factor"

Write $`M_E=c_rd^2/(\Omega\operatorname{Reg}\prod c_p)`$ (so BSD says $`M_E=\#\mathrm{Ш}`$).

**A caveat on the question (PROVED, trivial).** For one curve with $`r_{\rm alg}=r_{\rm an}`$, $`M_E`$ is a positive real number, so $`1/C(E)\le M_E\le C(E)`$ holds with $`C(E)=\max(M_E,1/M_E)`$. The statement has content only if $`C(E)`$ is an explicit function of simple invariants such as $`N`$. An absolute $`C`$ is impossible on the upper side under BSD if $`\#\mathrm{Ш}`$ is unbounded in the family considered (Cassels 1964 proved $`\mathrm{Ш}[3]`$ unbounded over all curves; cited from memory, and I did not check the restriction to rank $`\ge2`$; UNVERIFIED).

**Upper side, $`M_E\le C(E)`$, i.e. $`c_r\le C\,\Omega\operatorname{Reg}\prod c_p/d^2`$.**
* From the paper: **does not follow.** Part I is blind to $`\operatorname{Reg}`$ (§2), and (F) cannot be integrated (§1.5).
* Classically, a weak explicit form holds without the paper (standard facts cited from memory, exponents UNVERIFIED): $`c_r\ll_\varepsilon N^{1/4+\varepsilon}(\log N)^r`$ by convexity and Cauchy's formula; $`\operatorname{Reg}\ge(\lambda_1/\gamma_r)^r`$ by Hermite, with $`\lambda_1`$ the minimal height of a non-torsion point, for which explicit lower bounds in terms of $`E`$ exist (Masser; Hindry–Silverman; Petsche); $`\prod c_p\ge1`$, $`d\le16`$ (Mazur), and $`\Omega`$ has an explicit lower bound in terms of a minimal model (in terms of $`N`$ alone only through effective Szpiro-type bounds). So a finite-scale Part I could at best reprove something already known in this weak form, with $`C`$ a function of the model.

**Lower side, $`M_E\ge1/C(E)`$, i.e. $`\operatorname{Reg}\le C\,c_rd^2/(\Omega\prod c_p)`$.**
* Under BSD this holds with $`C=1`$; it is the statement $`\#\mathrm{Ш}\ge1`$.
* It implies an explicit upper bound for $`\operatorname{Reg}`$, hence for the heights of a basis (Minkowski): effective Mordell–Weil. For $`r\ge2`$ this is open.
* From the paper: **does not follow.** Part II gives existence of independent points with no height statement (§3.1), and the bound of §3.2 has ineffective parameters and no $`c_r`$ in it.

**What is missing, exactly.**
1. For the upper side from Part I: a row estimate at finite displacement, in which translation by an actual lattice vector $`v`$ costs $`\hat h(v)`$ and the admissible $`v`$ are limited by $`L`$; and constants uniform as $`\lambda\to\infty`$. The paper's row estimate (Lemma 7.13, Cor. 7.32: "the quadratic part of shifted height is $`v\operatorname{Tr}(PCP^\top)`$") is infinitesimal.
2. For the lower side from Part II: effective versions of steps 1–3 of §3.3, and a link between the return lengths and $`c_r`$. The second is absent in kind, not only in constants: Part II never uses more than the integer $`r_{\rm an}`$.
3. For either side: an inequality for $`T_L`$ sharp to $`o(1/L)`$ after integration (§1.5, item 3).

Verdict: **neither side follows.** No conditional theorem "BSD up to a bounded factor" can be extracted from the December rank paper as written.

## 5. Q5: exactness by tensor powers (speculative)

First a correction of the rate. Normalize the height so that $`\hat h(P)=\langle P,P\rangle`$ for the pairing whose Gram determinant is $`\operatorname{Reg}`$ (twice Silverman's $`\hat h`$). For $`\Theta(s)=\sum_{P\in E(\mathbb Q)}e^{-s\hat h(P)}`$, the number of $`N`$-tuples with $`\sum\hat h(P_i)\le Nx`$ is at most $`e^{sNx}\Theta(s)^N`$ for every $`s>0`$ (Chernoff), and by Cramér's theorem the rate is
```math
\Phi(x)=\inf_{s>0}\bigl(sx+\log\Theta(s)\bigr),
```
an infimum, not a supremum. As $`x\to\infty`$, $`\Phi(x)=\tfrac r2\log(2\pi ex/r)+\log\bigl(d/\sqrt{\operatorname{Reg}}\bigr)+o(1)`$ (PROVED, from $`\Theta(s)\sim d(\pi/s)^{r/2}/\sqrt{\operatorname{Reg}}`$). So $`d/\sqrt{\operatorname{Reg}}`$ is an exponential rate, which is the kind of quantity an asymptotic-spectrum method computes exactly. The idea is coherent. I think the answer is nevertheless **no**, for three reasons.

1. **The paper's functionals do not see which vectors are rational (PROVED by reading, §2.1).** Heights and energies of translated flags are quadratic polynomials in the Euclidean images of the translation vectors (Thm 7.29), and the admissible vectors form the dyadic hull $`\Gamma\otimes\mathbb Z[1/2]`$, dense in $`\Gamma\otimes\mathbb R`$, at infinitesimal height (Def. 7.27). In that hull the number of distinct vectors below any height is infinite. A count of rational vectors would need a functional that is discontinuous on $`\Gamma\otimes\mathbb R`$. The fake-datum test (replace $`\Gamma`$ by $`n\Gamma`$) fails for every quantity in Chapters 4–7.
2. **The packing theorems bound metric entropy or normalized length, not lattice points.** [34, Thm 4.4]: among $`N`$ flags satisfying the moment hypotheses, two are at distance $`\le(2+10/P)H/\log N`$ in every register. This says that at most $`\exp(O(H/\delta))`$ flags are pairwise $`\delta`$-separated. Applied to translates, where distance is Euclidean distance of translation vectors, it bounds the number of $`\delta`$-separated vectors in a region. For a lattice, such a bound is governed by the minimum $`\lambda_1`$, not by the covolume: it loses $`\prod_i(\lambda_i/\lambda_1)`$ and a sphere-packing constant, each raised to the power $`N`$. [34, Thm 17.5]: "The length of the packed cut is the mean of the lengths of the individual cuts", a statement about normalized ranks. [34, Thm 18.5] constructs intervals with length and degree bounds. None counts points.
3. **Dimension counts give the wrong base (HEURISTIC, standard).** Where distinct points do become independent conditions (III Def. 13.1: dual jets at $`P\ne Q`$ of orders $`k,l`$ with $`k+l<b`$ meet in zero), the count is linear in the degree: at most $`b/k`$ points. On $`E^N`$ this gives $`(b/k)^N`$, with $`b/k`$ a parameter of the construction. Tying $`b/k`$ to the height bound $`x`$ by a slope inequality is the classical interpolation-determinant method, whose output for points of an abelian variety is the gap principle: constants like $`7^r`$, not $`d/\sqrt{\operatorname{Reg}}`$.

A further structural point (PROVED given BSD as a hypothesis for orientation only). An upper bound $`d^2/\operatorname{Reg}\le K\cdot\Omega\prod c_p/c_r`$ computed from prime data must have $`K\ge\#\mathrm{Ш}`$. So no upper bound for the point count in terms of $`L`$-function data alone can be both correct and sharp; what local data bound from above is points times $`\mathrm{Ш}`$ (Selmer-type objects). The $`\mathrm{Ш}`$-free direction is the lower bound $`d^2/\operatorname{Reg}\ge\Omega\prod c_p/c_r`$ (that is, $`M_E\ge1`$), which requires producing points at the exact exponential rate. That is Part II's direction, where the paper produces $`r`$ points, not a rate.

## 6. Status

* PROVED by the paper as read: (3.1)–(3.3), the mean formula, the uniformity in the layout; the use of $`\Gamma\otimes\mathbb R`$, dyadic division and the two uses of rationality; Thms 14.3, 15.1 as existence statements.
* NOT IN THE PAPER: explicit constants or thresholds anywhere in Part I; uniformity in $`\lambda`$; an $`L`$-dependent $`m`$; any height bound in Part II; any occurrence of $`c_r`$, $`\operatorname{Reg}`$, $`\Omega`$, $`c_p`$, torsion order or $`\mathrm{Ш}`$ in the rank argument.
* PROVED by me: the relation of $`E_{\rm layout}Q`$ to $`T_L`$; the non-integrability of (F); the bound of §3.2; the asymptotics of $`\Phi`$.
* UNVERIFIED: that no hidden use of saturation occurs in the unread parts of Chapters 3–7; the classical citations in §4.
* OPEN: both sides of "BSD up to a bounded factor" with explicit $`C(N)`$ beyond the classical weak upper side; strong BSD.

**Next step I would recommend.** Stop looking for $`c_r`$ in the rank paper's inequalities: Part I is invariant under $`\Gamma\mapsto n\Gamma`$ and Part II uses only the integer $`r`$. The one concrete lead from this reading is §2.2: the paper's only arithmetic handle on rationality is the Galois action on $`M`$-division points through the marker characters of $`E[M]`$ (Def. 4.2), at finite $`M`$ this is the Kummer map $`E(\mathbb Q)/M\to H^1(\mathbb Q,E[M])`$. A version of the row estimate at finite $`M`$, keeping the marker characters instead of sending $`M\to\infty`$, is the only place where $`E(\mathbb Q)/M`$, and with it the Selmer group and $`\mathrm{Ш}[M]`$, could enter the height comparison. Whether the estimates of Chapter 3 survive at finite $`M`$ is exactly the question the paper avoids ("We must compare heights before letting the denominators grow", III 624–626).
