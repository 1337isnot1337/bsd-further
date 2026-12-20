# Check of the spectral modes

This review uses the December 19 version of [`modes.md`](modes.md).

Sources read for this audit (targeted passages only):

* I = [rh-sym PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf): Def. 6.27–6.28, Def. 10.10, Def. 10.16–10.17, Thm 10.19, Def. 11.1–11.3, Thm 11.4, Lemma 11.9, Def. 11.10, Lemma 11.11 with proof, "Subdivision of ordered profiles", §12.1 (proof of Thm 11.4).
* III = [bsd-rank / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex): lines 44290–44560 (definitions), 44651–44825 (Thm 8.1), 45070–45275 (rank category, rank ultraproduct), 45796–45950 (Prop. 8.6), 46284–46560 (Lemmas 8.7, 8.8), 46652–46930 (Lemma 8.9, Prop. 8.10 with proof), 46925–47112 (Prop. 8.11 with proof, rescaling), 47115–47395 (Lemma 8.12 with proof), 47395–47850 (§§8.12–8.14).
* [`spectral.md`](spectral.md) §§1–3, [`exact-energy.md`](exact-energy.md) (mine).

Verdict vocabulary, in this review: **PROVED** (I re-derived it from the cited statements), **CONDITIONAL** (follows if named source statements hold as the note reads them), **UNVERIFIED** (extends a source proof in a way I could not fully check), **WRONG**.

The sources I and III are unrefereed and machine-generated. "CONDITIONAL on X" below never means that X is established.

## 0. Bottom line

1. **I found no WRONG step in §§1–10.** Every algebraic and analytic computation that can be checked without the geometric system checks out (several by exact arithmetic or numerics, §13).
2. **Equation (1) is not proved.** It is CONDITIONAL on I (including its Riemann hypotheses for $`\zeta`$ and $`L(E,s)`$), on [`spectral.md`](spectral.md) (1) and (3), and on formula (4). Formula (4) and the integral identity (5) are obtained by re-running five proofs of III (Prop. 8.10, Prop. 8.11, Lemma 8.12, §8.12–§8.13, §8.14) with changed inputs. I checked every place in those proofs where a single mode, a wave of length $`\ge1`$, or the estimate III (8.2) is used, and each is handled correctly by [`modes.md`](modes.md). I did not re-derive the III proofs themselves. Verdict for (4), (5): **UNVERIFIED, no failing step found.**
3. **Nothing in [`modes.md`](modes.md) is integral.** Every "rank" is a normalized rank (a real number) in a limiting category. See §11.
4. **No arithmetic enters.** Granting everything, $`{\cal V}(a,s)`$ is a function of the zeros of $`\Lambda(E,\cdot)`$ alone. (1) is the paired Hadamard product written as a limit of normalized ranks. It does not touch $`\operatorname{Reg}`$, $`\#\mathrm{Ш}`$, $`\Omega`$, $`c_p`$ or torsion, and [`modes.md`](modes.md) says so itself (preamble, §7). Strong BSD is not advanced by (1) unless the same volumes are computed on an arithmetic model. That step is OPEN.

| [`modes.md`](modes.md) | Claim | Verdict |
|---|---|---|
| §1 | estimate (2), both sides, uniform in excess width | **CONDITIONAL** (re-derived; inputs listed in §1) |
| §2 | estimate (3) | **PROVED** (given the definitions of $`\eta`$, $`Q`$; constant depends on $`S`$) |
| §3 | centered volumes exist, order independent, Lipschitz in the norm; constants independent of the number of modes; extension to the norm completion | **CONDITIONAL** on (2), (3) and on the proof of III Prop. 8.10 with Lemma 8.8, (8.17), (8.20) |
| §3 | scaling phase $`\sqrt c\,e^{i\nu\log c}`$ | **PROVED** from III 47095–47111 and the translation rule of §1 |
| §4 | algebra: $`n=1`$, $`n=2`$, dependence on weighted diagonal only, Schur step $`F_{\rm aug}=tF-\partial_{[x]}F`$ | **PROVED** (hand and exact arithmetic) |
| §4 | moving probe (multi-mode Prop. 8.11), bound $`O((\log t_0)^{-1/6})`$ | **CONDITIONAL** on (2), (3), III Lemmas 8.8, 8.9 |
| §4 | identity (5), including the phase/recurrence step | **UNVERIFIED**, no failing step found |
| §4 | formula (4) | **UNVERIFIED**, no failing step found |
| §5 | $`{\cal N}(g)=\sum r_\nu\vert \widehat g(\nu)\vert ^2`$, $`\kappa`$, $`q_\nu`$, recurrent-shift profiles, $`V_n`$ well defined | **CONDITIONAL** on [`spectral.md`](spectral.md) (3) and §3 |
| §6 | $`V_n=\sum_b \frac{n(n-1)\cdots(n-b+1)}{n^b}e_b`$ | **CONDITIONAL** on (4) (algebra PROVED) |
| §6 | $`\prod_{\nu\ge0}(1+q_\nu)^{r_\nu}=(\Lambda(E,1+s)/\Lambda(E,1+a))^2`$; bound (6) | **PROVED** (given RH for $`L(E,s)`$ and modularity) |
| §6 | equation (1) | **CONDITIONAL** on (4), §3, §5 |
| §7 | limit formula for $`C_E^{-2}`$ | **PROVED** given (1) |
| §8 | projector algebra, $`\widehat B_R`$, $`\kappa'`$, (7) | algebra **PROVED**; restricted determinant rule **UNVERIFIED** (same status as (4)) |
| §9 | integral identity, unsquared ratio | identity **PROVED**; consequence **CONDITIONAL** on (4) |
| §10 | (8) | **CONDITIONAL** on the restricted rule; second equality PROVED |
| §10 | (9) and the table | **PROVED** (unconditional Mellin estimate); three table rows reproduced |

## 1. Section 1, estimate (2)

**Claim.** $`\|Q\|^2\le E(P)\le\|Q\|^2+C_E\eta(P)^2`$ for sums of step profiles (pieces of any length, overlapping allowed), uniformly in the excess width.

**Verdict: CONDITIONAL**, on I Lemma 11.9 (11.4), I Lemma 11.11 ((11.5), nonnegativity, homogeneity and subadditivity of $`A`$ on a short band), I (12.1), the explicit formula for $`\zeta`$ and $`L(E,s)`$ with all zeros on the central line (I Thm 1.1 and the scalar result used in I Lemma 11.13), and [`spectral.md`](spectral.md) (1) for the lower bound. I re-derived the upper bound from these. Details:

*Upper bound.* (11.4) with $`P=0`$, averaged over right translation by $`1,i,j,ij`$, plus $`\mu\nu`$, gives for every $`w>\mu(P)`$
```math
E_w(P)\le S(P)+\sum_I\xi(P_I),\qquad S=\mu\nu-R_{\rm av}\ \text{as in (12.1)},
```
with $`I`$ the boxes of length $`h`$. This is exactly the step used in the proof of I Thm 11.4 ("We now apply (11.4) starting from zero…"). It is uniform in $`w`$ because (11.4) holds for every $`w>\mu`$.

* *Interval costs.* $`\xi(P_I)\le A(P_I^2)`$ (I, after Def. 11.10). Expand $`P_I^2`$ over pairs of pieces meeting the box. Each term is (product of the two heights) $`\times 1_J R^{-1}H`$ with $`|J|\le h`$ and $`H`$ a polynomial of degree $`\le2`$ with values in $`[1/4,9/4]`$, because every piece has $`a_0\ge8|f|`$. (11.5), degree-one homogeneity and subadditivity give $`A(P_I^2)\le C_{E,h}\,b_j^2`$. This is the argument "following (11.5)" in I, and it uses nothing about the length of a piece. So $`b_j`$ = sum of heights, without length factors, is the right quantity. PROVED from (11.5).
* *A citation that needs care.* I Def. 11.2 requires a wave to have length $`L\ge1`$, and (11.6) is stated for sums of waves. The pieces of [`modes.md`](modes.md) are shorter than 1, so (11.6) and "In particular $`Q`$ is regular" do not apply as stated. What applies is (11.5) plus the two lines after it. Regularity (I Def. 10.17: $`h_w(P)<\infty`$ for some $`w>\mu`$) then follows as in I: each $`P_I`$ has $`\xi(P_I)\le A(P_I^2)<\infty`$, and $`P`$ is the maximum of the $`P_I`$ almost everywhere. [`spectral.md`](spectral.md) §1 states this correctly. [`modes.md`](modes.md) §1 cites "(11.5) applied to all pairwise intersections", which is right.
* *$`S(P)`$.* (12.1) is an identity for step data, valid for pieces of any length. With the prime terms restricted and weighted as in (12.1), the explicit formula (my [`exact-energy.md`](exact-energy.md) Prop. 2.1, Thm 3.1) gives
```math
S(P)= B_0(a_0)+\|Q\|^2+A(P)+\mathrm{Bad}(P),\qquad B_0=\tfrac12\sum_{u\in Z_0}|\widehat a_0(u)|^2 .
```
 Here $`A=A_0[a_0]+A_E[f]`$ with $`A_E[f]=2(\gamma-\log\alpha)\|f\|_2^2-\tfrac12\iint(f(x)-f(y))^2/(e^{|x-y|}-1)`$ and the analogous $`A_0`$. Both double integrals enter with a minus sign, so $`A\le C_E\|a_0\|_2^2`$ at once. $`\mathrm{Bad}\le C_E\|a_0\|_2^2`$ (finitely many primes and weights $`1-\omega_p\le1/p`$). Finally $`a_0\le b_j`$ on box $`j`$, so $`\|a_0\|_2^2\le h\sum b_j^2`$. The four-corner argument in [`modes.md`](modes.md) reaches the same bound by a longer route. Both are fine.
* Total: $`E_w(P)\le\|Q\|^2+B_0+C_{E,h}\sum_jb_j^2\le\|Q\|^2+C_E\eta(P)^2`$. The constant depends on $`E`$ and $`h`$ only, not on $`P`$, the number of pieces, or any set of modes.

*Lower bound.* $`E_w(P)\ge{\cal B}(P)\ge\sum_{Z_E}\|\widehat f(u)\|^2=\|Q\|^2`$ is [`spectral.md`](spectral.md) (1). The last equality holds because $`f`$ is real, so the ordinates $`\pm\nu`$ contribute equally, which is what the weights $`r_\nu`$ encode. I re-read [`spectral.md`](spectral.md) §§1–2: the cancellation multipliers are correct (the averages tend to $`-1`$ at the centre and at the selected ordinates, to $`0`$ elsewhere, and the scalar multiplier satisfies $`A_j\ge|B_j|`$); the proof is the proof of the lower bound of I Thm 11.4 with more frequencies. It needs the same short-piece extension of Lemma 11.11 as above, and $`E\ge0`$ for a profile of exponentially large comass, as I's own proof does. CONDITIONAL on I Lemma 11.9 and $`E\ge0`$ (I Thm 10.19).

*Subadditivity of $`\eta`$ and translations.* PROVED (norms; a translation moves each piece across at most one box boundary).

**Reconciliation with [`exact-energy.md`](exact-energy.md).** There is no conflict. [`exact-energy.md`](exact-energy.md) Prop. 3.3 says that the source upper bound exceeds $`{\cal B}`$ by at least $`A^{\rm off}(P)+\mathrm{Bad}(P)>0`$. In (2) this excess sits inside $`C_E\eta^2`$: $`A^{\rm off}+\mathrm{Bad}\le C_h\|a_0\|_2^2\le C_E\eta^2`$, with the box mesh $`h`$ fixed. (2) is an inequality with a non-sharp constant, and it is not an identity at any finite scale. It pins the energy only along sequences with $`\eta\to0`$. All exact statements of [`modes.md`](modes.md) are of that limiting kind. Note also that $`E\ge{\cal B}\ge\|Q\|^2+B_0`$, so the term $`B_0`$ in $`\eta^2`$ cannot be dropped.

## 2. Section 2, estimate (3)

**Verdict: PROVED** (elementary Fourier analysis, given the definitions; the implied constant depends on $`E`$ and $`S`$). I re-derived each count:

* admissibility $`a_0\ge8|f|`$ from $`b\ge8(|q_0|+2\sum|q_\nu|)`$;
* $`Q_\nu=q_\nu+O_{E,S}(b/L)`$ in the full norm before stepping (cross terms $`\le2|q|/(L|u-\nu'|)`$, and $`\sum_{u\ne\nu'}r_u|u-\nu'|^{-2}<\infty`$);
* step error: $`L^1`$ norm $`O_S(bL^{-1/4})`$, variation $`O_S(b)`$; with $`N(T)\ll T\log 2T`$ and $`T=L^{1/4}`$ the squared norm is $`O(b^2L^{-1/4}\log 2L)`$;
* $`b_j\ll bhL^{-3/4}`$ on $`L/h`$ boxes, so $`\|(b_j)\|_2\ll bL^{-1/4}`$; zeta part $`O(b/L)`$.

The true rate is $`bL^{-1/8}\sqrt{\log L}`$, which is better than the stated $`L^{-1/12}`$. The target is position independent because $`f`$ is defined with absolute phase $`e^{-i\nu t}`$. This is what §3 needs.

## 3. Section 3, centered volumes

**Verdict: CONDITIONAL** on (2), (3), III Lemma 8.8 ((8.26), stated for any added profile with $`E(P,t)`$ finite), III Prop. 8.6 ((8.17), (8.20)), deletion, and the proof of III Prop. 8.10 being correct as written.

* III Prop. 8.10 is *stated* for centering sequences of waves ($`\sum\delta\to0`$). [`modes.md`](modes.md) does not use the statement. It re-runs the proof for sequences with $`\eta\to0`$. So the proposition is used outside its stated hypotheses but, as far as I can see, inside what its proof needs.
* (8.35): its derivation uses only (8.26) and "energy at every positive width $`\le p^2`$" (III: "By (8.2) its energy at every positive width is at most $`p^2`$"). With $`p=(\|Q\|^2+C_E\eta^2)^{1/2}`$ this is (2). Used inside hypotheses.
* Zero-limit case: uses (8.35), forward comass $`\to0`$, (8.17), (8.20), deletion and induction. Nothing specific to waves or to one mode.
* General case and (8.36): needs, on each forward edge, a profile $`B'`$ with $`Q(B')\to-Q`$, $`\eta(B')\to0`$, comass $`\to0`$. (3) supplies it on a window far to the left, and (2) applies to the overlapping sum because $`Q`$ is linear and $`\eta`$ subadditive.
* **"Constants independent of the number of modes": justified** for the Lipschitz and secant constants. They come from $`2|B_0|H^{n-1}p`$ and $`C_E`$, and $`p`$ is the single scalar norm. The constant in (3) does depend on $`S`$, but (3) is only used at fixed finite $`S`$ with $`L\to\infty`$ chosen afterwards.
* Extension to the norm completion: sound. For a limit vector in the weighted $`\ell^2`$ completion, truncate to finite $`S_m`$, take the (3)-profile with $`L=L(m)`$ large. The amplitude $`b`$ is governed by the unweighted $`\ell^1`$ norm of the truncation and may grow with $`m`$; this is harmless because $`L`$ and the window position are chosen after $`b`$.
* Scaling: III 47095–47111 translates outgoing profiles by $`(\log c,1)`$. By the translation rule of §1 the coordinate $`\nu`$ acquires $`\sqrt c\,e^{i\nu\log c}`$, and by reversal the incoming edges acquire the conjugate phase, so a common scaling of both ends gives the real factor $`c`$. PROVED from the cited rule.

## 4. Section 4, the simultaneous determinant formula

### 4.1 Algebra. PROVED.

* $`n=1`$: $`[z_1]\prod_\nu(1+z_1(D_\nu)_{11})^{r_\nu}=\sum r_\nu(D_\nu)_{11}=k_1`$. Matches the one-vertex volume.
* $`n=2`$: modulo $`z_i^2`$, $`\log\det(I+\operatorname{diag}(z)D_\nu)=z_1a_\nu+z_2b_\nu-z_1z_2|q_\nu|^2`$. Summing with weights and exponentiating, $`F=k_1k_2-\sum_\nu r_\nu|(D_\nu)_{12}|^2`$. For $`S=\{0\}`$ this is III's $`k_1k_2-r_{\rm an}|D_{12}|^2`$ (after (8.46)), i.e. the limiting dimension $`w_1w_2-r|q|^2`$ of III (8.0).
* $`F`$ depends on the diagonals only through $`k_i=\sum r_\nu(D_\nu)_{ii}`$: changing $`(D_\nu)_{ii}`$ by $`\epsilon_\nu`$ multiplies the $`\nu`$-factor by $`1+r_\nu z_i\epsilon_\nu`$ modulo $`z_i^2`$.
* Schur step: $`\det(I+\operatorname{diag}(z,v)D_\nu[x_\nu,t_\nu])=(1+vt_\nu)\det(I+\operatorname{diag}(z)(D_\nu-v[x_\nu]/(1+vt_\nu)))`$. Modulo $`v^2`$ the product over $`\nu`$ is $`(1+vt)\bigl(\prod G_\nu^{r_\nu}-v\,\partial_{[x]}\prod G_\nu^{r_\nu}\bigr)`$ with $`t=\sum r_\nu t_\nu`$. Hence $`F_{\rm aug}=tF-\partial_{[x]}F`$.
* All four statements were also checked in exact rational arithmetic for $`n=2,3,4`$ and three modes (§13).

*Remark (PROVED, not in [`modes.md`](modes.md)).* For $`n=2`$ a decomposition with all $`D_\nu\ge0`$ exists if and only if $`k_1k_2\ge(\sum_\nu r_\nu|q_\nu|)^2`$ (Cauchy–Schwarz). So (4) is claimed on a cone strictly smaller than $`\{k_1k_2\ge\|Q\|^2\}`$, and with infinitely many modes it needs $`\sum r_\nu|q_\nu|<\infty`$. For one mode this is III's own restriction $`k_1k_2\ge r^2|q|^2`$. The vectors used in §§5–10 satisfy it.

### 4.2 The moving probe (multi-mode Prop. 8.11). CONDITIONAL on (2), (3), III Lemmas 8.8, 8.9.

* (8.37) and the Lipschitz bound for $`\sqrt{R_t}`$: derived in III from (8.26), the deletion slope and monotonicity. With the new $`p`$ the bound is Lipschitz in the weighted norm, on the complexified coordinates as well.
* Replacement of incident profiles: uses the zero-limit case of centering (§3) and (8.37). Fine.
* Averaging over widths: III Lemma 8.9 (8.33) is stated for arbitrary "additions to the profiles on the probe edges" with disjoint supports, so (3)-profiles are allowed. The mass and comass bounds ($`O(t^{0.95}/\log t)`$ at the probe, $`O(t^{-0.8})`$ at the base) depend only on the scalar envelope. The combined profile "long profile plus its opposite on a window of length $`0.1\log t`$" has $`\|Q\|+\eta\ll_{E,S}b(\log t)^{-1/12}`$, so its energy is $`O((\log t)^{-1/6})`$ by (2), and $`{\cal L}',{\cal L}''=O(V_{-S}(\log t)^{-1/6})`$. Over steps $`t\mapsto t^{1.3}`$ this is a geometric series in $`(\log t)^{-1/6}`$: total $`O((\log t_0)^{-1/6})`$. The double-difference term is unchanged. Re-derived.

### 4.3 The integral identity (5). UNVERIFIED, no failing step found.

What I checked against the proof of III Lemma 8.12, line by line:

* III Lemma 8.7 is stated for lower semicontinuous profiles whose kernels have finite degree; regular step profiles qualify (regularity as in §1 above). The subdivision argument of I §11.2 uses only regularity, maxima and minima.
* Admissibility of the shrunk translated profiles needs compact containment, obtained by trimming each open piece; the trimming errors claimed in [`modes.md`](modes.md) are right.
* Coordinates of the new base edge: $`Q_\nu((\check P_j)_z)=Q_\nu(P_j)^\dagger e^{(1/2+i\nu)t}\gamma`$ exactly, for every $`\nu`$. Integrating against the added profile gives $`p_{j,\nu}\Delta p_{i,\nu}^\dagger`$ with no cross-frequency term, because the same exponential defines $`Q_\nu`$ of the added profile.
* (8.42) is a structural identity; III then inserts (8.2), and here (2) and (3) give the diagonal increment $`\sum_\nu r_\nu|x_{i,\nu}|^2+O_{S,x}(L^{-1/12})`$. This matches $`\partial_{[x]}`$ of the weighted diagonal.
* Histories are centering in the sense of §3: $`\eta`$ and the error outside $`S`$ are bounded by (3) times the total added amplitude, which stays bounded.
* **Phases and the recurrence step: sound.** Scaling the base by $`\epsilon`$ and the probe by $`1/\epsilon`$ leaves base edges unchanged and multiplies the $`\nu`$-coordinate of each probe edge by $`e^{\pm2i\nu\log\epsilon}`$ (same rule as in §3). In III the initial probe width $`t`$ and the waves are fixed by $`L,x`$ and the sign, and $`\epsilon=tc/N`$ is the same at every step. All of III's requirements on $`N`$ are of the form "for all sufficiently large $`N`$", so $`N`$ may be restricted to $`N_j=\operatorname{round}(tc\,e^{R_j})`$. Then $`\log\epsilon=-R_j+O(e^{-R_j})`$, and simultaneous recurrence on the finite torus gives $`R_j\to\infty`$ with all phases $`\to1`$. The loss at the rotated column is compared with the loss at $`x`$ by the Lipschitz bound of 4.2, uniformly in the probe width.
* The two integral inequalities (III 47345–47395) then go through as written, with "$`-\eta I`$" read as a small decrease of the base widths.

What I did not do: re-derive III Lemma 8.7, Prop. 8.6 and Prop. 8.10 from their inputs, or certify that no further implicit use of one mode is hidden in passages I read but did not rework (in particular the admissibility observation before Lemma 8.7 and the capacity estimates of §8.13). Hence UNVERIFIED.

### 4.4 Left derivatives. CONDITIONAL on (5).

(8.44) is proved by disjoint cells, modularity, deletion and centering; nothing depends on modes. Monotonicity and the identification of $`R(D,x)`$ with the left derivative follow as in III §8.12. Every tuple of positive semidefinite matrices is a sum of directions $`[x]`$ with $`x`$ supported in one component.

### 4.5 Propagation. CONDITIONAL on (5), (8.44), (8.45) in the multi-mode setting.

I re-ran III §8.14 on tuples:

* $`g=-\Delta(V-F)\ge0`$ and $`h\to0`$ as $`k_x\to\infty`$ use the secant bound, induction, the left derivative and the Schur step of 4.1.
* Size two: (8.45) with $`V_{-x}(T)=Tk_y-\|q_y\|^2+o(1)`$ and the two-vertex polynomial gives $`\partial^-_{[q]}g\le(\|q_y\|^2/k_y)\,g`$. I re-derived this.
* Leaf step, two-index step and the general step work component by component, with "neighbors" meaning coupled in some component and probe diagonals $`t/\sum r_\nu`$. The starting point (small scalar tuple) has $`V=F=\prod k_i`$.
* (8.45) itself (III §8.13) uses cell projections, thin regular profiles and regularity of the edge profile, which hold for step profiles. I read this proof but did not rework its capacity estimates.

### 4.6 Consistency observations (HEURISTIC, mine)

(4) and the "restricted rule" of §8 are both specializations of $`V=[z_1\cdots z_n]\prod_\nu\det_{\mathbb C}(I+(\operatorname{diag}(z)\otimes1_2)D_\nu)^{r_\nu/2}`$ with $`D_\nu`$ Hermitian over $`\mathbb H\otimes\mathbb C\cong M_2(\mathbb C)`$. This form has the right $`n=2`$ value $`k_1k_2-\sum r_\nu|q_\nu|^2`$ for complex coordinates and is invariant under the single-vertex phase scaling. So (4) is at least compatible with the symmetries of §3. This is a plausibility check, not evidence for the proof.

## 5. Section 5. CONDITIONAL on [`spectral.md`](spectral.md) (3) and §3.

* $`{\cal N}(g)={\cal G}(8|g|,g)-{\cal G}(8|g|,0)=\sum r_\nu|\widehat g(\nu)|^2`$: from $`{\cal G}={\cal B}`$; the scalar parts cancel.
* $`\widehat g(\nu)=\sqrt d/(a-i\nu)`$, $`\widehat h(\nu)=d/(a^2+\nu^2)=|\widehat g(\nu)|^2`$. PROVED. Convergence of the step approximations in the weighted norm: PROVED (bounded variation gives $`O((1+|u|)^{-1})`$, and $`\sum r_\nu/(1+\nu^2)<\infty`$).
* Recurrent shifts. The copies are disjoint ($`D=2j+2`$ exceeds the support width), $`a_0\ge8|f|`$ holds, forward comass is $`O_j(1/J)`$, box part of $`\eta`$ is $`O_{j,n}(\sqrt M/J)\to0`$, zeta part is $`O(1/J)`$ for the constant envelope. Return times to a neighbourhood of the identity in the closed subgroup generated by $`(e^{-i\nu D})_{\nu\in S_0}`$ are syndetic, so at least $`J=\lfloor M^{3/4}\rfloor`$ shifts $`\le M`$ have error below any tolerance once $`M`$ is large, and the averaged vector converges in norm by the triangle inequality. PROVED given the definitions. The remark that a recurrent scalar envelope could retain scalar zeros is correct.
* Existence of the limits in $`M`$ and $`j`$: from §3.

## 6. Section 6

* Rank-one determinant modulo $`z_i^2`$: $`\det(I+\operatorname{diag}(z)(d_\nu I+(q_\nu/n)\mathbf 1\mathbf 1^T))=e^{d_\nu Z}(1+q_\nu Z/n)`$. PROVED. Coefficient extraction gives $`V_n=\sum_b\frac{n!}{(n-b)!\,n^b}e_b`$. PROVED as algebra and confirmed by exact arithmetic for $`n=2,3,4`$; as a statement about volumes it is **CONDITIONAL on (4)**.
* Passage from finite $`S`$ to all modes: sound, given §3. The truncated edge vector converges in norm ($`\sum_{\nu\notin S}r_\nu q_\nu^2\to0`$), the widths $`1+\kappa_S/n`$ converge, the Lipschitz constants do not depend on $`S`$, and $`e_b^S\uparrow e_b\le\kappa^b/b!`$.
* **Identification with $`\Lambda`$. PROVED**, given that all zeros of $`\Lambda(E,1+z)`$ are $`z=\pm i\nu`$ with $`\nu`$ real (RH for $`L(E,s)`$, claimed in I) and modularity. $`\Lambda(E,1+z)`$ is entire of order one; its zeros are exactly the nontrivial zeros because $`\Gamma`$ has none and its poles cancel the trivial zeros. Pairing $`\pm\nu`$ gives a convergent product since $`\sum m_\nu/\nu^2<\infty`$ (zero density $`\sim\log T`$); the unpaired product does not converge, so the pairing is needed. The functional equation $`\Lambda(E,1+z)=(-1)^r\Lambda(E,1-z)`$ kills the linear exponential factor. Hence $`\Lambda(E,1+z)=\alpha C_Ez^r\prod_{\nu>0}(1+z^2/\nu^2)^{m_\nu}`$, with $`C_E=L^{(r)}(E,1)/r!`$, and
```math
\prod_{\nu\ge0}\Bigl(\frac{s^2+\nu^2}{a^2+\nu^2}\Bigr)^{r_\nu}=\Bigl(\frac sa\Bigr)^{2r}\prod_{\nu>0}\Bigl(\frac{s^2+\nu^2}{a^2+\nu^2}\Bigr)^{2m_\nu}=\Bigl(\frac{\Lambda(E,1+s)}{\Lambda(E,1+a)}\Bigr)^2 .
```
 The Gamma and conductor factors are inside $`\Lambda`$; nothing is left over.
* Bound (6). PROVED: $`e_b/\prod(1+q)`$ is the law of a sum of independent Bernoulli variables with parameters $`q_\nu/(1+q_\nu)`$, the coefficient is the probability that $`b`$ uniform labels are distinct, and the union bound gives $`\binom b2/n`$.

## 7. Section 7. PROVED given (1).

$`a^{2r}/\Lambda(E,1+a)^2\to(\alpha C_E)^{-2}`$ and $`\Lambda(E,1+s)^2=\alpha^{2+2s}\Gamma(1+s)^2L(E,1+s)^2`$ with $`L(E,1+s)\to1`$. The statement about $`{\cal V}_A/{\cal V}_B`$ is then immediate. The sentence about the "desired evaluation" quotes [`relative.md`](relative.md) §6 and is a restatement of the target, not a result; I did not audit [`relative.md`](relative.md). The closing warning in §7 about integrality is correct.

Notation: [`modes.md`](modes.md) uses $`C_E`$ for the constant in (2) and, from §7 on, for $`L^{(r)}(E,1)/r!`$. These are unrelated.

## 8. Section 8

* $`e=(1+iI)/2`$: $`e^\dagger=e`$, $`e^2=e`$, $`|e|^2=1/2`$. PROVED. Under $`\mathbb H\otimes\mathbb C\cong M_2(\mathbb C)`$, $`e`$ is a rank-one orthogonal projector.
* $`(x_je)(x_ie)^\dagger=x_jx_ie`$ and diagonal increment $`\sum m_\nu x_{i,\nu}^2`$. PROVED.
* $`\widehat B_R(u)=\frac i\pi\int_{1/R}^R\sin(ut)\,dt/t`$, bounded, $`\to\frac i2\operatorname{sgn}u`$; $`|\widehat A_R(u)|\le1/(R|u|)`$; the target of $`H_R`$ tends to $`q_\nu e`$ at $`\nu>0`$ and $`\theta`$ at the centre, in the weighted norm. PROVED. $`\kappa'=r\theta+\sum_{\nu>0}m_\nu q_\nu`$ is the correct weighted trace. $`r=\lim{\cal N}(A_R)`$. PROVED given [`spectral.md`](spectral.md) (3).
* Restricted determinant rule: same proof scheme as (4), on the line $`\mathbb R e_\nu`$. **UNVERIFIED**, same status as (4). Its $`n=2`$ case is consistent with (2).
* (7): algebra PROVED from the Hadamard product; as volumes, CONDITIONAL on the restricted rule.
* The displayed "identity needed" at the end of §8 has left side $`1/C_E`$ (PROVED from (7)) and right side $`d_E^2/(b_E\operatorname{Reg}_E\#\mathrm{Ш}(E))`$ by [`jet-lattice.md`](jet-lattice.md) (F) (not audited). The identity is the strong BSD formula itself. [`modes.md`](modes.md) presents it as needed, not as proved. No circularity.

## 9. Section 9

The integral identity is **PROVED** (substitution $`x=a^2+(s^2-a^2)\sin^2t`$, then $`y=\tan t`$ and partial fractions; also checked numerically). The mixture has $`1+\widetilde q_\nu=\sqrt{(\nu^2+s^2)/(\nu^2+a^2)}`$ and $`\sum r_\nu\widetilde q_\nu<\infty`$, so §6 gives $`\Lambda(E,1+s)/\Lambda(E,1+a)`$ with real scalar targets. **CONDITIONAL on (4)**, §3, §5. The simultaneous choice of shifts for finitely many curves is sound.

## 10. Section 10

* $`P_n=n!\,e_n((\nu^{-2}))`$ from $`D_\nu=\nu^{-2}\mathbf 1\mathbf 1^T`$: algebra PROVED (exact arithmetic, $`n\le4`$); as a limiting rank, **CONDITIONAL on the restricted rule** on the boundary of the cone and on the $`a\downarrow0`$ limit of §8 (sound given §3: the limit vector has $`\sum m_\nu\nu^{-4}<\infty`$).
* $`\Lambda(E,1+z)=\alpha C_Ez^r\sum P_nz^{2n}/n!`$: PROVED from the paired product.
* (9): **PROVED**, and unconditional if $`P_n`$ is defined by the Taylor coefficients of $`\Lambda`$. I checked the Mellin representation, the symmetry of the integrand under $`v\mapsto-v`$ at matching parity (conductor scaling puts the symmetry point at $`v=0`$), the substitution $`w=v+\log k`$, the bound $`|a_k|\le2k`$, both ranges of $`w`$, and the lower bound for the normalizing integral.
* Table: I reproduced the rows $`n=8,16,32`$ with an independent implementation ($`1.0718\cdot10^{-2}`$, $`6.2207\cdot10^{-4}`$, $`4.1884\cdot10^{-6}`$). Rows $`n=64,128`$ not recomputed. As [`modes.md`](modes.md) says, this tests the Mellin estimate only; no intersection rank was computed.

*Assessment (HEURISTIC, mine).* By (8), $`P_n/n!=c_{r+2n}/c_r`$ is a ratio of Taylor coefficients of $`\Lambda`$ at the centre. BSD predicts nothing about the higher coefficients, so an "arithmetic intersection" evaluation of $`P_n`$ for fixed $`n`$ has no conjectural target. Only the limit $`n\to\infty`$ reaches $`C_E`$, and (9) shows that this limit is governed by $`a_1=1`$ alone. The proposed identity at the end of §10 is therefore again the strong BSD formula, with all of its content on the arithmetic side.

## 11. Is anything integral? No.

* III Def. "Normalized units" (TeX 44290) and I Def. 10.10: rank, degree and length are divided by the multiplier of each restriction factor so that $`|T(w)|=w`$ for a real width $`w`$.
* III Def. "Rank category" (TeX 45076) and I Def. 6.27: the rank is "a finite real rank". I Def. 6.28 and III Def. "Rank ultraproduct" (TeX 45260): Serre quotient of bounded-rank sequences by those of limiting rank zero, with "a positive rescaling of length at each index" allowed.
* III Def. "Section, volume and effective widths": the volume is the normalized rank of the section. The widths $`w_i`$ are real, and in §5 the actual widths are $`k_i`$ plus masses of order $`e^{MD/2}`$.
* The values themselves, $`V_n=\sum_b\frac{n!}{(n-b)!n^b}e_b`$ and $`(\Lambda(E,1+s)/\Lambda(E,1+a))^2`$, are arbitrary positive reals varying continuously in $`a,s`$.

So every quantity in [`modes.md`](modes.md) is a normalized rank in the limiting category, further passed through the limits $`M\to\infty`$, $`j\to\infty`$, $`n\to\infty`$. There is no honest integer rank at any finite level, and no lattice. [`modes.md`](modes.md) states this in its preamble and in §7; I confirm it.

## 12. Answers to the six audit questions

1. **Estimate (2).** Yes, it follows from I (11.4), (11.5) with the homogeneity and subadditivity of $`A`$, and (12.1), for overlapping step profiles, uniformly in excess width. (11.6) is not applicable as stated (waves need length $`\ge1`$) and is not needed. The excess $`A^{\rm off}+\mathrm{Bad}>0`$ of [`exact-energy.md`](exact-energy.md) is absorbed in $`C_E\eta^2`$. CONDITIONAL, §1.
2. **§§3–4.** The Centering and Large widths propositions are used through their proofs, not their statements (which are for waves). (8.26), (8.33), (8.24) are used inside their stated hypotheses. (8.35)–(8.47) are re-derived with $`p=(\|Q\|^2+C_E\eta^2)^{1/2}`$. "Constants independent of the number of modes" is justified. The recurrence step is sound. The passage from finite $`S`$ to all modes is sound given the Lipschitz bound. Overall §3 CONDITIONAL, (4) and (5) UNVERIFIED with no failing step found.
3. **Formula (4).** $`n=1`$ and $`n=2`$ verified by hand against III; Schur step verified by hand and by exact arithmetic. PROVED as algebra.
4. **§6.** $`V_n`$, the product over modes, bound (6), and the identification with $`(\Lambda(E,1+s)/\Lambda(E,1+a))^2`$ including Gamma and conductor factors and convergence: PROVED as mathematics about the zeros (given RH for $`L(E,s)`$). (1) as a statement about ranks: CONDITIONAL on (4).
5. **§7** PROVED given (1). **§§8–10**: all computations PROVED; the restricted rule UNVERIFIED like (4); (9) PROVED; table reproduced for three rows.
6. **Integrality.** Nothing is integral. §11.

## 13. Checks run

Scripts in [the checks directory](../checks/) (numpy and pure Python, a few seconds each):

* `modes_alg.py`, exact rational arithmetic with dual numbers, random real symmetric tuples, weights $`(2,4,2)`$, $`n=2,3,4`$: dependence on the weighted diagonal only PASS; $`F_{\rm aug}=tF-\partial_{[x]}F`$ PASS; $`n=2`$ closed form PASS; §6 formula for $`V_n`$ PASS ($`n=2,3,4`$); §10 $`P_n=n!e_n`$ PASS ($`n=2,3,4`$).
* `modes_check.py`: Mellin tail ratio for 389a1 ($`a_p`$ by point counts, Hecke recurrence, 400 terms, trapezoid on $`[0,12]`$): $`n=8,16,32`$ give $`1.0718\cdot10^{-2}`$, $`6.2207\cdot10^{-4}`$, $`4.1884\cdot10^{-6}`$ in absolute value (the tail is negative), equal to the table of [`modes.md`](modes.md). §9 identity at three triples $`(u,s,a)`$: agreement to $`10^{-15}`$.

Limits of these checks: they test algebra and classical analysis only. No intersection rank, kernel degree or energy of the geometric system was computed by anyone.

## 14. Suggested revisions

1. In §1 say explicitly that pieces shorter than 1 are not waves in the sense of I Def. 11.2, that (11.6) is replaced by (11.5) plus subadditivity, and that regularity is obtained the same way.
2. State the standing hypotheses once: zeros of $`\zeta`$ and $`L(E,s)`$ on the line (I), [`spectral.md`](spectral.md) (1) and (3).
3. Record the range of (4): for $`n=2`$ it is $`k_1k_2\ge(\sum r_\nu|q_\nu|)^2`$.
4. Rename one of the two constants $`C_E`$.
5. The centering, large-width and integral-identity extensions are stated as modifications of III proofs. A reader cannot certify (4) without III's Lemmas 8.7–8.9 and Prop. 8.6 being checked for general regular profiles. A self-contained write-up of the size-two case (multi-mode (8.45) and the resulting $`V=k_1k_2-\|Q\|^2`$) would let a third reader test the one place where an exact identity is produced from inequalities.

## 15. Status and next step

* PROVED here: (3); all algebra of (4), §6, §8, §10; the Hadamard identification; (6); §7 given (1); the §9 identity; (9).
* CONDITIONAL: (2); §3; the moving probe; §5; (1) on (4).
* UNVERIFIED: (4), (5), the restricted rule of §8.
* OPEN and untouched by [`modes.md`](modes.md): any comparison of these volumes with point lattices, Selmer groups or $`\mathrm{Ш}`$. Strong BSD is not proved, and (1) does not reduce it to anything smaller than before: the right side of the needed identities in §§7, 8, 10 is the BSD formula.

Most useful next step for this line: item 5 of §14, the self-contained size-two case, because (4) for all $`n`$ is induction and algebra on top of it.
