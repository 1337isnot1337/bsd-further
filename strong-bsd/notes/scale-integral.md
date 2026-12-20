# The scale integral and a formal duality identity

The scale calculation and the duality calculation give two reformulations of the conjecture. Neither supplies the comparison in rank two or higher.

Status words as in [`LEDGER.md`](LEDGER.md): PROVED, CONDITIONAL, HEURISTIC, OPEN.

Notation: $`\Gamma=E(\mathbb Q)\cong\mathbb Z^r\oplus T`$, $`d=\#T`$, $`\langle P,P\rangle=\lim4^{-n}h(x(2^nP))`$, $`\operatorname{Reg}=\det\langle P_i,P_j\rangle`$, $`c_r=L^{(r)}(E,1)/r!`$, $`M_E=c_rd^2/(\Omega\operatorname{Reg}\prod c_p)`$, $`h=\#\text{Ш}`$. $`\Lambda_E(p^j)=A(p^j)\log p`$ with $`A(p^j)=p^j+1-\#E(\mathbb F_{p^j})`$ at good $`p`$.

---

## 1. The scale integral

Let $`T_L=-\dfrac{2}{L^2}\sum_{n<e^L}(L-\log n)\dfrac{\Lambda_E(n)}{n}`$ (the December statistic) and $`P_2(\Lambda)=\sum_{n<e^\Lambda}\dfrac{\Lambda_E(n)}{n\log n}\Bigl(1-\dfrac{\log n}{\Lambda}\Bigr)^2`$.

**Proposition 1.1 (PROVED, elementary).** For every $`\Lambda>0`$, $`\displaystyle\int_0^\Lambda T_L\,\frac{dL}{L}=-P_2(\Lambda)`$.

*Proof.* Exchange sum and integral; for $`y=\log n<\Lambda`$, $`\int_y^\Lambda 2(L-y)L^{-3}\,dL=(1-y/\Lambda)^2/y`$. $`\square`$

**Corollary 1.2 (CONDITIONAL on December RH for $`L(E,s)`$).** $`P_2(\Lambda)=r(\tfrac32-\gamma-\log\Lambda)+\log c_r+2a/\Lambda+O(\Lambda^{-2})`$ with $`a=\log(2\pi/\sqrt N)+\gamma`$, hence
```math
\log c_r=-r\bigl(\tfrac32-\gamma\bigr)-\int_0^1T_L\frac{dL}{L}-\int_1^\infty(T_L-r)\frac{dL}{L}.
```

Checked independently by L4 ([`numerics.md`](numerics.md) §1, including the sign) and by L5 ([`LEDGER.md`](LEDGER.md) rows S1, S3, S4; numerically on 37a1 and 389a1). The same function appears as $`W(t)`$ in [`asymptotic.md`](asymptotic.md) and [`twists.md`](twists.md).

**Consequence (PROVED given 1.2).** $`\log c_r`$ is an integral over all scales of $`T_L-r`$. The December statement $`T_L=r+O(1/L)`$, and any statement about $`T_L`$ that is only asymptotic in $`L`$, does not determine $`c_r`$. L1 sharpened this: for every $`X`$ there are non-isogenous curves with the same conductor and the same $`a_p`$ for all $`p\le X`$ ([`exact-energy.md`](exact-energy.md) §7, finite-scale remark).

**Equivalent target (CONDITIONAL on 1.2 and rank equality).** With $`\Theta(\tau)=\sum_{P\in\Gamma}e^{-\langle P,P\rangle/\tau}\sim d(\pi\tau)^{r/2}/\sqrt{\operatorname{Reg}}`$, strong BSD is equivalent to
```math
e^{P_2(\Lambda)}\,\Theta(\Lambda)^2\ \longrightarrow\ (\pi e^{3/2-\gamma})^r\,\Omega\,h\prod_pc_p\qquad(\Lambda\to\infty).
```
L2 wrote the finite-scale version with an exact nonnegative defect ([`heights-lattice.md`](heights-lattice.md) Prop. 6.1): a family of finite quantities that are each $`\ge M_E/h`$ with infimum $`M_E/h`$. It approximates $`M_E/h`$ from above and gives no inequality between $`M_E`$ and $`h`$ (L5's reading hazard).

---

## 2. A formal identity: reduction, torsors and the theta function

Let $`S`$ be a finite set of good primes containing an odd one, $`G_S=\prod_{p\in S}E(\mathbb F_p)`$, $`\rho_S:\Gamma\to G_S`$ the reduction map, $`\Lambda_S=\ker\rho_S`$ (free of rank $`r`$), $`R_S=\operatorname{coker}\rho_S`$. Fix a splitting $`\Gamma=\Lambda\oplus T`$ with $`\Lambda`$ free, and let $`\Lambda^*\subset\Lambda\otimes\mathbb R`$ be the dual lattice for $`\langle\,,\rangle`$. For $`\psi\in G_S^\vee`$ let $`\vartheta(\psi)\in(\Lambda\otimes\mathbb R)/\Lambda^*`$ be the angle of the character $`\psi\circ\rho_S`$ on $`\Lambda`$.

**Proposition 2.1 (PROVED, formal).**
1. $`\prod_{p\in S}\#E(\mathbb F_p)=[\Gamma:\Lambda_S]\cdot\#R_S`$.
2. For every $`\tau>0`$,
```math
\Theta_{\Lambda_S}(\tau)\prod_{p\in S}\#E(\mathbb F_p)=\frac{d\,(\pi\tau)^{r/2}}{\sqrt{\operatorname{Reg}}}\sum_{\substack{\psi\in G_S^\vee\\ \psi\circ\rho_S|_T=1}}\ \sum_{w\in\Lambda^*}e^{-\pi^2\tau\lVert w-\vartheta(\psi)\rVert^2}.
```
3. (Uses finiteness of Ш and the Cassels dual exact sequence.) The $`\psi`$ that vanish on $`\rho_S(\Gamma)`$, i.e. $`R_S^\vee`$, are exactly the families of tame local classes $`(\xi_p)_{p\in S}\in\prod_pH^1(\mathbb Q_p,E)`$ that come from a global class in $`H^1(\mathbb Q,E)`$ trivial outside $`S`$; each has exactly $`h`$ global lifts. So the number of such global torsors is $`\#\mathcal T_S=h\cdot\#R_S`$.

*Proof.* (1) is the order of $`G_S`$. For (2), $`1_{\Lambda_S}=\#G_S^{-1}\sum_{\psi\in G_S^\vee}\psi\circ\rho_S`$ on $`\Gamma`$ (each character of $`\rho_S(\Gamma)`$ has $`\#R_S`$ extensions); the height is invariant under $`T`$, so the sum over $`T`$ gives $`d`$ or $`0`$; apply Poisson summation on $`\Lambda`$. (3) is Tate local duality $`H^1(\mathbb Q_p,E)=E(\mathbb Q_p)^\vee`$ and exactness of $`0\to\text{Ш}\to H^1(\mathbb Q,E)\to\bigoplus_vH^1(\mathbb Q_v,E)\to\widehat\Gamma^{\vee}\to0`$. $`\square`$

**Reformulation (CONDITIONAL on December RH, rank equality, finite Ш; uses the Goldfeld form of the partial Euler product, for which the sharp cut-off carries the factor $`\sqrt2`$ and, by Sheth's theorem as quoted in the rank paper §1.1, holds outside a set of $`Y`$ of finite logarithmic measure; smoothed versions without an exceptional set are in [`torsor-duality.md`](torsor-duality.md) and [`volume.md`](volume.md)).** Since $`\#\mathcal T_S\,[\Gamma:\Lambda_S]=h\prod_{p\in S}\#E(\mathbb F_p)`$, strong BSD is equivalent to an asymptotic law for (number of global tame torsors) $`\times`$ (reduction index) in which Ш does not occur:
```math
\#\mathcal T_{S_Y}\,[\Gamma:\Lambda_{S_Y}]\ \sim\ \frac{\sqrt2\,d^2\,\beta_E}{\Omega\operatorname{Reg}\prod_pc_p}\,(e^\gamma\log Y)^r\prod_{p\le Y,\ p\nmid N}p ,
```
$`S_Y`$ the good primes up to $`Y`$, $`\beta_E`$ the product of the bad Euler factors at $`s=1`$.

**Why this carries no information (PROVED as a statement about the identity).** Proposition 2.1 holds for any finite-index subgroup of $`\Gamma`$ in parts (1)–(2), and part (3) is duality. The $`L`$-value enters the reformulation only through the product of the orders $`\#E(\mathbb F_p)`$, i.e. as the regularized total volume of the compact groups $`E(\mathbb Z_p)`$. There is no parameter $`s`$ to deform, in contrast with Tate's thesis, because every bounded function on a compact group has the same leading local integral. L3 reached the same conclusion from the torsor side and proved the converse statements ([`torsor-duality.md`](torsor-duality.md) §8), and L5 classifies all such identities as equivalences ([`LEDGER.md`](LEDGER.md)).

---

## 3. Results of the five internal reviews

| Review | File | Result | Status there |
|---|---|---|---|
| L1 | [`exact-energy.md`](exact-energy.md) | The source gives a two-sided bound for the energy, no identity. The zeros determine $`r,N,c_r`$ and the isogeny class, so the analytic side is fully visible. The arithmetic output of the December papers is a real quadratic space of dimension $`r`$, which has no invariant beyond $`r`$ (Fact 7.1). A discrete subgroup stable under the flow lies in the kernel of its generator, so an integral structure can be stable only under $`n^{iD}`$ (Fact 7.4). Normalized ranks and degrees remove the logarithm of any finite order (Fact 7.5). | PROVED / CONDITIONAL as labelled there |
| L2 | [`heights-lattice.md`](heights-lattice.md) | Part I of the rank proof is unchanged when $`\Gamma`$ is replaced by a finite-index subgroup, so it cannot contain $`\operatorname{Reg}`$; Part II leaves the index of the constructed points free. With $`W=\operatorname{Pic}^0(\mathcal X)`$ and $`W_{\rm tors}`$ the torsion points lying on the identity component at every prime, $`\lvert\operatorname{disc}(W/W_{\rm tors})\rvert/\#W_{\rm tors}^2=\operatorname{Reg}\,d^{-2}\prod_p\bigl(c_p\prod_Cf_C\log p\bigr)`$ (as corrected by L5, ledger item G1; L2's original Prop. 3.1 asserted $`W`$ is torsion free, which fails for 11a3). Lattice form of Artin–Tate (Lemma 4.1). $`\Theta(\tau)`$ is a partition function over $`\operatorname{Pic}^n(E)(\mathbb Q)`$; slopes are its $`\tau\to0`$ limit. One-sided finite-scale inequality with exact defect. No inequality in the hard direction. | PROVED / CONDITIONAL as labelled there |
| L3 | [`torsor-duality.md`](torsor-duality.md) | A normalized count of actual torsors tends to $`h/M_E`$ under the December inputs. A polynomial bound for that count is equivalent to elliptic RH plus finite Ш; a positive finite limit to RH, rank equality and finite Ш; limit one to RH plus full BSD. | PROVED (equivalences) / CONDITIONAL |
| L4 | [`numerics.md`](numerics.md), [`numerics/`](../numerics/) | Heat-kernel and sum-of-uniforms kernels giving $`M_E`$ from primes and points with exponentially small error. $`M_E`$ rounds to the expected integer on the tested curves. The 2-isogenous pair 1088j1, 1088j2 shows that no finite-scale identity can use only $`L`$ and uncorrected theta sums. | CONDITIONAL; numerics HEURISTIC |
| L5 | [`LEDGER.md`](LEDGER.md) | Audit of 54 notes (44 read in full). Three errors found, all in L2's file: torsion in $`\operatorname{Pic}^0(\mathcal X)`$ (Prop. 3.1), the wording of the glue test (§7), and a reversed inequality in §6.3. None changes the conclusions here. Every surviving statement is analytic-only, arithmetic-only, uses low-rank BSD of auxiliary curves, or concerns other curves. L2's Prop. 6.1 and [`collision.md`](collision.md) (4) are approximations of $`M_E/h`$ from above by finite data, not an inequality between $`M_E`$ and $`h`$. | Referee ledger |

---

## 4. Why the function-field proof does not transfer (HEURISTIC diagnosis, each step standard)

Over a global function field the leading-term formula is one piece of integral linear algebra: a unimodular lattice $`H`$ with an isometry $`F`$, $`N=H^F`$ the Néron–Severi (Mordell–Weil) part, and $`\lvert\det(1-F\mid N^\perp)\rvert=\lvert\operatorname{disc}N\rvert\cdot\#\mathrm{Br}`$ because $`F`$ acts trivially on the glue group (L2 Lemma 4.1; the note [`frobenius.md`](frobenius.md) (1) is the same identity with a worked example). Two facts make it work there: the characteristic polynomial of $`F`$ is the $`L`$-function, with integer coefficients independent of $`\ell`$; and the height pairing takes values in $`\mathbb Q\log q`$, so one rational Gram matrix serves every $`\ell`$-adic lattice and the real place.

Over $`\mathbb Q`$ the same lattice argument exists with $`F`$ replaced by a topological generator acting on the cyclotomic Selmer module at a prime $`\ell`$. It is the $`\ell`$-adic leading-term formula of Schneider and Perrin-Riou (given the cyclotomic main conjecture and nondegeneracy of the $`\ell`$-adic height). Its form on the fixed lattice is the $`\ell`$-adic height and its determinant is the $`\ell`$-adic $`L`$-function. The real regulator is a different number. The two are tied only by the conjectural rational number
```math
M_E=\frac{c_r\,d^2}{\Omega\operatorname{Reg}_\infty\prod c_p}\ \overset{?}{=}\ \frac{(\text{leading coefficient of the }\ell\text{-adic }L\text{-function})\,d^2}{\epsilon_\ell\operatorname{Reg}_\ell\prod c_p}.
```
**Dictionary for the three parts (HEURISTIC).** Reading the outline of the rank paper (§1.3) against the function-field proof: Part I ("points give vanishing") is the statement that cycle classes of independent sections are independent Frobenius-invariant classes, which needs only $`N\otimes\mathbb Q`$; its translations use real multiples obtained from division points over a number field, and its bounds hold to leading order as $`L\to\infty`$. Part II ("vanishing gives points") is the analogue of the Tate conjecture. The leading-term formula is the third, separate step (Milne), which uses the integral structure of $`H`$ and has no counterpart in the December papers. By §1 a chain that holds only to leading order cannot produce $`c_r`$ in any case, since $`\log c_r`$ is the integral over all scales of $`(T_L-r)/L`$.

So the missing statement is archimedean. It is one real identity $`c_r=M\,\Omega\operatorname{Reg}_\infty`$ with $`M`$ rational and equal to the $`\ell`$-adic ratio for every $`\ell`$. Equivalently: a canonical element of $`(\det\Gamma)^{\otimes2}\otimes\mathbb Q`$ whose real and $`\ell`$-adic height determinants are the two leading coefficients. In rank zero modular symbols supply it, in rank one the Heegner point does. For $`r\ge2`$ I know of no construction. A keyword search of the catalogue of the release ([CONTENTS.md](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/CONTENTS.md)) found no further special-value result for elliptic curves over $`\mathbb Q`$: only the October low-corank formula, the function-field formula in family 386, and a $`p`$-adic leading-term theorem of Gross type over totally real fields.

---

## 5. Requirements for any bridge

The six checks below test the proposed comparisons in §§1–4. They describe obstacles in these arguments. A different proof could avoid them.

1. **Exact at every scale, or a different mechanism.** Asymptotics of $`T_L`$ do not fix $`c_r`$ (§1).
2. **Saturation-sensitive.** It must change when $`\Gamma`$ is replaced by a subgroup of finite index (L1 Fact 7.1, L2 Prop. 5.1). Statements about the Euclidean space $`\Gamma\otimes\mathbb R`$ are not enough.
3. **Isogeny-covariant.** It must distinguish isogenous curves factor by factor while keeping the product invariant (L4 [`numerics.md`](numerics.md) §6).
4. **Not expressible through normalized ranks.** Logarithms of finite orders vanish in the limiting category of the December papers (L1 Fact 7.5; ranks there are defined through rank ultraproducts, I Def. 6.27–6.28).
5. **Archimedean.** The $`\ell`$-adic lattice argument only reproduces the $`\ell`$-adic formula (§4).
6. **Not a duality identity.** Poitou–Tate, Greenberg–Wiles and Poisson summation on $`\Gamma`$ give only equivalences (§2, L3, L5).

One possible identity satisfying 1–6 would be an exact identity for honest lattices at finite level, $`\log\operatorname{covol}=\sum_p(\text{exact local length})\log p+(\text{archimedean term})`$, for the kernels of the joint evaluation maps, together with an identification of the constant term with $`\log(\Omega\prod c_p)`$ and of the fixed lattice with $`\Gamma`$ (not a finite-index subgroup of unknown index). Whether the synthetic theory admits such a finite-level refinement is OPEN. L1's reading is that the source proves only inequalities at finite level and defines ranks after an ultraproduct.

## 5a. The adelic volume formulation and why it cannot be evaluated from inside (PROVED as stated)

The note [`lattice.md`](lattice.md) builds a Euclidean lattice $`\mathcal L_S`$ with $`\operatorname{covol}\mathcal L_S=\Omega\operatorname{Reg}h\prod c_p\,d^{-2}\prod_{p\in S}n_p/p`$. I re-derived this (its (4)) by hand. It is a linearized finite-level model of Bloch's quotient $`X(\mathbb A)/X(\mathbb Q)`$, where $`X`$ is the extension of $`E`$ by $`\mathbb G_m^r`$ classified by a basis of $`\Gamma/T`$ (S. Bloch, Invent. Math. 58 (1980)); the block metrics are the local Tamagawa measures of $`X`$, and "limit of the regularized covolume is one" is Bloch's Tamagawa-number form of BSD.

For tori the corresponding volume is evaluated by Tate's unfolding, which needs an affine space with Poisson summation in which the group is an open orbit. For $`X`$ the only linear directions are the torus fibres: $`X`$ is open in the vector bundle $`V=\bigoplus L_i`$ over $`E`$. At a good prime, with $`d^*\xi`$ giving $`\mathbb Z_p^*`$ volume $`1-1/p`$,
```math
\int_{X(\mathbb Q_p)\cap V(\mathbb Z_p)}\prod_i\lVert\xi_i\rVert_p^{s_i}\,d\mu_p=\frac{n_p}{p}\prod_{i=1}^r\frac{1-p^{-1}}{1-p^{-s_i}} .
```
The dependence on $`s`$ is $`\prod_i\zeta(s_i)`$ only. The $`E`$-direction contributes the constant $`n_p/p`$ because $`E(\mathbb Q_p)`$ is compact, and fibrewise Poisson summation returns the functional equation of $`\zeta(s_i)`$ together with $`\sum_P\exp(-\sum_is_i\langle P,b_i\rangle)`$, the height pairing again. So no deformation of this lattice contains the local factor $`1-a_pp^{-s}+p^{1-2s}`$ as a function of $`s`$; the parameter $`u`$ in [`lattice.md`](lattice.md) (8) is inserted by hand for this reason.

The self-dual object supplied by local Tate duality is $`G=\prod'_v\bigl(E(\mathbb Q_v)\times H^1(\mathbb Q_v,E)\bigr)`$ with $`D=\overline{E(\mathbb Q)}\times\operatorname{loc}H^1(\mathbb Q,E)`$, which equals its own annihilator by the Cassels–Poitou–Tate sequence when Ш is finite. $`D`$ is not discrete, so self-duality gives the finite identity $`\lvert I\rvert\,\lvert J_B\rvert=h\,\lvert B\rvert`$ and no volume statement. An audit of [`lattice.md`](lattice.md) and of this claim is assigned to L2 (output [`lattice-audit.md`](lattice-audit.md)).

## 5b. Round two: what the audits closed (2026-12-19, late evening)

The following table summarizes the internal checks. The last audit covers only sections 1–3.

| Note audited | Audit | Verdict |
|---|---|---|
| [`modes.md`](modes.md) | L1, [`modes-audit.md`](modes-audit.md) | No wrong step in §§1–10. Equation (1) is CONDITIONAL on formula (4); (4)/(5) UNVERIFIED. Nothing integral or saturation-sensitive is produced. |
| [`lattice.md`](lattice.md) | L2, [`lattice-audit.md`](lattice-audit.md) | (2)–(6), (9) PROVED; (10), (11) CONDITIONAL. **No-go N1–N4 PROVED**: the covolume identities hold verbatim with any finite abelian group in place of Ш and any homomorphism in place of the finite-place embedding of $`E(\mathbb Q)`$. The factor $`h`$ enters only as a block inserted by hand. |
| [`divisor-count.md`](divisor-count.md), [`marked.md`](marked.md) | L3, [`divisor-count-audit.md`](divisor-count-audit.md) | Counting statements PROVED classically; both comparisons are **equivalent to strong BSD** under the December inputs (outcome (b)). No residual estimate asks for a longer range of distribution. |
| [`secants.md`](secants.md) | L3, [`secants-audit.md`](secants-audit.md) | (1)–(9) PROVED and enumerated on 37a1, 389a1. Primitive density PROVED for $`Y\ge M^{1-1/m+\eta}`$ and DISPROVED as a relative law through $`M^{1-1/(m-2)}`$. Comparison of the two constants is outcome (b) again. My suggested tower of purely rational $`k`$-secant layers is WRONG at the fifth layer (nonsplit supports of the same order). |
| [`split-sign.md`](split-sign.md), [`ideal-reflections.md`](ideal-reflections.md), [`real-quartic.md`](real-quartic.md), [`triple-orbit.md`](triple-orbit.md) | L3, [`split-sign-audit.md`](split-sign-audit.md) | Local operators, eigenvalues, the selector (1)–(7) and the real constants PROVED; (8) CONDITIONAL on the elliptic prime estimate and rank equality; the normalization $`B^2/A=\#`$Ш is **equivalent to strong BSD**. Numerically $`B^2/A`$ tends to 1 on 37a1 and 389a1 (1.009 and 1.033 at $`1/s=256`$; 0.995 at $`1/s=2048`$ on 37a1, consistent with the predicted correction). The claim that one continuous test function supplies both $`B`$ and $`A`$ by matching cutoffs is WRONG. |
| [`saturated.md`](saturated.md) §5, (12)–(13), [`ideal-mean.md`](ideal-mean.md) (1) | L4, [`constants-audit.md`](constants-audit.md) | Local identity PASS on 323,126 sections modulo $`p^2`$; additive-prime masses, $`e^\gamma`$, $`\sqrt2`$ consistent. The ratio $`N_t(Y)/`$volume is not monotone in $`Y`$, and at the short end it cannot converge to a finite positive constant. |
| [`fricke.md`](fricke.md), [`rational.md`](rational.md), [`transfer.md`](transfer.md), [`reciprocity.md`](reciprocity.md), [`finite-tests.md`](finite-tests.md), [`mixed-tests.md`](mixed-tests.md) (modular symbols against heights) | L3, [`symbols-audit.md`](symbols-audit.md) | The Fricke asymptotic, the fixed arithmetic normalization, the rank-two augmentation order and the transfer theorem for fixed polynomials PROVED. All 108 single-prime and 528 mixed finite comparisons reproduced with independent code, no mismatch. The integral leading congruence is OPEN and is not the statement $`(P_p)`$ of §5c, since it takes $`g_E`$ as input and never mentions $`M_E`$. Vanishing of the real difference is **equivalent to strong BSD**. Reducing the raw power tensor gives $`r!\,\Theta_q`$, not $`\Theta_q`$: at conductor 389, $`q=11`$ the integral test passes while the cleared real difference is $`6\bmod 10`$. Adding a multiple of $`\delta(1+q)^r`$ to a lift changes the real limit by any prescribed amount and no reduction, so the finite data alone cannot bound the real difference. |
| [`adelic-translations.md`](adelic-translations.md) (1)–(3), (16), (18), [`incidence-braid.md`](incidence-braid.md) §§5–7 | L3, [`adelic-translations-audit.md`](adelic-translations-audit.md) | The finite pairing (including even $`m`$), the Brauer-class formula (3), the concentration at split primes, the transform $`U`$ and the Gaussian sum PROVED. On 571a1 explicit quartics and a quaternion class give invariant difference $`1/2`$ at the prime 5 only. Locally trivial extra classes make (3) fail, so (3) does see Ш; the formal identity (18) survives the substitution, and the factor $`\lvert G\rvert^{1/2}`$ is set by requiring unitarity for counting measure. The scalar comparison is **equivalent to strong BSD**; the operator statement (that continuation of the global series implements $`U`$) is OPEN. |
| [`incidence-recursion.md`](incidence-recursion.md), [`incidence-tube.md`](incidence-tube.md) | L4, [`incidence-audit.md`](incidence-audit.md) (partial) | Sections 1–3 only: local reflections re-derived, existence and uniqueness with the initial series fixed, exact finite coefficient test, marginals cross-checked. Residues, classification and numerics not done. |

**The fake-datum test (L2's proposal, adopted).** For any route, replace Ш by Ш$`\oplus(\mathbb Z/n)^2`$, or change the embedding of $`E(\mathbb Q)`$ at one prime. If the route's key identity is unchanged, it cannot determine $`\#`$Ш. This applies to the formal volume identities. For a further compatibility sensitive to the substitution, see (3) of [`adelic-translations-audit.md`](adelic-translations-audit.md).

**Poisson summation is vacuous for the two-radii comparison (PROVED).** Let $`n`$ be squarefree, $`A_n(\xi)=\prod_{p\mid n}r_p(\xi)`$ with $`r_p(\xi)`$ the number of $`\mathbb F_p`$-points of $`E`$ on the hyperplane $`\xi`$. For $`\varphi\in E(\mathbb Z/n)`$ let $`L_\varphi\subset\mathbb Z^m`$ be the index-$`n`$ lattice of sections vanishing at $`\varphi`$. Then $`A_n=\sum_\varphi\mathbf 1_{L_\varphi}`$, the accepted vectors with allocation $`\varphi`$ are the vectors of $`nL_\varphi^*`$ that are units at every $`p\mid n`$, and the identity
```math
\sum_\xi A_n(\xi)\Phi(\xi/T)=T^m\prod_{p\mid n}\frac{n_p}{p}\,\widehat\Phi(0)+\frac{T^m}{n}\sum_{v\ne0\ \text{accepted}}\widehat\Phi(Tv/n)+(\text{terms with }p\mid v)
```
is the sum over $`\varphi`$ of Poisson summation for the single lattice $`L_\varphi`$. It carries no information across different $`\varphi`$. All terms are nonnegative when $`\Phi,\widehat\Phi\ge0`$, so it gives inequalities, but only between the two descriptions of the same $`\varphi`$. At $`T=\sqrt n`$ the whole secant layer is a relative correction of size about $`2^{\pi(X)}/n`$ to the weighted section count: only an exact identity can isolate it. The arithmetic content is the map $`\varphi\mapsto L_\varphi`$ from $`E(\mathbb Z/n)`$ to lattices, that is, how well points of $`E(\widehat{\mathbb Z})`$ are approximated by allocations of rational points.

**The double series does not continue (HEURISTIC, reason PROVED).** For $`Z(w,s)=\sum_DH(D)^{-w}Z_D(s)`$ ([`ideal-mean.md`](ideal-mean.md)) there are two reflections: $`s\mapsto1-s`$ on each order, which shifts $`w`$ by $`2s-1`$ because $`H(D)=\sqrt{|\operatorname{disc}|}`$, and Poisson summation in the lattice of sections. The second sends $`H(D)^{-w}`$ to a homogeneous distribution of the dual degree that is not a power of a discriminant form, so the two do not generate a group acting on one family, unlike the quadratic double Dirichlet series. With a Gaussian weight the object is a theta series of weight $`m/2`$ and level $`n`$: Eisenstein part with coefficients the local densities ($`b/C_E`$), cusp part carrying the points and secants ($`d^2/R_E`$). Strong BSD reads as an approximate Siegel–Weil statement for the genus Ш. Siegel's exactness comes from a transitive adelic group action, which is absent.

**Source check (PROVED by reading).** The December rank, RH and Ш papers are built on "Arithmetic tensor geometry" (Dec 11) and "Simultaneous adelic comparison and arithmetic tensor geometry" (Dec 14) in [preprints](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints). These are asymptotic-spectrum bounds with $`o(n)`$ errors. In the rank paper §1.3 the chain $`2m\le W\le m+Q`$ holds "to leading order", with $`L\to\infty`$ first and then $`\lambda\to\infty`$, and Part II uses division points over number fields and approximate returns. Nothing there is exact at a finite scale, and $`E(\mathbb Q)`$ enters only through $`E(\mathbb Q)\otimes\mathbb R`$.

## 5c. The gap as two statements (PROVED as a reduction; literature pointers from memory are UNVERIFIED)

Write $`M_E=c_rd^2/(\Omega\operatorname{Reg}\prod c_p)`$. Strong BSD for $`E`$ is the conjunction of

* **(R)** $`M_E\in\mathbb Q`$;
* **(P$`_p`$)** for every prime $`p`$: $`\operatorname{ord}_p(M_E)=\operatorname{ord}_p(\#\text{Ш})`$, given (R) and $`M_E>0`$.

Over a global function field (R) costs nothing: $`L`$ is a rational function of $`q^{-s}`$ and the regulator is a rational multiple of $`(\log q)^r`$. The full formula is then a family of $`\ell`$-adic statements, one for each $`\ell`$, and Milne's cohomological argument proves each of them from finiteness of Ш$`(\ell)`$. That is why "rank + finiteness" gives the formula there (family 386 of [CONTENTS.md](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/CONTENTS.md): Tate conjecture for divisors, then the formula).

The arguments here do not deduce either statement over $`\mathbb Q`$ in general from the December inputs.

* (R) is the archimedean statement. For $`r=0`$ it is the rationality of modular symbols. For $`r=1`$ it comes from Gross–Zagier; the October low-corank paper takes $`Q_E\in\mathbb Q_{>0}`$ from its two-primary companion input ([exact-low PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf) line 202) and identifies a Heegner-point index with a sum of BSD discrepancies (its §2). For $`r\ge2`$ no formula is known. Transcendence results in the release (family 382: Schanuel, period relations, Mumford–Tate for 1-motives) prove independence statements; they cannot produce the relation (R).
* (P$`_p`$) needs a $`p`$-adic object attached to the rational number $`M_E`$. For $`r\le1`$ this is Kato's zeta element with its reciprocity law and Perrin-Riou's conjecture. For $`r\ge2`$ the statement that would do it is the generalized Perrin-Riou conjecture of Burns–Kurihara–Sano on derivatives of Kato's Euler system. It is open, and it presupposes (R).

The routes considered here stop at restatements of (R)+(P$`_p`$) jointly (two radii, order zeta functions, eigenfunction products, covolumes). The finite-scale statement actually proved in the rank paper is Proposition 3.1 ([bsd-rank PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) lines 1071–1090): $`Q\ge\frac{2N}{N+5}r e^{-r/\lambda}-rA_\lambda-O_{E,\lambda}(L^{-1/200})`$. The error is not uniform in $`E`$, so integrating it over scales with §1 gives a bound $`c_r\le C(E)`$ with an unspecified constant, which says nothing for a fixed curve. L1 confirmed this from the chapters themselves ([`finite-scale.md`](finite-scale.md)): the constants and the threshold $`L_0(E,\lambda)`$ are unspecified because the proof takes nonstandard limits (Def. 3.12; rank ultraproducts in Part II, Def. 8.34), the main-term deficit $`r(2r+1)/\lambda`$ is constant in $`L`$ at fixed $`\lambda`$, Part I uses only an orthonormal frame of $`E(\mathbb Q)\otimes\mathbb R`$ and is unchanged by passing to a subgroup of finite index, Part II contains no statement about canonical heights, and $`c_r`$ never occurs in Part II. So "BSD up to a bounded factor" follows on neither side, and the tensor-power idea of mine fails because the packing theorems bound separation, not lattice-point counts. The only place the paper touches the lattice is the Galois action on $`M`$-division points (Def. 4.2), which at finite $`M`$ is the Kummer map.

Suggestions for further comparison include Bloch’s Tamagawa number of the extension by a torus, two-dimensional adelic integrals and Weil-étale formulations. These suggestions are unverified and play no part in the deductions above.

## 6. Numerical comparison and open questions

* Independent numerical replication (mine, 2026-12-19, HEURISTIC, no proof value): with PARI 2.19.1 at 115 digits, `ellrank` + `ellsaturation` at primes up to 300, `lfun`, `ellbsd` and `ellheightmatrix`, $`|M_E-1|<2\cdot10^{-113}`$ for the rank-two curves 389a1, 433a1, 446d1, 563a1, 643a1 and the rank-three curve 5077a1. Script: [`numerics/bsd_quotient_check.py`](../numerics/bsd_quotient_check.py). This agrees with the other note’s interval computation in [`descent-radii.md`](descent-radii.md) for 389a1 and 5077a1. It cannot decide $`M_E=1`$: that would need (R) with an explicit bound on the denominator.
* Finished since the last update: L4 on [`pair-period.md`](pair-period.md) and [`finite-kummer.md`](finite-kummer.md) ([`pair-period-audit.md`](pair-period-audit.md): constants PROVED, limits CONDITIONAL, $`1/\#`$Ш$`[k]`$ is the fraction of Selmer labels supported by rational points and is inserted by the average); L5 ledger sixth pass ([`LEDGER.md`](LEDGER.md): nine of ten routes closed). L3 on the modular-symbol route ([`symbols-audit.md`](symbols-audit.md)): outcome (b), so all ten routes of the ledger now reduce to statements equivalent to strong BSD.
* Whether Hypothesis X of [`exact-energy.md`](exact-energy.md) §8 (energy equals the zero sum exactly) holds; L1 shows it would not by itself give the formula.
* Glue test of [`heights-lattice.md`](heights-lattice.md) §7 in L5's corrected form: is $`M_E`$ a positive integer. OPEN; rationality alone is open.
