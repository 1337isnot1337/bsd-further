# Heights and the lattice

**Corrections, December 19, 2026.** The [internal review](LEDGER.md) found three errors in the first draft (K2, K6, K8 and G1). The text below incorporates these changes.

1. Proposition 3.1 claimed $`\operatorname{Pic}^0(\mathcal X)`$ is torsion free. False: its torsion is the group of rational torsion points lying on the identity component at every prime (for 11a3 it is $`\mathbb Z/5`$). The statement, proof step (i)–(ii) and the summary row are corrected below; the discriminant is replaced by $`\lvert\operatorname{disc}(W/W_{\rm tors})\rvert/\#W_{\rm tors}^2`$.
2. The "Glue test" of §7 inherited that error. Corrected, it says only "$`M_E`$ is a positive integer", which is open.
3. The display in §6.3 had the inequality reversed. Corrected: $`M_E\ge\#\text{Ш}`$ is equivalent to defects $`\le\log\mathcal A`$.

Also changed at the referee's request: §6 is no longer called "one-sided strong BSD". Proposition 6.1 gives computable upper approximants of the number $`M_E/\#\text{Ш}`$ with infimum $`M_E/\#\text{Ш}`$; it proves neither $`M_E\le\#\text{Ш}`$ nor $`M_E\ge\#\text{Ш}`$. The remark "Ш is $`\operatorname{Br}(\mathcal X)`$" now carries the caveat at 2.

Strong BSD in rank $`r\ge 2`$ is **OPEN**; this note gives no proof and no inequality between $`M_E`$ and $`\#\text{Ш}`$ in either direction. What it has:

| § | Statement | Status |
|---|---|---|
| 1 | Which outputs of the December rank paper are exact and which are bounds; no constant is effective | Extraction, quoted |
| 2 | Exact finite-degree formula: $`\widehat\chi(\overline{\mathcal O}((n-1)[O]+[y]))=\widehat\chi_n+\tfrac{n-1}{2}\langle y,y\rangle`$ for every $`y\in E(\mathbb Q)`$; hence $`\Theta(\tau)`$ is a partition function over $`\operatorname{Pic}^n(E)(\mathbb Q)`$ | PROVED (classical inputs: Néron local heights) |
| 2.3 | The slope calculus is the $`\tau\to 0`$ (min-plus) limit of that partition function; the regulator sits at $`\tau\to\infty`$ | PROVED (elementary) |
| 3 | Arakelov Shioda–Tate (corrected): with $`W=\operatorname{Pic}^0(\mathcal X)`$, $`\dfrac{\lvert\operatorname{disc}(W/W_{\rm tors})\rvert}{\#W_{\rm tors}^2}=\dfrac{\operatorname{Reg}_E}{\#E(\mathbb Q)_{\rm tors}^2}\prod_p c_p\prod_{C}(f_C\log p)`$ | PROVED (inputs: Faltings–Hriljac, Raynaud) |
| 4 | Lattice form of Artin–Tate: $`\lvert\det(1-F\mid T)\rvert=\lvert\operatorname{disc}N\rvert\cdot[T:(1-F)T^{\#}]`$ in a unimodular lattice | PROVED (pure lattice theory) |
| 5 | Part I of the rank proof is invariant under $`E(\mathbb Q)\to`$ any finite-index subgroup, so it cannot contain $`\operatorname{Reg}`$; Part II leaves the index of the constructed points free | Extraction + elementary argument |
| 6 | Computable upper approximants: $`M_E/\#\text{Ш}\le\mathcal A(T,\tau,n)`$ with $`\inf\mathcal A=M_E/\#\text{Ш}`$; exact defect $`=`$ zero sum $`+`$ dual-lattice sum $`+`$ Selmer truncation, all $`\ge 0`$. This compares $`M_E/\#\text{Ш}`$ with $`\mathcal A`$, not with 1 | CONDITIONAL on December RH, rank equality, finite Ш |
| 6.3 | Both $`M_E\ge\#\text{Ш}`$ and $`M_E\le\#\text{Ш}`$ | OPEN; what each needs is stated |

Conventions: $`\langle P,P\rangle=\lim 4^{-n}h(x(2^nP))=2\hat h_{(O)}(P)`$, $`q(P)=\hat h_{(O)}(P)=\tfrac12\langle P,P\rangle`$, $`\operatorname{Reg}=\det\langle P_i,P_j\rangle`$ on a basis of $`\Lambda=E(\mathbb Q)/{\rm tors}`$, $`d=\#E(\mathbb Q)_{\rm tors}`$, $`\Theta(\tau)=\sum_{P\in E(\mathbb Q)}e^{-\langle P,P\rangle/\tau}`$, $`M_E=c_r d^2/(\Omega\operatorname{Reg}\prod c_p)`$.

Height conversion: the December rank paper uses $`\langle P,P\rangle_{\rm Dec}=\hat h_{\rm Silverman}(P)=q(P)=\tfrac12\langle P,P\rangle`$ (III lines 323–326; [`LEDGER.md`](LEDGER.md) normalization row). Quotations from III and from [`jet-lattice.md`](jet-lattice.md) keep their own norm $`\lVert p(P)\rVert^2_{\rm Dec}=q(P)`$; my own formulas use $`\langle\,,\rangle`$.

Sources: `bsd-rank.txt`, `rh-sym.txt` in [the source list](../SOURCES.md) (line numbers below refer to these files). "III" = rank paper, "I" = RH paper.

---

## 1. What the rank paper computes exactly, and what it only bounds

### 1.1 Part I (points ⇒ vanishing), Chapters 2–7

The whole of Part I is the chain (III, §3.1, lines 1071–1104)

```math
\sum_{j=1}^N W_j\ \ge\ 2r\,e^{-r/\lambda}-O_{E,\lambda}(L^{-1/200})\quad(3.1),\qquad
 N W_j\ \le\ 2h_j\bigl(rA_\lambda+Q+O_{E,\lambda}(L^{-2/25})\bigr)\quad(3.2),
```
```math
Q\ \ge\ \frac{2N}{N+5}\,r\,e^{-r/\lambda}-rA_\lambda-O_{E,\lambda}(L^{-1/200})\quad(3.3),
```
with $`r=r_{\rm alg}`$, $`N\in[L^{3/200},2L^{3/200})`$, $`h_j=(j+2)/N`$, $`A_\lambda=\tfrac\lambda2(e^{2/\lambda}-1)`$. One lets $`L\to\infty`$ and then $`\lambda\to\infty`$; the result is Theorem 2.8, $`\liminf_{L}\inf_{\rm layouts}Q\ge r`$. The mean of $`Q`$ over layouts is then identified with the prime sum: (2.9) gives the angular part $`T_\psi(J)=-\tfrac{r_{\rm an}}2(1+P^{-1})^2+O_{E,S}(L^{-1}+e^{-R^2/8})`$, and I, Cor. 1.4 gives $`T_L=r_{\rm an}+O_E(L^{-1})`$.

| Quantity | Where | Exact or bounded |
|---|---|---|
| Rescaled height of the translating division point: $`\tfrac\eta n\hat h(jz_i)=(j/B)^2(1+o(1))`$; Gram matrix of labels $`=h_*(I_r+o(n^{-a}))`$ for every standard $`a`$ | §4.1.1, (3.5) | exact in the internal limit |
| Shifted height of the reference family is a polynomial of degree $`\le2`$ in the Euclidean images, quadratic part $`v\operatorname{Tr}(PCP^{\top})`$ | Thm 7.29, Cor. 7.32, Ex. 7.30 | exact (second difference is an equality) |
| Column insertion on the anchor: $`\lambda(x_a-y_a)/\varepsilon^2=2rA_\lambda(h_j^2+\eta^2/(3N^2))`$ | (7.21) | exact "after taking standard parts" |
| Length density of a common quotient: $`\varepsilon^2w_iw_{i'}(\log p)/s'\,dx`$, giving the weight $`\log p/p^{j/2}`$ | Lemma 3.87, §3.1.1 | exact |
| Pair law of velocities at $`a_p\ne0`$: Gaussian with covariance $`2\cos(j\theta_p)`$ | Lemma 2.10 | exact |
| Row estimate (3.1) | §7.8 | one-sided, error $`O_{E,\lambda}(L^{-1/200})`$ |
| Column estimate (3.2) (interpolation, "retain at most one partner") | §7.8.4 | one-sided, error $`O_{E,\lambda}(L^{-2/25})`$ |
| Removal of clipping, pairs sharing a cut | (2.9), I Thm 12.3 | $`O_{E,S}(L^{-1}+e^{-R^2/8})`$, $`O(B^2/L)`$ |

Three features matter for the leading coefficient.

1. **Only a trace enters.** The Mordell–Weil group is used through $`\Gamma=\sum\mathbb ZP_i`$ for *any* lifts of a basis modulo torsion (III line 1559; Chapter 2 opens with "Fix $`r_{\rm alg}`$ rational points independent modulo torsion"), then through division points $`y_i`$ with $`My_i\in\Gamma`$ whose Gram matrix is $`h_*`$ times an approximate identity. Each direction contributes one to $`\operatorname{Tr}(PCP^\top)`$. No determinant of a Gram matrix of rational points occurs anywhere in Part I.
2. **The translations are not rational points.** The translating points are $`jz_i`$, $`z_i=(M/c)y_i`$, with $`c`$ a large dyadic integer; from the stage relations $`\eta=d_v(\kappa c/M)^2`$, $`d_h\kappa^2h_*=nR`$, $`B^2=d_h/(Rd_v)`$ one gets $`\hat h(jz_i)=(j/B)^2\,n/\eta\,(1+o(1))`$: their true height is of the order of the width $`n`$, and they are $`c`$-division points over a field whose degree grows with the grid. After division by $`n`$ the lattice $`\Gamma`$ is dense in $`\Gamma\otimes\mathbb R`$. Part I never evaluates anything at a lattice vector as such.
3. **No constant is effective.** The limits are internal limits along a "tangent ultrafilter" (III §7.8.1: "Starting with the flag $`Y(1,1,I_{r})`$ and a single tangent ultrafilter…"; "standard", "internal", "$`n`$-negligible" throughout Chapters 3–7). The implied constants in $`O_{E,\lambda}(\cdot)`$ are existence statements.

### 1.2 Part II (vanishing ⇒ points), Chapters 13–15

| Quantity | Where | Exact or bounded |
|---|---|---|
| $`\mathcal L[Q]`$ with positive definite marker block $`A`$ is semistable of rank $`\det A`$ and slope $`-\min_ZQ(Z,\mu)`$ (dual convention); $`\mathcal L_w(c)=\mathcal L[w(Z-c\mu)^2]`$ has rank $`w`$, slope $`0`$, minimum at $`Z=ce_i`$ | Thm 13.6(1), Ch. 14 preamble, I Prop. 9.14 | exact |
| Packets keep "exactly their generic ranks and their lengths on each good local reduction" | Thm 13.6(3) | exact |
| Cost of a translated vertical packet $`\le 2^d\bigl(B_{\rm raw}(2a)+2\nu_+\sum a_it_i^2\bigr)+\epsilon\nu_+`$; change under positive matchings $`\le\epsilon\nu_+`$; deficit comparison up to the factor $`\prod n_i(g_i+h_i')(c_i+\delta_i)/(a_ic_i)`$ (may be replaced by 2) | Thm 13.6(4),(5), (13.3), (13.4) | bounded, lossy constants |
| Recurrence: integers $`c_i`$ with $`\lvert c_i\rvert\ge R`$, subbundles of slope $`\ge-o(RW)`$, gap $`o(1)`$ to $`J_O(\delta W)`$ at $`p`$; "we make no assertion about the fraction of the bundle occupied by a return" | Thm 14.3(1) | existence by packing (pigeonhole on subset sums); **lower** bound on $`\lvert c_i\rvert`$ only, divisibility of $`c_i`$ may be prescribed |
| Comparison at $`q`$: admissibility constants $`10^{-41},10^{-40},10^{-13},10^{-27},10^{-8}`$, gap $`0.02`$ | Def. 14.2, Thm 14.3(2) | bounded |
| Extraction: if $`\operatorname{Gram}(\mu_1,\dots,\mu_a)\succeq200a\operatorname{diag}(R_i)`$ then $`E(\mathbb Q)`$ has $`a`$ independent points | Thm 15.1, (15.1) | existence |
| Independence: $`\sum t_i^2v_i^2=\lVert\sum v_it_ie_i\rVert^2\ll_rR\sum v_i^2`$ | §15.8 | inequality with $`C_E`$ from Lemma 15.16 |
| Central multiplicity: $`0\le E(P,t_0)-r_{\rm an}\lvert q(P)\rvert^2\le C_E\delta(P)^2`$, $`\delta=\sum b/\sqrt L`$ | I Thm 11.4, Thm 1.10 | two-sided, $`C_E`$ unspecified |

So the exact outputs are of two kinds: integers (ranks, lengths on reductions) and values of real quadratic forms at real vectors (slopes). Everything that touches a prime sum or a specific rational point is an inequality with a non-explicit constant.

---

## 2. A quantity whose value is a sum over all of $`E(\mathbb Q)`$

### 2.1 Exact translation formula at finite degree

Let $`\lambda_v`$ be the Néron local height on $`E(\mathbb C_v)\smallsetminus\{O\}`$ for the divisor $`(O)`$, normalized so that $`\sum_v\lambda_v(P)=q(P)`$ for rational $`P\ne O`$ (over a number field $`K`$: $`\sum_w[K_w:\mathbb Q_v]\lambda_w(P)=[K:\mathbb Q]q(P)`$). For an effective divisor $`D=\sum[a_i]`$ put the Néron metric on $`\mathcal O(D)`$: $`-\log\lVert 1_D\rVert_v(P)=\sum_i\lambda_v(P-a_i)`$. On $`V(D)=H^0(E,\mathcal O(D))=\{f:\operatorname{div}f+D\ge0\}`$ take the sup norms $`\lVert f\rVert_v=\sup_{P\in E(\mathbb C_v)}\lvert f(P)\rvert_ve^{-\sum\lambda_v(P-a_i)}`$, the determinant norms $`\lVert\eta\rVert_{v}=\inf\{\prod\lVert f_i\rVert_v:\ f_1\wedge\dots\wedge f_n=\eta\}`$ on $`\det V\otimes\mathbb C_v`$, and
```math
\widehat\chi(D)=-\frac1{[K:\mathbb Q]}\sum_w[K_w:\mathbb Q_v]\log\lVert\eta\rVert_w\qquad(0\ne\eta\in\det\nolimits_KV(D)),
```
which does not depend on $`\eta`$ or on the field of definition $`K`$. Write $`\widehat\chi_n=\widehat\chi(n[O])`$.

**Proposition 2.1 (PROVED).** For $`n\ge1`$ and $`y\in E(\overline{\mathbb Q})`$,
```math
\boxed{\ \widehat\chi\bigl((n-1)[O]+[y]\bigr)=\widehat\chi_n+(n-1)\,q(y)=\widehat\chi_n+\tfrac{n-1}{2}\langle y,y\rangle.\ }
```
Equivalently, after twisting by the constant line of degree $`-q(y)`$ (the rigidified Poincaré normalization $`\overline{\mathcal O}(n[O])\otimes\overline{P}_y`$), $`\widehat\chi(\overline{\mathcal O}(n[O])\otimes\overline P_y)=\widehat\chi_n-\tfrac12\langle y,y\rangle`$.

*Proof.* Choose $`x`$ with $`nx=y`$, over a number field $`K`$. (a) $`f\mapsto f\circ t_x`$ is a bijection $`V(n[x])\to V(n[O])`$ and $`\sup_P\lvert f(P)\rvert e^{-n\lambda_w(P-x)}=\sup_P\lvert f(P+x)\rvert e^{-n\lambda_w(P)}`$, so it is an isometry at every place; hence $`\widehat\chi(n[x])=\widehat\chi_n`$. (b) Since $`n\cdot x=(n-1)\cdot O+y`$ in the group, there is $`g\in K(E)^\times`$ with $`\operatorname{div}g=n[x]-(n-1)[O]-[y]`$, and $`f\mapsto fg`$ is a bijection $`V(n[x])\to V((n-1)[O]+[y])`$. By Néron's theorem the function $`n\lambda_w(P-x)-(n-1)\lambda_w(P)-\lambda_w(P-y)+\log\lvert g(P)\rvert_w`$ is a constant $`\gamma_w`$ (it is a Néron function for the zero divisor). Hence $`\lVert fg\rVert_w=e^{\gamma_w}\lVert f\rVert_w`$ and $`\widehat\chi((n-1)[O]+[y])=\widehat\chi_n-n\gamma`$, $`\gamma=[K:\mathbb Q]^{-1}\sum_w[K_w:\mathbb Q_v]\gamma_w`$. (c) Evaluating at any $`P\in E(K)`$ off the supports and using the product formula for $`g(P)`$,
```math
\gamma=n\,q(P-x)-(n-1)q(P)-q(P-y)=n\,q(x)-q(y)-n\langle P,x\rangle+\langle P,y\rangle=-\tfrac{n-1}{n}\,q(y),
```
because $`q`$ is a quadratic form with polar form $`\langle\,,\rangle`$ and $`y=nx`$. The Poincaré version follows since $`\overline{\mathcal O}([y]-[O])`$ has fibre of degree $`\lim_{P\to O}(q(P-y)-q(P))=q(y)`$ at the origin. $`\square`$

Inputs: existence and uniqueness of Néron functions and the decomposition $`\hat h=\sum\lambda_v`$ (Néron; Silverman, *Advanced Topics* VI.1.1; Lang, *Fundamentals of Diophantine Geometry* 11). Nothing from the December papers. The same computation with $`L^2`$ norms at infinity (Haar measure is translation invariant) is the translation case of the Moret-Bailly/Bost slope formula for $`\pi_*\mathcal L`$.

**Corollary 2.2 (PROVED).** For every $`n\ge2`$ and $`\tau>0`$,
```math
\Theta(\tau)=\sum_{M\in\operatorname{Pic}^n(E)(\mathbb Q)}\exp\Bigl(-\frac{2}{(n-1)\tau}\bigl(\widehat\chi(M)-\widehat\chi_n\bigr)\Bigr),
```
the sum over rational line bundle classes of degree $`n`$, each written $`\mathcal O((n-1)[O]+[y])`$ with its Néron metric. In words: $`\Theta`$ is the partition function of the arithmetic Euler characteristic over the rational points of the Picard variety. In the Poincaré normalization at $`n=1`$ the unique section of $`\overline{\mathcal O}([O])\otimes\overline P_y(t)`$ has adelic log norm $`q(y)-t+c_0`$, so "effective" in the sense of van der Geer–Schoof means $`q(y)\le t-c_0`$, and $`\sum_y(e^{h^0_\theta}-1)`$ is a smoothed count of rational points of height $`\le t`$.

Such a quantity exists and is exact at every finite degree. It also shows its limits: by step (b) the $`y`$-dependence of every local term is $`\lambda_v(\cdot-y)`$, so Corollary 2.2 is the Néron decomposition $`\langle y,y\rangle=2\sum_v\lambda_v(y)`$ and contains no information about $`L(E,s)`$.

### 2.2 In the December framework

The object that plays the role of $`V_n(y)`$ is $`\mathcal L_w(c)=\mathcal L[w(Z-c\mu)^2]`$ (Thm 13.6(2): "neutral rank-$`c_i`$ bundle at $`c_i(z_i-t_i\mu_1)^2`$"). Its slope is $`-\min_{Z\in\mathbb R^r}w\lVert Z-ce_i\rVert^2=0`$: the minimum is over the real marker space, so the bundle itself carries no memory of the lattice. Lattice points appear only as supports of jet packets $`J_P(d)\subset\mathcal L_m(A)`$. The note [`jet-lattice.md`](jet-lattice.md) (A) claims $`-\operatorname{slope}/m\to\lVert\mu-p(P)\rVert^2`$ for the best cut in such a packet (CONDITIONAL, unverified by me), and then forms $`\sum_P`$ by hand. I re-derived its identities (E) and (F) independently (Poisson summation on cosets of $`\Lambda`$ and orthogonality on $`\Lambda/k^2\Lambda`$, using $`\#\mathrm{Sel}_{n}=n^r\#E(\mathbb Q)[n]\#\text{Ш}[n]`$); they are correct given finite Ш.

So the sum over $`P`$ is not a degree, a slope or a rank of any object the framework produces. It is an outer sum over a set of subobjects indexed by $`E(\mathbb Q)`$.

### 2.3 Why the slope calculus cannot give a covolume: $`\tau\to0`$ against $`\tau\to\infty`$

For $`\mu\in\Lambda_{\mathbb R}`$ put $`\Theta_\mu(\tau)=\sum_{P}e^{-\lVert\mu-p(P)\rVert^2/\tau}`$ with $`\lVert p\rVert^2=\langle P,P\rangle`$. Then (PROVED, Laplace principle and Poisson summation)
```math
-\tau\log\Theta_\mu(\tau)\xrightarrow[\tau\to0]{}\min_{P\in E(\mathbb Q)}\lVert\mu-p(P)\rVert^2,\qquad
 \Theta_\mu(\tau)=\frac{d\,(\pi\tau)^{r/2}}{\sqrt{\operatorname{Reg}}}\sum_{w\in\Lambda^*}e^{-\pi^2\tau\lVert w\rVert^2}e^{2\pi i\langle w,\mu\rangle}.
```
Every exact output of Chapters 13–15 is a minimum of quadratic forms, the $`\tau\to0`$ side. The regulator is the leading constant on the $`\tau\to\infty`$ side, with exponentially small corrections governed by the dual lattice. The two are related only through the whole function $`\tau\mapsto\Theta_\mu(\tau)`$, which requires the multiset $`\{\lVert\mu-p(P)\rVert^2\}`$ with exact values and exact multiplicities (including the factor $`d`$ from torsion), not minima with $`O(\log m/m)`$ errors.

---

## 3. Where the covolume lives: the Arakelov Néron–Severi lattice

Let $`\mathcal X/\mathbb Z`$ be the minimal regular model, $`W=\operatorname{Pic}^0(\mathcal X)`$ the classes of divisors of degree zero on the generic fibre, with the Arakelov intersection pairing (flat metric at infinity; the pairing is well defined on $`W`$ because $`F_\infty\cdot D=\deg D_\eta=0`$). For a bad prime $`p`$ let $`C`$ run over the $`\mathbb F_p`$-irreducible fibre components not meeting $`O`$, and $`f_C`$ be the number of geometric components of $`C`$.

**Proposition 3.1 (PROVED; corrected 2026-12-19, see the note at the top).** $`W`$ has rank $`r+\sum_p\#\{C\}`$, its torsion subgroup is
```math
W_{\rm tors}\ \cong\ E^0(\mathbb Q)_{\rm tors}:=\{T\in E(\mathbb Q)_{\rm tors}:\ T\in E^0(\mathbb Q_p)\ \text{for every }p\},
```
and
```math
\boxed{\ \frac{\lvert\operatorname{disc}(W/W_{\rm tors})\rvert}{\#W_{\rm tors}^2}=\frac{\operatorname{Reg}_E}{\#E(\mathbb Q)_{\rm tors}^2}\ \prod_p\Bigl(c_p\prod_{C}f_C\log p\Bigr).\ }
```
The left side is the squared covolume of the finitely generated group $`W`$ (discriminant of the free quotient over the square of the torsion), the same shape as $`\operatorname{Reg}/d^2`$.

*Proof.* (i) $`0\to V\to W\to E(\mathbb Q)\to0`$ with $`V=\bigoplus_p\mathbb Z^{\{\text{components}\}}/\mathbb Z\mathcal X_p`$, free on the $`C`$'s because the identity component has multiplicity one. Since $`V`$ is torsion free, $`W_{\rm tors}`$ injects into $`E(\mathbb Q)_{\rm tors}`$. A class $`D=\overline T-\overline O+v`$ ($`T`$ torsion of order $`m`$, $`v\in V`$) is torsion if and only if $`D\perp V`$: if $`mD\sim0`$ it pairs to zero with everything, and conversely $`mD\in V`$ and $`mD\perp V`$ force $`mD=0`$ because $`V`$ is negative definite. $`D\perp V`$ means $`v=\Phi(T)`$, the Faltings–Hriljac correction, and $`\Phi_p(T)`$ is the element of $`R_p^\#`$ representing the class of $`T`$ in $`\Phi_p=R_p^\#/R_p`$. It is integral exactly when $`T`$ reduces to the identity component at $`p`$. (My first version asserted that $`W`$ is torsion free; the argument given only showed $`W_{\rm tors}\cap V=0`$. Counterexample found by L5: 11a3, $`y^2+y=x^3-x^2`$, $`E(\mathbb Q)=\mathbb Z/5`$, all fibres irreducible, so $`W=\mathbb Z/5`$; both sides of the corrected formula equal $`1/25`$. For 11a1 the fibre at 11 is $`I_5`$, the torsion meets five different components, $`W_{\rm tors}=0`$, $`V=A_4\langle\log 11\rangle`$ has index 5 in $`W`$, and both sides equal $`(\log 11)^4/5`$.) (ii) Lattice lemma, applied to $`\overline W=W/W_{\rm tors}`$, in which $`V`$ still embeds: if $`V'`$ is the saturation of $`V`$ in $`\overline W`$ and $`\pi`$ the orthogonal projection to $`V_{\mathbb R}^\perp`$, then $`\operatorname{disc}\overline W=\operatorname{disc}V'\cdot\operatorname{disc}\pi(\overline W)`$ (Schur complement) and $`\operatorname{disc}V'=\operatorname{disc}V/[V':V]^2`$. Here $`V'/V`$ is the torsion of $`\overline W/V=E(\mathbb Q)/W_{\rm tors}`$, so $`[V':V]=d/\#W_{\rm tors}`$. (iii) Faltings–Hriljac: $`\pi(D)=D+\Phi(D)`$ and $`-(D+\Phi(D))\cdot(D'+\Phi(D'))=\langle D_\eta,D'_\eta\rangle`$, so $`\lvert\operatorname{disc}\pi(\overline W)\rvert=\operatorname{Reg}`$. (iv) Local lemma: let $`R`$ be the geometric lattice of non-identity components at $`p`$, $`G=\langle\mathrm{Frob}\rangle`$; then $`\lvert\operatorname{disc}R^G\rvert=c_p\prod_Cf_C`$. Indeed $`R^G`$ has basis the orbit sums $`D_b`$, $`\operatorname{Hom}(R,\mathbb Z)^G`$ has basis the orbit indicators $`e_a^*`$, and $`D_a\cdot D_b=f_a\,(C_{i_a}\cdot D_b)`$, so $`\operatorname{Gram}(R^G)=\operatorname{diag}(f_a)\cdot M`$ where $`M`$ is the matrix of $`R^G\to(R^\#)^G`$. From $`0\to R\to R^\#\to\Phi\to0`$ and $`H^1(G,R)=0`$ (permutation module) the cokernel of $`R^G\to(R^\#)^G`$ is $`\Phi^G`$, and $`\#\Phi(\overline{\mathbb F}_p)^G=c_p`$ (Raynaud: $`\Phi=R^\#/R`$). Intersection numbers on $`\mathcal X`$ carry the factor $`\log p`$. $`\square`$

Checks of (iv) by hand: nonsplit $`I_3`$: $`D=C_1+C_2`$, $`D^2=-2`$, $`c_p=1`$, $`f=2`$. Nonsplit $`I_4`$: Gram $`\begin{pmatrix}-4&2\\2&-2\end{pmatrix}`$, disc $`4=2\cdot2`$. Nonsplit $`I_5`$: $`\begin{pmatrix}-4&2\\2&-2\end{pmatrix}`$, disc $`4=1\cdot2\cdot2`$. $`I_0^*`$ with a 3-cycle: $`\begin{pmatrix}-2&3\\3&-6\end{pmatrix}`$, disc $`3=1\cdot3`$. $`I_0^*`$ with a transposition: disc $`4=2\cdot2`$.

Consequences.

* $`\operatorname{Reg}\prod c_p/d^2`$, the full arithmetic factor of BSD apart from $`\Omega`$ and Ш, is one number: the squared covolume $`\lvert\operatorname{disc}(W/W_{\rm tors})\rvert/\#W_{\rm tors}^2`$ of $`W=\operatorname{Pic}^0(\mathcal X)`$, up to the elementary factors $`f_C\log p`$ (these are what the zeta function of $`\mathcal X`$, as opposed to $`L(E,s)`$, picks up from the extra components). This is the arithmetic form of Shioda–Tate $`\lvert\operatorname{disc}\mathrm{NS}\rvert=\lvert\operatorname{disc}\mathrm{Triv}\rvert\operatorname{Reg}/d^2`$. I recall that Flach–Siebel formulate the special value of $`\zeta(\mathcal X,s)`$ at $`s=1`$ in these terms and prove equivalence with BSD; I did not re-read their paper.
* The period is not in this lattice. It sits in $`O\cdot O=-\deg O^*\omega`$, i.e. in the unimodular plane $`\langle O,F\rangle`$ that does not affect the discriminant; in the function field case it enters Artin–Tate through $`q^{\alpha(S)}`$.
* Ш is $`\operatorname{Br}(\mathcal X)`$ up to a 2-group coming from the real place when $`E(\mathbb R)`$ is disconnected (Grothendieck, Artin; caveat pointed out by L5). It is again not in the lattice, and this remark is not used later.

## 4. The function-field template: the reverse inequality is an integrality statement

**Lemma 4.1 (PROVED).** Let $`H`$ be a unimodular lattice (any signature), $`F`$ an isometry, $`N=H^F`$ with the form nondegenerate on $`N`$, $`T=N^\perp\cap H`$. Then $`(1-F)T^\#\subseteq T`$ and
```math
\lvert\det(1-F\mid T)\rvert=\lvert\operatorname{disc}N\rvert\cdot[T:(1-F)T^\#],\qquad (H\otimes\mathbb Q/\mathbb Z)^F\big/(N\otimes\mathbb Q/\mathbb Z)\ \cong\ T/(1-F)T^\#.
```

*Proof.* $`N`$ is primitive, so unimodularity gives $`F`$-equivariant isomorphisms $`N^\#/N\cong H/(N\oplus T)\cong T^\#/T`$. $`F`$ is the identity on $`N`$, hence on $`N^\#/N`$, hence on $`T^\#/T`$: $`(1-F)T^\#\subseteq T`$. $`1-F`$ is injective on $`T`$, so $`\lvert\det(1-F\mid T)\rvert=[T^\#:(1-F)T^\#]=[T^\#:T][T:(1-F)T^\#]`$ and $`[T^\#:T]=\lvert\operatorname{disc}T\rvert=\lvert\operatorname{disc}N\rvert`$. For the last statement, $`H\otimes\mathbb Q/\mathbb Z=(N_{\mathbb Q}\oplus T_{\mathbb Q})/H`$, its $`F`$-invariants are $`(N_{\mathbb Q}\oplus(1-F)^{-1}T)/H`$, and the image of $`N\otimes\mathbb Q/\mathbb Z`$ is $`(N_{\mathbb Q}\oplus T^\#)/H`$. $`\square`$

The lemma and its proof hold verbatim for $`\mathbb Z_\ell`$-lattices, with indices read as $`\ell`$-parts. With $`H=H^2(\bar S,\mathbb Z_\ell(1))`$ modulo torsion, $`F`$ = Frobenius, $`N=\mathrm{NS}\otimes\mathbb Z_\ell`$ (Tate), this is the prime-to-$`p`$ Artin–Tate formula: $`P_2^*(1)=\lvert\operatorname{disc}\mathrm{NS}\rvert\cdot\#\operatorname{Br}`$ up to torsion, the Brauer group being $`T/(1-F)T^\#`$. Read as a statement about $`M=c/(\text{arithmetic volume})`$:

* $`M`$ is an index, so $`M\ge1`$ and $`M\in\mathbb Z`$ come from one fact: Frobenius acts trivially on the glue group $`T^\#/T`$. That is integral Poincaré duality on $`H^2`$, not positivity.
* There are not two inequalities proved by two different arguments. The identity $`M=\#\operatorname{Br}`$ is one computation once $`N=H^F`$ is known. In particular the two halves of the rank proof do not correspond to two halves of the leading-term formula.

Over $`\mathbb Q`$ the lattices $`N`$ (Proposition 3.1) and the "spectrum of $`F`$ on $`T`$" (the noncentral zeros, with $`c_r=\tfrac{\sqrt N}{2\pi}L(E,2)\prod_{u>0}\tfrac{u^2}{1+u^2}`$ by Hadamard, CONDITIONAL on RH) both exist. What does not exist is a unimodular $`H`$ containing both with glue. The discriminant of $`N`$ is a real number, so "index" must become "covolume", i.e. the $`\tau\to\infty`$ constant of §2.3.

---

## 5. Why the rank proof cannot see $`\operatorname{Reg}`$ as it stands

**Proposition 5.1 (invariance of Part I).** Let $`\Gamma'\subseteq E(\mathbb Q)`$ have finite index. Chapters 2–7 of III run verbatim with $`\Gamma'`$ in place of $`\Gamma`$, and every quantity they produce is a function of the Euclidean space $`(\Gamma'\otimes\mathbb R,\langle\,,\rangle)=(E(\mathbb Q)\otimes\mathbb R,\langle\,,\rangle)`$ and of $`E`$. In particular no inequality obtained from Part I can depend on $`\operatorname{Reg}`$ and $`d`$ except through $`r`$.

Justification (extraction, not a new proof): Theorem 1.2 of III is itself stated for any $`m`$ points independent modulo torsion, and the sketch says "we may take a maximal independent set" (III lines 162–164, §1.3), so the proof is by construction a proof for every finite-index $`\Gamma'`$. Inside the proof the only entry points are III §3.3.1 ("lifts $`P_1,\dots,P_r`$ of a basis modulo torsion, $`\Gamma=\sum\mathbb ZP_i`$", used solely to choose $`M`$-division points with Gram matrix $`h_*(I+o(n^{-a}))`$, (3.5)) and Lemma 7.13 / Cor. 7.32 (cost of the terminal translation $`=`$ trace). Chapter 2 itself only asks for "$`r_{\rm alg}`$ rational points independent modulo torsion". Replacing the $`P_i`$ by $`kP_i`$ changes nothing after re-rounding in (3.5), while $`\det\operatorname{Gram}`$ is multiplied by $`k^{2r}`$.

**Remark 5.2 (Part II).** Theorem 14.3(1) lets one prescribe a positive integer dividing each $`c_i`$ and gives only $`\lvert c_i\rvert\ge R`$. Theorem 15.1 returns points $`P_i`$ whose images are near $`c_ie_i`$ (jet-lattice (C): $`\lVert p(P_i)-c_ie_i\rVert^2\le\beta R`$, CONDITIONAL). So Part II yields $`\operatorname{Reg}=\lim\prod_i\langle P_i,P_i\rangle/I^2`$ with an index $`I`$ it does not control, and no upper bound for $`\lvert c_i\rvert`$: the returns come from a packing argument on subset sums of "successive powers of two times a large integer", inside an ultralimit. No bound $`\operatorname{Reg}\le B(E)`$ can be read off.

**Remark 5.3 (what Part I proves is weaker than what RH already gives).** With $`a=\log(2\pi/\sqrt N)+\gamma`$, the explicit formula with all zeros on the line gives, for every $`L>0`$ (notation of [`asymptotic.md`](asymptotic.md) §1; CONDITIONAL on December RH),
```math
T_L=r_{\rm an}+\frac{2a}{L}+\frac{2(G(L)-D(L))}{L^2},\qquad G(L)=2\sum_{u>0}\frac{1-\cos uL}{u^2}\ge0,\quad0\le D(L)<\zeta(2),
```
hence $`T_L\ge r_{\rm an}+2a/L-2\zeta(2)/L^2`$ at every scale. Theorem 2.8 is $`\liminf\ge r_{\rm alg}`$. Once rank equality is known, any sharpening of Part I that is still a *lower* bound for $`T_L`$ is implied by $`G\ge0`$. The leading coefficient is $`\log c_r=\lim_T\bigl(Q(T)+r\log\kappa T\bigr)`$ with defect $`\Delta(T)=2\int_T^\infty G\,dt/t^3\ge0`$; what is missing is an **upper** bound for $`G`$ at finite scale in terms of points, which is the direction of Part II.

---

## 6. Upper approximants of $`M_E/\#\text{Ш}`$ at finite scale

### 6.1 Statement

Notation of [`asymptotic.md`](asymptotic.md): $`P_2(T)=\sum_{n<e^T}\frac{\Lambda_E(n)}{n\log n}(1-\tfrac{\log n}{T})^2`$, $`\kappa=e^{\gamma-3/2}`$, $`E_D(T)=2\int_T^\infty D(t)\,dt/t^3\in(0,\zeta(2)/T^2)`$, $`\theta^*(\tau)=\sum_{w\in\Lambda^*}e^{-\pi^2\tau\lVert w\rVert^2}\ge1`$.

**Proposition 6.1 (CONDITIONAL on: December RH for $`L(E,s)`$ [I], rank equality [III], finiteness of Ш [`sha-finite.txt`]; otherwise elementary).** For all $`T>0`$, $`\tau>0`$ and $`n\ge1`$ put
```math
\mathcal A(T,\tau,n)=\frac{\#E(\mathbb Q)[n]\;n^{r}}{\#\mathrm{Sel}_n(E)}\cdot\frac{1}{\Omega\prod_pc_p}\Bigl(\frac{\kappa T}{\pi\tau}\Bigr)^{r}\Theta(\tau)^2\exp\bigl(P_2(T)-2a/T+E_D(T)\bigr).
```
Then
```math
\boxed{\ \log\mathcal A(T,\tau,n)-\log\frac{M_E}{\#\text{Ш}}=\underbrace{2\int_T^\infty G(t)\frac{dt}{t^3}}_{\text{noncentral zeros}}+\underbrace{2\log\theta^*(\tau)}_{\text{dual lattice}}+\underbrace{\log\frac{\#\text{Ш}}{\#\text{Ш}[n]}}_{\text{Selmer truncation}}\ \ge0.\ }
```
All three defects are nonnegative, each tends to $`0`$ (as $`T\to\infty`$, $`\tau\to\infty`$, $`n`$ through multiples of the exponent of Ш), and $`\mathcal A`$ is defined by finite prime sums, a point count and one Selmer group order. So
```math
\frac{M_E}{\#\text{Ш}}\ \le\ \mathcal A(T,\tau,n)\quad\text{for all }(T,\tau,n),\qquad \inf\mathcal A=\frac{M_E}{\#\text{Ш}}.
```

*Proof.* [`asymptotic.md`](asymptotic.md) (1): $`P_2(T)-2a/T+E_D(T)+r\log\kappa T=\log c_r+\Delta(T)`$. Poisson: $`\Theta(\tau)^2=d^2(\pi\tau)^r\theta^*(\tau)^2/\operatorname{Reg}`$. Kummer: $`\#\mathrm{Sel}_n=n^r\#E(\mathbb Q)[n]\#\text{Ш}[n]`$. Multiply. $`\square`$

Reading hazard (L5): this is a family of computable numbers lying above $`M_E/\#\text{Ш}`$ with infimum $`M_E/\#\text{Ш}`$. It is not an inequality between $`M_E`$ and $`\#\text{Ш}`$, and I withdraw the phrase "one-sided strong BSD". What it does show is that the three positivity facts available for free ($`G\ge0`$, $`\theta^*\ge1`$, $`\#\text{Ш}[n]\le\#\text{Ш}`$) all push $`\mathcal A`$ to the same side of the true value. Dropping the Selmer factor, $`M_E\le\mathcal A\cdot\#\text{Ш}[n]`$; with $`n=1`$: $`M_E\le\Omega^{-1}\prod c_p^{-1}(\kappa T/\pi\tau)^r\Theta(\tau)^2e^{P_2(T)-2a/T+E_D(T)}`$. The statement is not circular: $`c_r`$ and the BSD formula are not used on the arithmetic side, only the definition of $`M_E`$.

**Numerical check (floating point, not a proof).** Script [`check61.py`](../checks/check61.py): $`P_2(T)`$ from brute-force $`a_p`$ (independent of the sums in [`numerics.md`](numerics.md)), $`\Theta`$ by lattice enumeration from the Gram matrices in [`numerics/curves.json`](../numerics/curves.json), $`\Delta(T)`$ from the 63 zeros listed there plus the tail of $`\sum u^{-2}`$. With $`n=1`$:

| curve | $`T`$ | $`\tau`$ | $`\log\mathcal A-\log M_E`$ | $`2\log\theta^*(\tau)`$ | $`\Delta(T)`$ from zeros | sum of defects |
|---|---:|---:|---:|---:|---:|---:|
| 389a1 | 6 | 2 | 0.02208554 | 0.00000000 | 0.02208589 | 0.02208589 |
| 389a1 | 8 | 2 | 0.01244968 | 0.00000000 | 0.01244969 | 0.01244969 |
| 389a1 | 8 | 0.2 | 0.07827342 | 0.06582374 | 0.01244969 | 0.07827343 |
| 389a1 | 8 | 0.05 | 1.83966499 | 1.82721531 | 0.01244969 | 1.83966500 |
| 389a1 | 9 | 10 | 0.01025709 | 0.00000000 | 0.01025702 | 0.01025702 |
| 5077a1 | 6 | 2 | 0.03983981 | 0.00000000 | 0.03983956 | 0.03983956 |
| 5077a1 | 8 | 0.2 | 0.80923189 | 0.78692212 | 0.02230967 | 0.80923179 |
| 5077a1 | 9 | 10 | 0.01744800 | 0.00000000 | 0.01744802 | 0.01744802 |

The column $`2\log\theta^*`$ is computed from the same theta sum as $`\mathcal A`$, so the independent content of the table is the agreement of $`\log\mathcal A-\log M_E-2\log\theta^*`$ (primes and lattice) with $`\Delta(T)`$ (zeros), to about $`10^{-7}`$ relative to the stated truncations. It confirms the constants $`\kappa`$, $`a`$, $`E_D`$ and the powers of $`\pi`$ in $`\mathcal A`$. It uses the known value $`M_E=1`$ only as the reference point. For $`\tau\ge2`$ the lattice defect is below $`10^{-8}`$: on these curves the whole finite-scale error is the zero sum.

### 6.2 What each defect is

* Zeros: $`\Delta(T)=\sum_{u>0}\tfrac{2}{u^2T^2}\,k(uT)`$ with $`k\ge0`$, $`k(x)\to1`$ as $`x\to\infty`$; power-law decay $`\sim2T^{-2}\sum u^{-2}`$.
* Dual lattice: $`2\log\theta^*(\tau)\le2\sum_{w\ne0}e^{-\pi^2\tau\lVert w\rVert^2}`$; exponential decay at rate $`\pi^2\lambda_1(\Lambda^*)^2`$.
* Selmer: an integer $`\ge1`$, equal to $`1`$ once $`\exp(\text{Ш})\mid n`$.

The first is a sum over the spectrum of "$`F`$ on $`T`$", the second over the dual of $`N`$, the third is the glue. In the function field template (Lemma 4.1) these are tied together by unimodularity of $`H`$. Here they are three unrelated nonnegative numbers. A power law cannot equal an exponential, so no choice of the two cut-offs makes $`\mathcal A`$ exact at finite scale with these kernels.

### 6.3 What each inequality between $`M_E`$ and $`\#\text{Ш}`$ needs

(Corrected 2026-12-19: the first version had this display reversed.) By the boxed identity, for one (equivalently every) triple $`(T,\tau,n)`$,
```math
M_E\ge\#\text{Ш}\iff\Delta(T)+2\log\theta^*(\tau)+\log\frac{\#\text{Ш}}{\#\text{Ш}[n]}\ \le\ \log\mathcal A(T,\tau,n),\qquad
 M_E\le\#\text{Ш}\iff\text{the same with }\ge .
```
$`\log\mathcal A`$ is computable from finite data. So $`M_E\ge\#\text{Ш}`$ needs *upper* bounds for the defects, and $`M_E\le\#\text{Ш}`$ needs a *lower* bound, better than $`0`$, for at least one of them. The free facts give only that every defect is $`\ge0`$, which decides neither. For $`M_E\ge\#\text{Ш}`$ one needs one of:

1. a bound $`c_r\ge(\ldots)`$, equivalently an upper bound for $`\sum_{u>0}\log(1+u^{-2})=\log\frac{\sqrt N\,L(E,2)}{2\pi c_r}`$, i.e. repulsion of noncentral zeros from $`s=1`$ in terms of $`\Omega\operatorname{Reg}\prod c_p/d^2`$. Nothing in I or III bounds a noncentral zero away from the centre: I Thm 11.4 is $`0\le E-r\lvert q\rvert^2\le C_E\delta^2`$ with unspecified $`C_E`$, and $`C_E`$ is exactly where $`\sum u^{-2}`$ hides.
2. or an upper bound $`\operatorname{Reg}/d^2\le(\ldots)`$ by an analytic quantity, i.e. points of controlled height and controlled index from zeros at finite scale. Remark 5.2: Part II controls neither.

Why the factor $`\#\text{Ш}`$ is invisible to both halves: every local construction (point counts on reductions, common quotients, Frobenius sectors) is identical for $`E`$ and for a locally trivial torsor (jet-lattice §5), and Part I uses only $`\Gamma\otimes\mathbb R`$ (Proposition 5.1). The integer enters only through $`\#\mathrm{Sel}_n`$, which is input to $`\mathcal A`$, not output of the method.

For $`M_E\le\#\text{Ш}`$ one would need the opposite: a positive lower bound for $`\Delta(T)`$ (an upper bound for $`c_r`$ sharper than every finite truncation gives) or for the lattice defect, matched exactly to $`\log\mathcal A`$. That is the evaluation of the limit itself.

**I found no inequality between $`M_E`$ and $`\#\text{Ш}`$ in either direction, with any constant.** Even $`M_E\ge\epsilon(N)>0`$ with explicit $`\epsilon`$ would be a new zero-repulsion theorem.

---

## 7. Most promising next step

Find the object that plays the role of the unimodular lattice $`H`$ in Lemma 4.1. Concretely, in the synthetic theory:

* the integral data are ranks and lengths ("rank $`\det A`$", Thm 13.6(1); "exactly their generic ranks and their lengths on each good local reduction", Thm 13.6(3));
* the candidate for $`N`$ is $`\operatorname{Pic}^0(\mathcal X)`$ with Arakelov pairing (Proposition 3.1), realized on packets by Prop. 2.1 / jet-lattice (A);
* the candidate for $`\det(1-F\mid T)`$ is the zero product in §4.

The test statement, which is the exact analogue of "$`F`$ acts trivially on the glue group" and is strictly weaker than strong BSD, is:

> **(Glue test, OPEN; corrected 2026-12-19.)** With $`W=\operatorname{Pic}^0(\mathcal X)`$, the number $`\dfrac{c_r\,\#W_{\rm tors}^2}{\Omega\,\lvert\operatorname{disc}(W/W_{\rm tors})\rvert}\displaystyle\prod_p\prod_C f_C\log p`$ is a positive integer.

By the corrected Proposition 3.1 this number is exactly $`M_E`$, so the test says "$`M_E\in\mathbb Z_{>0}`$" and nothing more. (The first version used $`\lvert\operatorname{disc}\operatorname{Pic}^0(\mathcal X)\rvert`$ and was false: for 11a3 it gave $`L(E,1)/\Omega=1/25`$.) Rationality of $`M_E`$ alone is already open ([`PROGRESS.md`](PROGRESS.md)).

A structural pointer (HEURISTIC). For a number field the residue of $`\zeta_K`$ is the volume of the compact group $`\operatorname{Pic}^0_{\rm Ar}(K)`$, and Tate's proof is Poisson summation on $`\mathbb A_K\supset K`$, where unimodularity is self-duality of $`\mathbb A_K/K`$. In dimension two $`\operatorname{Pic}^0(\mathcal X)`$ is discrete and its discriminant is the arithmetic volume (Proposition 3.1); the zeta function counts zero-cycles (the $`K_2`$ side), and line bundles are the $`K_1`$ side, paired by intersection. The brief's limit $`e^{P_2(\Lambda)}\Theta(\Lambda)^2`$ has exactly this shape: one zeta factor against the theta function of *pairs* of divisor classes, $`\Lambda\oplus\Lambda`$. I recall that Fesenko's two-dimensional adelic zeta integral is taken over a product of two copies of the rank-one ideles and yields $`\zeta_{\mathcal X}(s)^2`$; I did not re-read it and do not claim it supplies the missing Poisson formula.

Status of the inputs this step needs. The energy calculation ([`exact-energy.md`](exact-energy.md), §0) reports that the kernel cost $`-d(K_w(P))`$ has no exact constant term in the source, only the two-sided bound of I Thm 11.4, and independently reaches the same conclusion as §5: the arithmetic output of the December papers is a real quadratic space of dimension $`r`$ with no lattice-level statement. So the glue test cannot be attempted inside the December framework as written. The first concrete computation I would do is the function-field example of [`PROGRESS.md`](PROGRESS.md) ($`L=(1-q^{1-s})^2`$, $`\operatorname{Reg}=(\log q)^2/4`$, $`\prod c_v=4`$, rational elliptic surface with $`\mathrm{NS}`$ unimodular of rank 10, trivial lattice $`U\oplus D_6`$): there $`H=\mathrm{NS}`$, $`T=0`$, Lemma 4.1 gives $`M=1`$, and one can ask which finite-level object of the synthetic theory computes $`[T^\#:T]=\lvert\operatorname{disc}N\rvert`$ when $`T\ne0`$.

**Follow-up (2026-12-19).** The question Lemma 4.1 raises over $`\mathbb Q`$ (is there a self-dual structure that is not a formal consequence of local Tate duality and Cassels–Poitou–Tate?) is answered in [`lattice-audit.md`](lattice-audit.md) §5: no candidate found, and a no-go lemma (N1–N3) is proved there. The covolume of the lattice $`\mathcal L_S`$ of [`lattice.md`](lattice.md) does not depend on the gluing data $`(\mathrm{Ш},\rho,b)`$, so no volume computation from those two inputs can determine $`\#\mathrm{Ш}`$.
