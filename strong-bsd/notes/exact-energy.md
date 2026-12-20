# What the energy in the intersection argument determines

Working note, December 19, 2026. Strong BSD in rank $`\ge 2`$ is **OPEN**; nothing here proves it.
Every statement carries one of the labels PROVED, CONDITIONAL (inputs named), HEURISTIC, OPEN.
"PROVED" means a full argument is written here from the quoted source statements; it does not certify the sources, which are unrefereed.

Sources. `rh-sym` = *The Riemann hypothesis for elliptic curves over Q and their symmetric powers* (commit `da599f2ce`), read in
[rh-sym PDF](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf): §1.2–1.3, (9.33), Def. 9.44, Prop. 9.46 with proof, Thm 10.19(iii) and §10.11, all of Ch. 11, §12.1.
`bsd-rank` = the rank paper, §1.3, Ch. 8 opening, Thm 8.21, Cor. 7.32, Thm 14.3 (statements only).
[`spectral.md`](spectral.md) = [`spectral.md`](spectral.md); I re-derived its §§1–3 in outline and use its (1) and (3) as named inputs.

## 0. Answers in brief

1. **Energy versus prime sum (Question 1).** No identity is proved, and none with an explicit archimedean/conductor correction. The source gives a two-sided bound. With the explicit formula inserted it reads (Theorem 3.1)
```math
B(P)\;\le\;\mathcal E_w(P)\;\le\; B(P)+A(P)+\mathrm{Bad}(P)+\sum_I\xi(P_I),
```
where $`B`$ is the sum over zeros, $`A`$ the explicit archimedean form of §2, $`\mathrm{Bad}\ge 0`$ the dropped primes, and $`\xi(P_I)`$ the constant terms of the slot costs, for which the source has only an inexplicit upper bound. The upper bound can never be sharp: its excess over $`B`$ is at least $`A^{\rm off}(P)+\mathrm{Bad}(P)>0`$ (Proposition 3.3). §3 lists the seven places where equality is lost and which of them are computable.
2. **Weil form (Question 2).** The upper-bound functional $`S(P)=\mu\nu-R_{\rm av}(P)`$ *is* literally the prime side of Weil's quadratic form, for the pair of test functions $`(a;f)`$ read off from $`P`$ ((12.1), an algebraic identity). The energy itself is not proved equal to any Weil form at finite width. After averaging over translates it equals the zero side $`B`$ exactly ([`spectral.md`](spectral.md) (3)). So all zeros, hence all of $`L'/L`$, are visible. The width $`w`$ is not an independent parameter: $`\mathcal E_w(\tau_yP)=\mathcal E_{we^{y/2}}(P)`$ (Lemma 1.1), so a family in $`w`$ is a translation orbit, and $`B`$ is translation invariant. The constant $`\log c_r`$ is carried by the *dilation* family (interval length $`L`$, or decay rate $`z`$), compared at every scale with the universal archimedean model (§5).
3. **Equivalent statement and obstruction (Question 3).** The proposed obstruction "the theory sees only the zeros, so it cannot fix the leading coefficient" is false as stated: the zero multiset determines $`r`$, $`N`$, $`c_r`$ and the isogeny class (Proposition 6.1). The real obstruction is on the other side. The arithmetic output of the two December papers is a positive definite real quadratic space of dimension $`r`$, which has no invariant except $`r`$. $`\operatorname{Reg}`$, $`\#\mathrm{Ш}`$, $`\Omega`$, $`c_p`$, torsion are invariants of a lattice and of an integral model, and no lattice-level or integral statement exists in the sources (§7). Exactness of the energy at finite width, even if true, would not change this (§8).

## 1. Notation, and the exact structural rules in the source

$`Z=\mathbb R\times G`$, $`z=(t,\gamma)`$, $`d\kappa=dt\,d\gamma`$, $`R(z)=e^t`$. A profile $`P\ge 0`$ has mass $`\mu=\int P`$, comass $`\nu=\int e^tP`$, mixed degree $`q=\int e^{t/2}\gamma P`$.
$`h_w(P)=-d(K_w(P))`$ is the kernel cost at width $`w>\mu`$, and
```math
\mathcal E_w(P)=h_w(P)-(w-\mu)\nu ,\qquad F_w(P)=h_w(P)-w\nu=\mathcal E_w(P)-\mu\nu,\qquad \xi(P)=\sup_{w>\mu}F_w(P).
```
(The source writes $`E(P,t_0)`$ with $`t_0=w-\mu`$.) I use wave-type step profiles
```math
e^{t/2}P(t,\gamma)=a(t)+4\langle\gamma,f(t)\rangle,\qquad a\ge 8|f|,
```
$`a`$ a real and $`f`$ an $`\mathbb R^4`$-valued step function of bounded support (the source's $`f_0,f_E`$). $`\widehat g(u)=\int g(x)e^{iux}dx`$.
$`Z_E`$ is the multiset of signed ordinates $`u`$ of the zeros $`1+iu`$ of $`\Lambda(E,s)`$, including $`0`$ with multiplicity $`r`$; $`Z_0`$ the same for $`\zeta`$ at $`\tfrac12+iu`$. $`\alpha=\sqrt N/(2\pi)`$.
```math
B(P)=\tfrac12\sum_{u\in Z_0}|\widehat a(u)|^2+\sum_{u\in Z_E}\|\widehat f(u)\|^2 .
```

Exact statements quoted from `rh-sym` Thm 10.19(iii) and §10.11 (these are identities or sharp structural facts, not estimates):

* (S1) $`\mathcal E_w(P)\ge 0`$, nondecreasing and concave in $`w\in(\mu,\infty)`$ ((10.15)).
* (S2) $`h_{tw}(tP)=t^2h_w(P)`$ for $`t>0`$.
* (S3) right or left translation by $`z`$ multiplies $`h_w`$ by $`R(z)`$ at the same width; right translation by a unit of $`G`$ leaves it unchanged.
* (S4) $`H(K_w(P),v)=H(K_v(\check P),w)`$ ((10.44)), $`H(K,v)=\max_{X\subseteq K}(d(X)+v|X|)`$, and $`h_w(P)=\lim_{v\to\infty}\{v(w-\mu)-H(K_w(P),v)\}`$ ((10.45)).

**Lemma 1.1 (width is translation). PROVED from (S2), (S3).** Let $`\tau_y`$ translate the rescaled profile: $`(\tau_yP)(t,\gamma)=e^{-y/2}P(t-y,\gamma)`$, i.e. $`(a,f)\mapsto(a,f)(\cdot-y)`$. Then $`\mu(\tau_yP)=e^{-y/2}\mu(P)`$, $`\nu(\tau_yP)=e^{y/2}\nu(P)`$ and
```math
\mathcal E_w(\tau_yP)=\mathcal E_{we^{y/2}}(P)\qquad(w>\mu(\tau_yP)).
```
*Proof.* Let $`P_y(t,\gamma)=P(t-y,\gamma)`$, the right translate by the central element $`(y,1)`$. Then $`\mu(P_y)=\mu(P)`$, $`\nu(P_y)=e^y\nu(P)`$ and by (S3) $`h_{w'}(P_y)=e^yh_{w'}(P)`$, so $`\mathcal E_{w'}(P_y)=e^y\mathcal E_{w'}(P)`$. Now $`\tau_yP=sP_y`$ with $`s=e^{-y/2}`$. By (S2) $`h_{sw'}(sP_y)=s^2h_{w'}(P_y)=h_{w'}(P)`$, and $`(sw'-\mu(sP_y))\,\nu(sP_y)=s(w'-\mu(P))\cdot s e^{y}\nu(P)=(w'-\mu(P))\nu(P)`$. Hence $`\mathcal E_{sw'}(\tau_yP)=\mathcal E_{w'}(P)`$; put $`w=sw'`$. $`\square`$

Consequences (PROVED). (i) The one-parameter family in the width is the translation orbit of the rescaled profile; large width is the same as high frequency. (ii) $`\mathcal E_\infty(P):=\lim_{w\to\infty}\mathcal E_w(P)=\xi(P)+\mu\nu`$ is translation invariant, and by (S2) $`\mathcal E_\infty(P)=\lim_{\epsilon\to0}\epsilon^{-2}\mathcal E_w(\epsilon P)`$ for every $`w`$: it is the infinitesimal energy. (iii) Any translation-invariant quantity, in particular $`B`$, is blind to $`w`$.

## 2. The Weil form and the explicit formula, with all constants

Let $`S(P)=\mu(P)\nu(P)-R_{\rm av}(P)`$, where $`R_{\rm av}`$ is the prime-power sum (11.3) with all primes, weights $`\omega_p=1`$, averaged over right translation by $`1,i,j,ij`$. By (12.1), an algebraic identity (I rechecked the scalar and angular computations),
```math
S(P)=K_0[a,a]+\sum_{k=1}^4K_E[f_k,f_k],\qquad
 K[g,g]=\iint g(x)g(y)\,K(dy-x),
```
```math
K_0=\cosh(t/2)\,dt-\tfrac12\sum_{p,j}\frac{\log p}{p^{j/2}}(\delta_{j\log p}+\delta_{-j\log p}),\qquad
 K_E=-\sum_{p,j}b(p^j)\frac{\log p}{p^{j/2}}(\delta_{j\log p}+\delta_{-j\log p}).
```
This is the prime side of Weil's quadratic form for $`\zeta`$ (weight $`\tfrac12`$, pole term $`\cosh`$) at the test function $`a`$, plus that for $`L(E,s)`$ at each coordinate $`f_k`$.

**Proposition 2.1 (explicit formula on step functions). CONDITIONAL on RH for $`\zeta`$ and $`L(E,s)`$ (`rh-sym` Thm 1.1, Lemma 3.20) and modularity; otherwise a complete computation.**
```math
K_E[f,f]=\sum_{u\in Z_E}|\widehat f(u)|^2+A_E[f],\qquad K_0[a,a]=\tfrac12\sum_{u\in Z_0}|\widehat a(u)|^2+A_0[a],
```
```math
A_E[f]=2(\gamma-\log\alpha)\,\|f\|_2^2-\tfrac12\iint\frac{(f(x)-f(y))^2}{e^{|x-y|}-1}\,dx\,dy ,
```
```math
A_0[a]=2c_0\,\|a\|_2^2-\tfrac14\iint (a(x)-a(y))^2\,\frac{e^{-|x-y|/2}}{1-e^{-2|x-y|}}\,dx\,dy,\qquad c_0=\tfrac14\bigl(\log 8\pi+\gamma+\tfrac\pi2\bigr).
```
Hence $`S(P)=B(P)+A(P)`$ with $`A(P)=A_0[a]+\sum_kA_E[f_k]`$. $`A`$ depends on $`E`$ only through $`N`$.

*Proof.* Second primitives, as in Lemma 11.13. From $`z^2\int_0^\infty e^{-zx}H_E(x)dx=\frac{L'}{L}(E,1+z)=\frac rz+\sum_{u>0}\frac{2z}{z^2+u^2}-\log\alpha-\psi(1+z)`$ and $`\psi(1+z)-\psi(1)=\sum_{n\ge1}\bigl(\frac1n-\frac1{n+z}\bigr)`$,
```math
H_E(x)=\frac r2x^2+\sum_{u>0}\frac{2(1-\cos ux)}{u^2}+(\gamma-\log\alpha)|x|-\sum_{n\ge1}\frac{1-e^{-n|x|}}{n^2}. \tag{2.1}
```
For $`\zeta`$: $`H_0(x)=\sum_{u>0}\frac{1-\cos ux}{u^2}+c_0|x|-\tfrac12\sum_{n\ge0}\frac{1-e^{-r_n|x|}}{r_n^2}`$, $`r_n=2n+\tfrac12`$, $`c_0=\tfrac14(\log\pi-\psi(\tfrac14))`$. Pair $`H''`$ with $`g*\check g`$ by the four-corner formula. The zero terms give the spectral sums. For each $`n`$, $`\iint g(x)g(y)e^{-\rho|x-y|}-\frac2\rho\|g\|^2=-\tfrac12\iint(g(x)-g(y))^2e^{-\rho|x-y|}`$; sum over $`n`$ by monotone convergence. The double integrals converge for step functions (logarithmic singularity at a jump). $`\square`$

Checks. (a) $`z\to\tfrac12`$ in the scalar transform reproduces $`\sum_\rho\rho^{-1}=1+\tfrac\gamma2-\tfrac12\log4\pi`$. (b) The linear coefficient in (2.1) is Corollary 1.4's. (c) For $`0<x<\log 2`$ there are no prime powers, so $`H_E(x)=0`$ and (2.1) gives the *universal short-scale law*
```math
\mathfrak B(x):=4\sum_{u>0}\frac{1-\cos ux}{u^2}=2g_N(x)-rx^2,\qquad g_N(x):=(\log\alpha-\gamma)x+\sum_{n\ge1}\frac{1-e^{-nx}}{n^2}\qquad(0<x<\log2). \tag{2.2}
```

## 3. The exact relation between energy and prime sum

**Theorem 3.1 (sandwich). CONDITIONAL on `rh-sym` (10.15), Prop. 9.46/Lemma 11.9, (12.1), Prop. 2.1 above, and [`spectral.md`](spectral.md) (1).** For a wave-type step profile $`P`$, any subdivision into bands $`I`$ short enough for Lemma 11.9, and every $`w>\mu(P)`$,
```math
B(P)\ \le\ \mathcal E_w(P)\ \le\ \mathcal E_\infty(P)\ \le\ B(P)+A(P)+\mathrm{Bad}(P)+\sum_I\xi(P_I). \tag{3.1}
```
Here $`\mathrm{Bad}(P)=\sum_{p\notin\mathcal P}\sum_{j}\frac{\log p}{p^{j/2}}\int\bigl[a(x)a(x+j\log p)+2b(p^j)\langle f(x),f(x+j\log p)\rangle\bigr]dx\ \ge 0`$ restores the primes outside the good set $`\mathcal P`$ of Thm 9.1.

*Proof.* Lower bound: [`spectral.md`](spectral.md) (1) (it sharpens $`\mathcal E\ge0`$ and Theorem 1.10's $`\mathcal E\ge r|q|^2`$ by cancelling every zero with thin far translates). Middle: (S1). Upper: (11.4) with initial profile zero, averaged over the four unit translates (which fix $`F_w`$ and the $`\xi(P_I)`$), gives $`F_w(P)\le\sum_I\xi(P_I)-\widetilde R_{\rm av}(P)`$ with primes restricted to $`\mathcal P`$; add $`\mu\nu`$, take the supremum over $`w`$, and use $`\mu\nu-\widetilde R_{\rm av}=S+\mathrm{Bad}=B+A+\mathrm{Bad}`$. $`\mathrm{Bad}\ge0`$ because $`|b|\le2`$ and $`|f|\le a/8`$. $`\square`$

**Where equality is lost.** The upper bound is assembled from (9.42) → (11.4) → Thm 11.4. The losses:

| # | Step | What is dropped | Computable? |
|---|---|---|---|
| L1 | Prop. 9.46, "sum of the cokernel lengths on prescribed intervals at the primes is at most this loss" (§5.3) | everything in the loss of the saturated quotient that is not a cokernel length at a good prime on the chosen duration: in particular any archimedean defect | not in the source |
| L2 | (9.43), area comparison | only a lower bound for the length defect of a row of cells; enlarging packets "cannot decrease the defect" | not in the source |
| L3 | (9.42)/(11.4) star | old–new coincidences at primes with $`\log p\le d_P`$ ("with two old cells their overlap would enter the defect without giving any further loss") | the terms are explicit prime sums, but the saving itself is not proved |
| L4 | restriction to $`\mathcal P`$, weights $`\omega_p\in[1-p^{-1},1]`$ | bad primes and a finite exceptional set; this is $`\mathrm{Bad}(P)`$ | explicit |
| L5 | interval costs $`\xi(P_I)\le A(P_I^2)\le C_{E,n,c,C,h}`$ (Lemma 11.11) | the constant term of each slot cost is bounded by a compactness/subadditivity argument with no numerical value | **not computed anywhere**; this is the main unknown |
| L6 | global bound $`\mathcal E\ge0`$ (Thm 10.19) | Hodge-index type inequality from symmetry and convexity; no formula for the defect | not in the source |
| L7 | rectangle errors $`O(1+\min(\vert I\vert ,\vert J\vert ))`$ in Lemma 11.13 | nothing: this is exactly $`A(P)`$ plus the oscillating zero terms, Prop. 2.1 | explicit |

So the answer to Question 1 is: **only the two-sided bound**, and the missing terms are not of the form "explicit archimedean/conductor term". L7 and L4 are explicit. L1, L2, L5, L6 are genuinely uncomputed. The constant $`C_E`$ of Theorem 1.10 is inexplicit because of L5.

**Lemma 3.2 (a short band). CONDITIONAL as Theorem 3.1.** If $`P_I`$ is supported on a band shorter than $`\log 2`$, then $`S(P_I)=\mu\nu`$, $`B(P_I)=\mu(P_I)\nu(P_I)-A(P_I)`$, and
```math
-A(P_I)\ \le\ \xi(P_I)\ \le\ C .
```
*Proof.* No prime-power lag fits, so $`R(P_I)=0`$ and $`S=\mu\nu=B+A`$. Then $`\xi(P_I)+\mu\nu=\mathcal E_\infty(P_I)\ge B(P_I)`$. $`\square`$
This improves the source's $`\xi\ge-\mu\nu`$ and is explicit: $`-A(P_I)`$ contains $`2\log\alpha\,\|f\|^2`$, so the conductor is visible on every short band.

**Remark 3.2a (the slot axiom has the same shape). CONDITIONAL as Lemma 3.2; normalizations matched by me, not by the source.** The restriction families are specified by inequalities, not by values: rule 6 of Definition 6.25, in the form (6.65), reads $`d(S_B(w))\le\rho M_B\,[\,w+C_0h\log(2/\ell)\,]`$ for a box of thickness $`h`$, band length $`\ell`$, comass $`M_B`$, with "$`C_0`$ absolute" coming from Theorem 4.41 as an existence statement. So $`\xi(\text{box})\le C_0M_Bh\log(2/\ell)`$. For a phase-independent box, $`a\approx e^{t_0/2}h`$ on the band, $`\|a\|^2\approx hM_B`$, and a direct computation with $`k_0(x)\sim1/(2|x|)`$ gives
```math
-A_0[a]=\tfrac12\,hM_B\log(1/\ell)\,(1+o(1))\qquad(\ell\to0).
```
Lemma 3.2 therefore gives the matching lower bound $`\xi(\text{box})\ge\tfrac12hM_B\log(1/\ell)(1+o(1))`$. Two consequences: the $`\log(2/\ell)`$ in the axiom is the archimedean self-term of Weil's formula, and the absolute constant must satisfy $`C_0\ge\tfrac12`$. The second is a falsifiable consistency test between `rh-sym` Theorem 4.41 and [`spectral.md`](spectral.md) (1). Hypothesis X of §8 predicts that $`\tfrac12`$ is sharp.

Where the source's bound comes from (read, not checked): in (4.121)–(4.122) the height of a packet on the band $`(a,b)`$ is bounded by $`Q_D+CM(m\log(2/\ell)+\log(1/\epsilon))`$, where $`Q_D=\frac1{2d}\sum_\rho\bigl|\int D(r)r^{-\rho}\frac{dr}r\bigr|^2=\tfrac12mMR_F+O(mM\log(2/\ell))`$ is the sum over the zeros of the completed Dedekind zeta function of the auxiliary field $`F`$ for the box indicator $`D`$. So the slot constant is of spectral origin in the source as well, but both the $`O(\cdot)`$ and $`C`$ are unspecified absolute constants of the same order as the quantity itself when $`R_F`$ is removed. The numerical $`C_0`$ is therefore not available without redoing Chapter 4 with explicit constants.

**Proposition 3.3 (the upper bound is never sharp). CONDITIONAL as Theorem 3.1.** For every subdivision,
```math
\Bigl[B+A+\mathrm{Bad}+\sum_I\xi(P_I)\Bigr]-B\ \ge\ A^{\rm off}(P)+\mathrm{Bad}(P),\qquad
 A^{\rm off}(P)=\sum_{I\ne J}\iint_{I\times J}\Bigl[\tfrac12a(x)a(y)k_0(x-y)+\langle f(x),f(y)\rangle k_E(x-y)\Bigr]dx\,dy,
```
with $`k_0(x)=e^{-|x|/2}/(1-e^{-2|x|})`$, $`k_E(x)=1/(e^{|x|}-1)`$, and $`A^{\rm off}(P)\ge\frac{15}{32}\sum_{I\ne J}\iint a\,a\,k_0>0`$ as soon as two bands carry mass.
*Proof.* By Lemma 3.2, $`A(P)+\sum_I\xi(P_I)\ge A(P)-\sum_IA(P_I)`$, the off-diagonal part of the bilinear form; for disjoint supports $`A_0[a_I,a_J]=\tfrac12\iint a_Ia_Jk_0`$ and $`A_E[f_I,f_J]=\iint f_If_Jk_E`$. Use $`k_E\le 2k_0`$ and $`|\langle f(x),f(y)\rangle|\le a(x)a(y)/64`$. $`\square`$
$`A^{\rm off}`$ is the archimedean "coincidence" between distinct bands, the term dropped in L1. It grows like $`\tfrac12\|a\|^2\log(1/h)`$ as the mesh $`h\to0`$, which is why the source keeps $`h`$ fixed.

## 4. Is the energy a Weil quadratic form?

* **PROVED (identity (12.1)).** $`S(P)`$ is the prime side of the Weil form of $`(a;f_1,\dots,f_4)`$. For general dependence on the phase, the Peter–Weyl components of $`P`$ would be paired with the symmetric power $`L`$-functions; not needed here.
* **OPEN.** Whether $`\mathcal E_w(P)`$ equals $`B(P)`$, or $`B`$ plus a specified form, at finite width. In the function-field model of Example 1.6 the equality $`-\deg K_w(D)-(w-\mu)\nu=-(D^\circ)^2/2`$ is exact and independent of $`w`$. In the arithmetic system only (3.1) is known.
* **CONDITIONAL ([`spectral.md`](spectral.md) (3)).** $`\mathcal G(P):=\lim_n\limsup_D\mathcal E(n^{-1}\sum_{j\le n}\tau_{jD}P)=B(P)`$. So the zero side alone, with the archimedean term removed, is an exact limit of normalized degrees at each fixed shape and scale.
* **Consequence (CONDITIONAL on the same).** $`\mathcal G`$ is a translation-invariant positive quadratic form whose spectral measure is $`\tfrac12\sum_{Z_0}\delta_u`$ on $`a`$ and $`\sum_{Z_E}\delta_u`$ on each $`f_k`$. The completion of step profiles modulo null vectors is $`\ell^2`$ of the distinct zeros weighted by multiplicity, with translation acting by $`e^{iuy}`$: the theory realizes the generator $`D`$ of translations as a self-adjoint operator with spectrum $`Z_E`$. All of $`L'/L`$ is visible.
* **Finite-scale dictionary (CONDITIONAL on the same).** With $`P_{L,v}`$ the profile $`(a,f)=(8,v)1_{(0,L)}`$, $`|e|=1`$, and $`T_L=2H_E(L)/L^2`$ the December statistic,
```math
L^2T_L+2g_N(L)=\mathcal G(P_{L,e})-\mathcal G(P_{L,0})\qquad\text{for every }L>0, \tag{4.1}
```
by (2.1), since the right side is $`rL^2+\mathfrak B(L)`$. This is exact at each finite $`L`$, but it is a tautology on the arithmetic side: $`T_L`$ is a finite sum of the $`a_p`$, which are the input of the theory.

## 5. What carries $`\log c_r`$

All three formulas are CONDITIONAL only on Prop. 2.1's inputs (and on [`spectral.md`](spectral.md) (3) when $`\mathfrak B`$ is read as an energy).

(C1) Resolvent form, [`spectral.md`](spectral.md) (4): $`\log c_r=\lim_{s\to\infty}\bigl(s\log\alpha+\log\Gamma(1+s)-r\log s-\sum_{u>0}\log(1+s^2/u^2)\bigr)`$.

(C2) Length integral. From the scale note’s identity (verified: Perron for the Riesz mean of order two gives $`P_2(\Lambda)=r(\tfrac32-\gamma-\log\Lambda)+\log c_r+o(1)`$, and $`\int_0^\Lambda T_L\,dL/L=-P_2(\Lambda)`$ term by term) and $`T_L=r+(\mathfrak B(L)-2g_N(L))/L^2`$,
```math
\log c_r=-r\bigl(\tfrac32-\gamma\bigr)+r\log\log 2-\int_{\log 2}^{\infty}\bigl(\mathfrak B(L)-2g_N(L)\bigr)\frac{dL}{L^3}. \tag{5.1}
```
The lower limit may be any $`\epsilon\le\log2`$ with $`r\log\epsilon`$ in place of $`r\log\log2`$, by (2.2).

(C3) Exponential waves. For $`f_z(x)=\sqrt{2z}\,e^{-zx}1_{x>0}`$ (a limit of step profiles), $`|\widehat f_z(u)|^2=2z/(z^2+u^2)`$, so $`\sum_{Z_E}|\widehat f_z(u)|^2=2\frac{d}{dz}\log\Lambda(E,1+z)`$, and on the prime side $`K_E[f_z,f_z]=2\frac{L'}{L}(E,1+z)`$. Thus $`\log L(E,1+z)=-\tfrac12\int_z^\infty K_E[f_\zeta,f_\zeta]\,d\zeta`$ and $`\log c_r=\lim_{z\to0}(\log L(E,1+z)-r\log z)`$.

Reading. $`\log c_r`$ is not an energy and not a degree. It is a renormalized integral of energies along a **dilation** family, with counterterm $`r\log(\text{scale})`$, and the constant of integration is fixed by the boundary condition (2.2): below scale $`\log2`$ the spectral form coincides with the universal archimedean model, which depends only on $`N`$. So $`\alpha c_r`$ is a relative regularized determinant of $`D`$ against that model. Of the three candidates in the brief:

* a determinant along the scaling flow $`x\mapsto x+\text{const}`$: the relevant determinant is $`\det(z-iD)`$ for the generator $`D`$ of that flow, and (C3) is its logarithmic derivative in $`z`$. The flow itself acts trivially on $`B`$.
* a one-parameter family in the width $`w`$: no. By Lemma 1.1 it is the translation orbit; $`B`$ does not see it. What does depend on $`w`$ is the non-spectral excess $`\mathcal N_w(P)=\mathcal E_w(P)-B(P)\ge0`$, about which nothing is proved beyond (3.1).
* an integral over the length $`L`$: yes, (5.1).

**Numerical check of the prime side (light computation, one process, 20 s).** Script [`p2check.py`](../checks/p2check.py), primes to $`1.5\cdot10^5`$. The check also shows the next term, $`P_2(\Lambda)=r(\tfrac32-\gamma-\log\Lambda)+\log c_r+2(\log\frac{2\pi}{\sqrt N}+\gamma)/\Lambda+O(\Lambda^{-2})`$.

| curve | $`\Lambda`$ | $`P_2(\Lambda)`$ | main term | difference | $`2(\log\frac{2\pi}{\sqrt N}+\gamma)/\Lambda`$ |
|---|---:|---:|---:|---:|---:|
| 37a1, $`r=1`$, $`c_1=0.30600`$ | 8 | −2.20818 | −2.34083 | +0.1327 | +0.1524 |
| | 11.918 | −2.64607 | −2.73947 | +0.0934 | +0.1023 |
| 389a1, $`r=2`$, $`c_2=0.75932`$ | 8 | −2.74358 | −2.58865 | −0.1549 | −0.1417 |
| | 11.918 | −3.48681 | −3.38593 | −0.1009 | −0.0951 |

The residual after the $`1/\Lambda`$ term is $`\approx-1.26/\Lambda^2`$ for 37a1 at both scales, consistent with $`\tfrac12(4\sum_{u>0}u^{-2}-\pi^2/3)/\Lambda^2`$. The values of $`c_r`$ are standard table values typed in by hand, not recomputed.

## 6. The proposed obstruction is not literally true

**Proposition 6.1. PROVED given the functional equation, order one, RH and the Euler product (standard, plus `rh-sym` Thm 1.1).** The multiset $`Z_E`$ determines $`r`$, $`N`$, $`c_r`$, the function $`L(E,s)`$, and the isogeny class of $`E`$.
*Proof.* $`r`$ is the multiplicity of $`0`$. Pairing opposite zeros, $`\Lambda(E,1+s)=\alpha c_r\,s^r\prod_{u>0}(1+s^2/u^2)`$, the exponential factor being excluded by $`\Lambda(1+s)=\pm\Lambda(1-s)`$. Since $`L(E,1+s)\to1`$, Stirling gives $`D(s):=\sum_{u>0}\log(1+s^2/u^2)=s\log s+(\log\alpha-1)s+(\tfrac12-r)\log s+\tfrac12\log2\pi-\log c_r+o(1)`$: the coefficient of $`s`$ gives $`\alpha`$, the constant gives $`c_r`$. Then $`L`$ is determined, hence all $`a_p`$, hence the isogeny class (Faltings). $`\square`$

So two $`L`$-functions with the same zeros and different leading coefficients do not exist, and the thin-limit energies determine $`c_r`$. The analytic side is completely visible. What fails is different, and is stated next.

## 7. The statement equivalent to strong BSD, and the actual obstruction

**Equivalent statement (CONDITIONAL on §§2–5).** Strong BSD for $`E`$ is equivalent to
```math
-r\bigl(\tfrac32-\gamma\bigr)+r\log\log2-\int_{\log2}^\infty\Bigl(\mathcal G(P_{L,e})-\mathcal G(P_{L,0})-rL^2-2g_N(L)\Bigr)\frac{dL}{L^3}
 =\log\frac{\Omega_E\operatorname{Reg}_E\,\#\mathrm{Ш}\,\prod_pc_p}{\#E(\mathbb Q)_{\rm tors}^2}. \tag{7.1}
```
The left side is built from normalized degrees of the restriction system, $`N`$ and $`r`$. Equivalently, in the scale note’s form, $`\exp P_2(\Lambda)\,\Theta(\Lambda)^2\to(\pi e^{3/2-\gamma})^r\Omega\,\#\mathrm{Ш}\prod c_p`$ with $`P_2`$ written through (4.1). I cannot prove (7.1) or reduce it to something simpler. The reasons are the following facts.

**Fact 7.1 (the arithmetic output is a quadratic space, which has no invariants). PROVED (trivial), as a statement about what the cited results can give.** The lower bound in `rh-sym` Thm 1.10 and the rank paper's comparison (Cor. 7.32, Thm 8.21, Thm 13.6 as I read their statements) relate the central part of the energy, the form $`r|q|^2`$ on mixed degrees, to $`V=E(\mathbb Q)\otimes\mathbb R`$ with the Néron–Tate form. Any two positive definite real quadratic spaces of dimension $`r`$ are isometric. So every statement of the type "the central energy space is isometric to $`V`$" is equivalent to $`r=\operatorname{rank}`$ and contains nothing more. $`\operatorname{Reg}`$ is the squared covolume of the lattice $`E(\mathbb Q)/\mathrm{tors}\subset V`$. Replacing the lattice by a sublattice of index $`m`$ leaves $`L(E,s)`$, all energies and $`(V,\hat h)`$ unchanged and multiplies $`\operatorname{Reg}`$ by $`m^2`$. Hence no argument that uses the points only through $`(V,\hat h)`$ and the energies can reach (7.1). It must use saturation, i.e. that the lattice is *all* of $`E(\mathbb Q)`$, and must produce $`\#\mathrm{Ш}`$ at the same time (index and $`\mathrm{Ш}`$ trade against each other under isogeny by Cassels' theorem). This is Selmer-type information.

**Fact 7.2 (the point-recovery step is qualitative).** The only place in `bsd-rank` where actual rational points are produced is Chs. 14–15. Thm 14.3 ends with "In Part 1 we make no assertion about the fraction of the bundle occupied by a return." The returns come from a packing/pigeonhole argument; nothing is counted. (Statement read; proofs not checked.)

**Fact 7.3 (energies are isogeny-blind as far as proved; the right side is not, factor by factor).** Every proved statement about $`\mathcal E_w(P)`$ in `rh-sym` is in terms of $`B`$, $`A`$, $`\mathrm{Bad}`$ and inexplicit constants, i.e. of $`L(E,s)`$. $`\Omega`$, $`\operatorname{Reg}`$, $`\prod c_p`$, $`\#\mathrm{Ш}`$, torsion each change under isogeny and are not functions of $`L`$. If any of them is visible in the system at all, it can only be through the non-spectral excess $`\mathcal N_w(P)=\mathcal E_w(P)-B(P)`$, which the thin limit kills. Whether $`\mathcal N_w`$ depends on $`E`$ inside its isogeny class is OPEN (I found no statement either way).

**Fact 7.4 (the function-field mechanism does not transplant verbatim). PROVED (trivial).** Over a function field the leading coefficient becomes $`\operatorname{Reg}\cdot\#\mathrm{Br}`$ through one piece of integral linear algebra: a unimodular $`\mathbb Z_\ell`$-lattice $`W`$ with an integral isometry $`F`$, semisimple at $`1`$, has $`\det(1-F\mid W/W^F)=\operatorname{disc}(W^F)\cdot\#(W_F)_{\rm tors}`$ up to a unit. Here the role of $`F`$ is played by the translation flow $`U_y=e^{iyD}`$. A discrete subgroup of the Hilbert space stable under all $`U_y`$ is fixed pointwise (each orbit is connected and lies in a discrete set), so it lies in $`\ker D`$. An integral structure can therefore be stable at most under a discrete semigroup of translations, the natural one being $`\{\log n\}`$, i.e. the operators $`n^{iD}`$. This is the same condition as the scale note’s: the needed information is exact at every prime, not asymptotic.

**Fact 7.5 (homogeneity).** By (S2) every quantity of the theory is homogeneous of degree two under $`(w,P)\mapsto(tw,tP)`$, and ranks and degrees are divided by the multiplier of the family. The logarithm of the order of a fixed finite group is an unnormalized degree and disappears under this normalization. This is why $`\log c_r`$ can only appear as a renormalized scale integral (§5), and why $`\log\#\mathrm{Ш}`$, $`\log c_p`$, $`\log\#\mathrm{tors}`$ have no visible carrier. HEURISTIC as an explanation; the homogeneity itself is (S2).

**Finite-scale remark (PROVED, elementary).** The energies of profiles whose log-frequency support has diameter $`\le\log X`$ see, through $`B`$, only $`N`$ and the $`a_p`$ with $`p^j\le X`$. For every $`X`$ there are non-isogenous curves with the same conductor and the same $`a_p`$ for all $`p\le X`$: take $`E_D:y^2=x^3+D`$ with $`D`$ a product of $`k>\pi(X)`$ distinct primes $`p_i\ge5`$, and twist by $`d^*=\pm d\equiv1\pmod 4`$ for $`d\mid D`$. At $`p\mid d`$ the type changes from II to IV$`^*`$, still additive with conductor exponent $`2`$; the twist is unramified at $`2`$, $`3`$ and at $`p\mid D`$, $`p\nmid d`$; so $`N`$ is unchanged. The map $`d\mapsto(\chi_{d^*}(p))_{p\le X,\,p\nmid 6D}`$ is a homomorphism from $`(\mathbb Z/2)^k`$ to a group of order $`\le2^{\pi(X)}`$, so some $`d\ne1`$ has $`\chi_{d^*}(p)=1`$ for all those $`p`$, and $`a_p=0`$ for both curves at $`p\mid 6D`$. The twist is not isogenous to $`E_D`$ because $`d^*\notin\{1,-3\}\cdot\mathbb Q^{\times2}`$. So no finite range of scales constrains $`r`$ or $`c_r`$; only the whole function $`L\mapsto T_L`$ does.

## 8. The exactness hypothesis, and why it would not help

**Hypothesis X (OPEN).** $`\mathcal E_w(P)=B(P)`$ for all regular $`P`$ and $`w>\mu(P)`$, as in the function-field model.
It would give the closed formula $`\xi(P_I)=-A(P_I)`$ for every band shorter than $`\log2`$, would make the total dropped saving in (9.42) equal to $`A^{\rm off}+\mathrm{Bad}`$ plus the L3 terms, and would make $`C_E`$ explicit. I could not decide it from the source: $`\xi`$ is defined as a limit of degrees of saturated quotients and is only bounded there. If $`\mathcal E_\infty`$ is a quadratic form, then $`\mathcal E_\infty-B`$ is a translation-invariant positive form with no atoms in its spectral measure (the thin limit kills it); X says it is zero.

X passes every test the source provides. Each check below is PROVED as a statement about the candidate value $`B`$, for wave-type profiles; none proves X.

* (S1)–(S4): $`B`$ is constant in $`w`$, quadratic, translation invariant, and invariant under reversal $`(a,f)(t)\mapsto(a,\bar f)(-t)`$.
* Submodularity of $`\xi`$ (§11.2 of `rh-sym`), scalar profiles on one short band: with $`\xi=-A_0`$, the term $`\|a\|^2`$ is additive under $`(\vee,\wedge)`$ and $`\iint(a(x)-a(y))^2k_0`$ is a Dirichlet form with positive jump kernel, so $`\xi(a\vee b)+\xi(a\wedge b)\le\xi(a)+\xi(b)`$.
* Subadditivity of the functional of Definition 11.10: it becomes $`(1-2c_0)\int u+\tfrac14\iint(\sqrt{u(x)}-\sqrt{u(y)})^2k_0`$, and $`u\mapsto\iint(\sqrt{u(x)}-\sqrt{u(y)})^2k_0`$ is subadditive by the triangle inequality in $`\mathbb R^2`$.
* Lemma 11.9 (increment of cost), for $`Q`$ one short band disjoint from $`P`$, after the four-translate average: under X, polarizing $`S=B+A`$ turns it into $`2A[P,Q]+(\text{mixed prime terms with }\log p\le d_P\text{ or }p\notin\mathcal P)\ge0`$, which holds because both are positive pairings of the positive profiles ($`|b|\le2`$, $`|f|\le a/8`$, $`k_E\le2k_0`$).

Arakelov reading (HEURISTIC). Under X the energy is $`\mu\nu`$ minus the prime savings minus an archimedean term $`A`$: $`A^{\rm off}>0`$ is the archimedean intersection of distinct bands, and $`A(P_I)`$, typically negative on a short band, is the regularized self-term, as for a Green function $`-\log|x-y|`$.

Even granting X, strong BSD is not closer: $`B`$ is already exactly recoverable (§4), $`B`$ is a function of the zeros, and Proposition 6.1 shows the zeros already give $`c_r`$. Exactness of the *analytic* functional is not the missing ingredient. The missing ingredient is a second, arithmetic evaluation of the same scale integral, and by Fact 7.1 it has to be a lattice-level (Selmer-level) statement.

## 9. Status and next step

* PROVED from quoted source statements: Lemma 1.1 and its consequences; Facts 7.1 and 7.4; the finite-scale remark.
* PROVED as statements about the candidate value $`B`$ only: the four consistency checks of Hypothesis X in §8.
* CONDITIONAL on `rh-sym` (named results) and [`spectral.md`](spectral.md) (1), (3): Prop. 2.1, Thm 3.1, Lemma 3.2, Remark 3.2a (including the test $`C_0\ge\tfrac12`$), Prop. 3.3, (4.1), (5.1), Prop. 6.1, the equivalence (7.1).
* OPEN: Hypothesis X; isogeny dependence of $`\mathcal N_w`$; (7.1) itself, i.e. strong BSD.
* Not verified: the proofs in `rh-sym` and `bsd-rank` behind the quoted statements; [`spectral.md`](spectral.md) §§1–3 line by line against the fine print of Lemma 11.9; the table values of $`c_r`$.

**Most promising next step.** Stop asking the energies for more exactness. The one lattice-sensitive step in the December papers is the return/packing argument of `bsd-rank` Chs. 14–15, where translations by actual rational points are compared with their actions modulo a prime, and it is a pigeonhole. An exact version of that comparison is a count of $`E(\mathbb Q)`$ inside $`\prod_{p\le X}E(\mathbb F_p)`$, which is what the finite-duality identity of [`volume.md`](volume.md) §2 expresses through a relaxed Selmer group. So the concrete target is: express the left side of (7.1) scale by scale through (4.1), and match it against that finite Poitou–Tate count with an error that is summable in $`dL/L`$. This puts $`\#\mathrm{Ш}`$ and the lattice index on the arithmetic side together, as Fact 7.1 requires. An independent test that would sharpen Fact 7.3 and audit the inputs (not cheap: it needs Chapter 4 redone with explicit constants, see Remark 3.2a): extract the numerical value of the absolute constant $`C_0`$ from the proof of `rh-sym` Theorem 4.41. If the proof gives $`C_0<\tfrac12`$ in the normalization of Remark 3.2a, then `rh-sym` and [`spectral.md`](spectral.md) (1) contradict each other; if it gives exactly the archimedean constant, Hypothesis X holds on a single slot.
