# Check of the lattice and the self-duality question

This checks [`lattice.md`](lattice.md), using §2 of [`torsor-duality.md`](torsor-duality.md) and §2 of [`twists.md`](twists.md). The check excludes [`lattice-dual.md`](lattice-dual.md) and `lattice-check.cc`.

Labels: **PROVED** = I re-derived every step here. **CONDITIONAL** = correct given the named inputs. **UNVERIFIED** = not checked. **HEURISTIC**, **OPEN** as usual. Throughout, $`\mathrm{Ш}(E/\mathbb Q)`$ is assumed finite, as in the audited note; every PROVED below is under that hypothesis where $`h`$ occurs.

**Strong BSD is OPEN. Nothing here proves it or any inequality between $`M_E`$ and $`\#\mathrm{Ш}`$.**

## 0. Result

| item | statement in [`lattice.md`](lattice.md) | verdict |
|---|---|---|
| 1 | §1 (2): $`\lvert Y_B/nY_B\rvert=\lvert J_B[n]\rvert`$ for all $`n`$; $`Y_B\simeq J_B^\vee`$ as groups, split or not | **PROVED** (§1 below). Kummer-representative step correct. Poitou–Tate step correct at $`p=2`$ and at the real place. |
| 2 | §§2–3: (3), (4), (5), bad primes, real component | **PROVED** (§2). I also give a second proof of (4) that uses no duality and not even $`\lvert Y_B\rvert`$. |
| 3 | §4 (6): one integer matrix $`F`$, $`E(\mathbb F_{p^j})\simeq T/(F^j-1)T`$ for all $`j`$ | **PROVED** (§3), including supersingular $`p`$, $`p\mid a_p`$, $`p=2,3`$. $`T=\operatorname{End}_{\mathbb F_p}(E)`$, so (6) is Lenstra's theorem. Independent computation: 155 cases on four non-CM curves, 0 mismatches. |
| 4 | §5 (9) | **PROVED** (a determinant; no arithmetic beyond (4)). |
| 4 | §5 (10), (11) | **CONDITIONAL** on RH for $`L(E,s)`$ and $`\operatorname{ord}_{s=1}L=r`$ (the October and December manuscripts), plus the classical analytic properties of $`L(\operatorname{Sym}^2E,s)`$ at the edge for (11). Derivations re-checked; sign and $`\sqrt2`$ agree with Goldfeld's theorem and with a floating-point check. |
| Q | self-dual structure (i) or no-go (ii) | **(ii), PROVED** as Lemmas N1–N4 in §5. No candidate for (i) found (**OPEN**). |

I found **no error** in [`lattice.md`](lattice.md). Three minor points for its author (none changes a statement):

* $`C_E`$ in (10), (11) is not defined in the note. It has to be $`C=L^{(r)}(E,1)/r!`$ of [`twists.md`](twists.md) line 11.
* §2 says "By (2) the index is $`\lvert J_{B_S}\rvert`$". True, but the index is $`\lvert Y_{B_S}\rvert=h\lvert B_S\rvert/\lvert I\rvert`$ by the elementary sequence $`0\to B/I\to Y_B\to A\to0`$. No duality is used in (4). See Lemma N1: (4) does not depend on $`\rho`$ or the $`b_i`$ at all.
* (10) needs RH for $`L(E,s)`$, not only the rank input. The note cites §1 of [`asymptotic.md`](asymptotic.md), which assumes it; say so next to (10).

## 1. Item 1: equation (2)

Notation as in the note: $`M=E(\mathbb Q)`$, $`A=\mathrm{Ш}=\bigoplus\langle a_i\rangle`$, $`\lvert a_i\rvert=m_i`$, $`c_i\in\operatorname{Sel}_{m_i}`$ above $`a_i`$, local points $`x_{i,v}\in E(\mathbb Q_v)`$ with $`\delta_{m_i}(x_{i,v})=\operatorname{loc}_vc_i`$, $`B=\prod_{v\in\Sigma}B_v`$ finite quotients, $`b_i`$ the image of $`(x_{i,v})_v`$, $`I=\rho(M)`$, $`g_i=(n,m_i)`$.

**(1a) PROVED, elementary.** $`0\to B/I\to Y_B\to A\to0`$ is exact. Send $`(z,x)\mapsto\sum z_ia_i`$. If $`m_i\mid z_i=m_it_i`$ then $`(z,x)\equiv(0,x-\sum t_ib_i)`$, so the kernel is the image of $`B`$. And $`(0,x)=\sum t_i(m_ie_i,b_i)+(0,\rho P)`$ forces $`t=0`$, so $`x\in I`$. Hence $`\lvert Y_B\rvert=h\lvert B\rvert/\lvert I\rvert`$.

**(1b) PROVED, elementary.** In $`Y_B/nY_B`$ the kernel of the map to $`A/nA=\bigoplus\mathbb Z/g_i`$ consists of classes with $`g_i\mid z_i`$. Write $`z_i=\alpha_im_i+\beta_in`$. Then $`(z,x)\equiv(0,x-\sum\alpha_ib_i)`$, so the kernel is the image of $`B`$. An element $`(0,x)`$ is zero in $`Y_B/nY_B`$ iff $`(0,x)=\sum t_i(m_ie_i,b_i)+(0,\rho P)+n(z',x')`$, which forces $`n\mid t_im_i`$, that is $`(n/g_i)\mid t_i`$. So the kernel is $`B/(nB+I+\sum_i(n/g_i)\mathbb Zb_i)`$.

**(1c) PROVED: the Kummer-representative step.** Let $`\varphi:E[m]\to E[n]`$ be $`[m/g]`$ followed by $`E[g]\subset E[n]`$, $`g=(n,m)`$. For $`x\in E(\mathbb Q_v)`$ choose $`y`$ with $`my=x`$. Then $`\varphi_*\delta_m(x)`$ is the class of $`\sigma\mapsto(m/g)(\sigma y-y)=\sigma y'-y'`$ with $`y'=(m/g)y`$, and $`ny'=(n/g)\,g\,y'=(n/g)x`$. So
```math
\varphi_*\delta_m(x)=\delta_n\big((n/g)x\big).
```
This is the note's "division point of the original local representative". It is well defined: $`x`$ is defined modulo $`mE(\mathbb Q_v)`$ and $`(n/g)m=n(m/g)`$. Globally $`\varphi_*c_i\in H^1(\mathbb Q,E[n])`$ maps to $`(m_i/g_i)a_i`$ in $`H^1(\mathbb Q,E)`$, because $`\varphi`$ is the restriction of $`[m_i/g_i]`$ on $`E`$. It is locally Kummer, so it lies in $`\operatorname{Sel}_n`$, and its image in $`B/nB`$ is $`(n/g_i)b_i`$. The classes $`(m_i/g_i)a_i`$ generate $`A[n]`$, and $`0\to M/nM\to\operatorname{Sel}_n\to A[n]\to0`$. Hence
```math
\operatorname{im}(\operatorname{Sel}_n\to B/nB)=\big(I+\textstyle\sum_i(n/g_i)\mathbb Zb_i+nB\big)/nB ,
```
which with (1b) is the first line of (2).

**(1d) PROVED: the Poitou–Tate step, including $`2`$ and $`\infty`$.** Let $`S`$ be finite, containing $`\infty`$, the primes dividing $`nN_E`$ and $`\Sigma`$. Put $`W=\bigoplus_{v\in S}H^1(\mathbb Q_v,E[n])`$, $`L=\bigoplus_{v\in S}L_v`$ with $`L_v`$ the Kummer image, and $`C`$ the image of $`H^1(G_S,E[n])`$. Inputs:

1. the middle three terms of the nine-term sequence, $`H^1(G_S,E[n])\to W\to H^1(G_S,E[n])^\vee`$, exact for every finite module of $`S`$-unit order (Milne, *Arithmetic Duality Theorems*, Theorem I.4.10; number cited from memory). It uses ordinary $`H^1`$ at the real place; only $`H^0`$ is modified. No restriction to odd $`n`$. With the Weil pairing this gives $`C=C^\perp`$.
2. $`L_v=L_v^\perp`$ at every $`v\in S`$. For finite $`v`$ this is local Tate duality for $`E`$. For $`v=\infty`$ I checked orders directly for every even $`n`$: if $`\Delta>0`$, complex conjugation is $`\operatorname{diag}(1,-1)`$ on $`E[2^a]`$, so $`\lvert\widehat H^0\rvert=\lvert H^1(\mathbb R,E[n])\rvert=4`$ and $`\lvert E(\mathbb R)/nE(\mathbb R)\rvert=\lvert\pi_0\rvert=2`$; if $`\Delta<0`$ both are trivial. Isotropy is the compatibility of the cup product with the pairing $`\pi_0E(\mathbb R)\times H^1(\mathbb R,E)\to\mathbb Z/2`$, which is perfect.

A tuple $`\chi\in\bigoplus_{v\in S}H^1(\mathbb Q_v,E)[n]=W/L`$ is a localization of a class in $`H^1(G_S,E[n])`$ iff a lift $`w`$ lies in $`C+L`$, iff $`w\perp(C+L)^\perp=C\cap L`$, and $`C\cap L`$ is the image of $`\operatorname{Sel}_n`$. For $`s\in\operatorname{Sel}_n`$ the pairing of $`w`$ with $`\operatorname{loc}s`$ is $`\sum_v\chi_v(s_v)`$. A class $`\xi\in J_B[n]`$ lifts to $`H^1(\mathbb Q,E[n])`$, and any lift is locally Kummer, hence unramified, outside $`S`$; so it lies in $`H^1(G_S,E[n])`$. Therefore
```math
0\to A[n]\to J_B[n]\xrightarrow{\ \mathrm{loc}\ }\big(\operatorname{im}(\operatorname{Sel}_n\to B/nB)\big)^\perp\to0
  \quad\text{inside }(B/nB)^\vee .
```

**(1e) PROVED: conclusion.** $`\lvert J_B[n]\rvert=\lvert A[n]\rvert\,\lvert B/nB\rvert/\lvert\operatorname{im}\operatorname{Sel}_n\rvert`$ and $`\lvert Y_B/nY_B\rvert=\lvert A/nA\rvert\,\lvert B/nB\rvert/\lvert\operatorname{im}\operatorname{Sel}_n\rvert`$. They agree since $`A`$ is finite. $`J_B`$ is finite ($`\exp(A)\exp(B)`$ kills it), and $`\lvert G/nG\rvert=\lvert H/nH\rvert`$ for all $`n`$ determines a finite abelian group. So $`Y_B\simeq J_B\simeq J_B^\vee`$, with no claim of a canonical map, as the note says. Taking $`n=\exp(A)\exp(B)`$ gives $`\lvert I\rvert\,\lvert J_B\rvert=h\lvert B\rvert`$.

The only place finiteness of $`\mathrm{Ш}`$ enters is $`\lvert A[n]\rvert=\lvert A/nA\rvert`$ and the existence of the decomposition. The side remark that a different Selmer lift changes $`b_i`$ by $`I+m_iB`$ is also correct.

## 2. Item 2: (3), (4), (5)

**PROVED.** Checked line by line:

* $`\#\mathcal E(\mathbb F_p)=c_pn_p`$: $`\#\mathcal E^0(\mathbb F_p)=p+1-a_p,\ p-1,\ p+1,\ p`$ for good, split, nonsplit, additive reduction, which is $`n_p`$ with $`a_p=1,-1,0`$ in the bad cases. Lang's theorem gives $`\mathcal E(\mathbb F_p)\twoheadrightarrow\Phi(\mathbb F_p)`$, and $`c_p=\#\Phi(\mathbb F_p)`$. Hensel gives $`E(\mathbb Q_p)=\mathcal E(\mathbb Z_p)\twoheadrightarrow\mathcal E(\mathbb F_p)`$.
* (3) is the definition of the relation subgroup. $`\operatorname{covol}U_S=\lvert Y_{B_S}\rvert\prod_{p\in S}p^{-1}`$.
* The tuple determines $`P`$ and $`Q`$: $`u`$ gives $`j(P)`$, (3) at infinity gives the component, and $`E(\mathbb R)=E(\mathbb R)^0\times\pi_0`$ through $`j`$.
* Kernel of $`\mathcal L_S\to U_S`$: $`P\in M_0=\ker\rho\subset E(\mathbb R)^0`$. $`[\Lambda:\Lambda_0]=\lvert I\rvert d_0/d`$. $`(M_0)_{\rm tors}`$ is cyclic of order $`d_0`$ in a circle of length $`\Omega/c_\infty`$, spacing $`\Omega/(c_\infty d_0)`$. So the first logarithm lattice has covolume $`\sqrt R\,\lvert I\rvert\,\Omega/(c_\infty d)`$. The complex one has covolume $`\sqrt R/d`$; no cyclicity of torsion is needed there.
* Product: $`\lvert Y_{B_S}\rvert\,\lvert I\rvert\,\Omega R/(c_\infty d^2\prod p)=h\lvert B_S\rvert\Omega R/(c_\infty d^2\prod p)`$, which is (4) since $`\lvert B_S\rvert=c_\infty\prod_{p\in S}c_pn_p`$.
* (5): forgetting $`x_p`$ is surjective because $`\pi_p`$ is; the kernel has $`P=Q=0`$ and is $`\ker\pi_p`$, of area $`n_p/p`$.

**Second proof of (4), PROVED, and the reason it matters.** Project $`\mathcal L_S`$ to the global coordinates $`(z,\overline P,u,\overline Q,w)`$ instead of to $`(z,x)`$. The image is all of $`\bigoplus m_i\mathbb Z\times\Gamma_{\mathbb R}\times\Gamma_{\mathbb C}`$, with $`\Gamma_{\mathbb R}=\{(\overline P,u):P\in M,\ \exp_{\mathbb R}u=j(P)\}`$ and $`\Gamma_{\mathbb C}=\{(\overline Q,w)\}`$, because $`\pi`$ is surjective. Let $`C_0=M_{\rm tors}\cap\ker j`$ (order 1 or 2). The kernel is $`\pi^{-1}(\rho(C_0))`$, of covolume $`\lvert B_S\rvert/(\lvert C_0\rvert\prod p)`$, and $`\operatorname{covol}\Gamma_{\mathbb R}=\sqrt R\,\Omega\lvert C_0\rvert/(c_\infty d)`$. So
```math
\operatorname{covol}\mathcal L_S=\frac{\lvert B_S\rvert}{\lvert C_0\rvert\prod_{p\in S}p}\cdot\prod_im_i\cdot\frac{\sqrt R\,\Omega\,\lvert C_0\rvert}{c_\infty d}\cdot\frac{\sqrt R}{d},
```
which is (4). In this proof $`h`$ is the covolume of $`\bigoplus m_i\mathbb Z\subset\mathbb R^k`$, put in by hand, and neither $`\rho`$ on the finite places nor the $`b_i`$ are used. $`\mathcal L_S`$ is a fibre product $`F_S\times_{B_S}N`$ with one leg surjective, and the covolume of such a fibre product does not depend on the other leg. This is Lemma N1 below.

## 3. Item 3: equation (6)

**PROVED.** With $`\varphi`$ the Frobenius, $`a=a_p`$, $`\Delta=a^2-4p`$:

1. If $`\varphi=c+\ell^eX`$ on $`T_\ell E`$ with $`X`$ integral, then $`\Delta=\ell^{2e}\operatorname{disc}(X)`$, so $`\ell^{2e_\ell}\mid\Delta`$ and $`e_\ell<\infty`$ ($`\Delta\ne0`$ since $`p`$ is prime). Also $`\ell^e\mid a-2c`$ and $`\ell^{2e}\mid c^2-ac+p=\det(\varphi-c)`$. By the Chinese remainder theorem $`\theta=(\varpi-c)/b`$ has integral trace $`(a-2c)/b`$ and norm $`(c^2-ac+p)/b^2`$. So $`T=\mathbb Z[\theta]\ni\varpi`$ is an order stable under $`F`$.
2. $`\ell\ne p`$: $`\psi=(\varphi-c)/b`$ is integral on $`T_\ell E`$ and not scalar mod $`\ell`$ (else $`\varphi`$ would be scalar on $`E[\ell^{e_\ell+1}]`$). A non-scalar $`2\times2`$ matrix has a cyclic vector; lift it by Nakayama. So $`T_\ell E\simeq\mathbb Z_\ell[\psi]\simeq T\otimes\mathbb Z_\ell`$ with $`\varphi\leftrightarrow F`$, and $`E[\ell^\infty](\mathbb F_{p^j})=\ker(F^j-1\mid T\otimes\mathbb Q_\ell/\mathbb Z_\ell)`$.
3. $`\ell=p`$, $`p\nmid a`$: $`T\otimes\mathbb Z_p=\mathbb Z_p[\varpi]\simeq\mathbb Z_p\times\mathbb Z_p`$ by the unit root $`u`$ and $`p/u`$. $`F^j-1`$ is a unit on the second factor. Frobenius acts on the étale quotient $`E[p^\infty](\overline{\mathbb F}_p)\simeq\mathbb Q_p/\mathbb Z_p`$ by a unit root of $`X^2-aX+p`$, that is by $`u`$. Both sides give $`\mathbb Z_p/(u^j-1)`$.
4. $`\ell=p`$, $`p\mid a`$: $`F^2=aF-p\equiv0`$ mod $`p`$, so $`F^j-1`$ is invertible on $`T\otimes\mathbb Z_p`$, and $`E[p^\infty](\overline{\mathbb F}_p)=0`$. This covers $`a=0`$ and the two exceptional families $`p=2,a=\pm2`$ and $`p=3,a=\pm3`$.
5. Summing over $`\ell`$: $`E(\mathbb F_{p^j})\simeq(F^j-1)^{-1}T/T`$, compatibly in $`j`$ and Frobenius-equivariantly, so the trace is $`1+F^i+\dots+F^{j-i}`$. Multiplication by $`1-F^{-j}`$ gives the second model. For $`j=1`$: $`\operatorname{covol}F^{-1}T=1/p`$ and $`\lvert1-\varpi^{-1}\rvert^2=n_p/p`$. (7) follows.

**Remark (PROVED).** $`T=\operatorname{End}_{\mathbb F_p}(E)`$. An endomorphism is divisible by $`b`$ (prime to $`p`$) iff it kills $`E[b]`$, so $`\mathbb Z[\theta]\subset\operatorname{End}`$ and the index of $`\mathbb Z[\varpi]`$ in $`\operatorname{End}`$ divides $`b`$ once it is prime to $`p`$. It is: $`[\mathcal O_K:\mathbb Z[\varpi]]`$ is prime to $`p`$ in every case over a prime field ($`p\nmid\Delta`$ if $`p\nmid a`$; $`\Delta\in\{-4p,-4,-3\}`$ otherwise). So (6) is the statement $`E(\mathbb F_{q^n})\simeq R/(\pi^n-1)R`$, $`R=\operatorname{End}_{\mathbb F_q}(E)`$, $`\pi\notin\mathbb Z`$ (H. W. Lenstra, *Complex multiplication structure of elliptic curves*, J. Number Theory 56 (1996), Theorem 1(a); cited from memory, the proof above does not depend on it).

**Independent computation.** [`frobplane.py`](../checks/frobplane.py) (Python, 27 s). Curves 37a1, 389a1, 11a1, 5077a1 (all non-CM), all good primes $`p<60`$, $`j=1,2`$, and $`j=3`$ for $`p\le13`$. $`b`$ is computed **from its definition**: for $`p\ge5`$, Frobenius is tested for being a scalar on $`E[\ell^e]`$ by comparing $`x^p`$ with $`x([c]P)`$ modulo the division polynomial; for $`\ell=2`$ this is cross-checked against rational 2-torsion. Group structures of $`E(\mathbb F_{p^j})`$ come from explicit point arithmetic over $`\mathbb F_{p^j}`$ and are certified (exponent by full enumeration or by counting $`E[n_1]`$). Result: **155 cases, 0 mismatches** between $`E(\mathbb F_{p^j})`$ and the Smith form of $`F^j-1`$. 30 cases are supersingular, 24 have $`p\le3`$, 16 have $`b>1`$. In 14 of those 16 the companion matrix of $`X^2-a_pX+p`$ gives the wrong group, as the note says. Examples:

| curve | $`p`$ | $`a_p`$ | $`b`$ | $`E(\mathbb F_p)`$ | $`E(\mathbb F_{p^2})`$ |
|---|---:|---:|---:|---|---|
| 11a1 | 31 | 7 | 5 | 5, 5 | 5, 195 |
| 11a1 | 41 | −8 | 5 | 5, 10 | 10, 170 |
| 389a1 | 11 | −4 | 2 | 2, 8 | 8, 16 |
| 5077a1 | 7 | −4 | 2 | 2, 6 | 4, 12 (and 18, 18 for $`j=3`$) |
| 37a1 | 17 | 0 | 1 | 18 | 18, 18 |
| 37a1 | 2 | −2 | 1 | 5 | 5 |
| 37a1 | 3 | −3 | 1 | 7 | 7 |

Limits of this check: small primes only, four curves, and it tests the group structure, not the compatibility of the identifications in $`j`$.

## 4. Item 4: (9), (10), (11)

**(9) PROVED.** $`\mathcal L_S(u)=G(u)\mathcal L_S`$ for a block-diagonal real linear map $`G(u)`$: $`(1-p^{-u}F^{-1})(1-F^{-1})^{-1}`$ on a good block, a homothety of determinant $`(1-a_pp^{-1-u})/(1-a_p/p)`$ on a bad block, $`\sqrt u`$ on the two copies of $`V`$, the identity elsewhere. $`\det(1-tF^{-1})=1-ta/p+t^2/p`$ gives $`L_p(E,1+u)^{-1}`$ at $`t=p^{-u}`$, and $`\det(1-F^{-1})=n_p/p`$; at a bad prime $`n_p/p=1-a_p/p`$. So (9) is (4) times $`\det G(u)`$. It carries no arithmetic beyond (4): the deformation never meets the gluing.

**(10) CONDITIONAL** on RH for $`L(E,s)`$ and $`\operatorname{ord}_{s=1}L(E,s)=r`$. I re-checked the argument: the smoothed sum has the shape $`\tfrac r2t^2+O(1+t)`$ with oscillating part $`\sum_\gamma e^{i\gamma t}/\gamma^2`$ (this is where real ordinates are needed); the difference quotient at step $`\eta=e^{-2t}/4`$ equals the right derivative exactly because $`\log(n+1)-\log n>e^{-t}/2`$; the oscillating part changes by $`O(\eta\log^2(2/\eta))`$ by the zero count; hence the partial sums are $`O((1+t)^2)`$; partial summation against $`e^{-ut}/t`$ converges locally uniformly for $`\Re u>0`$; prime powers $`j\ge2`$ converge absolutely for $`u>0`$ by Hasse; the identity theorem identifies the limit with $`\log L(E,1+u)`$. Then $`u^r/L(E,1+u)\to1/C_E`$ is the rank input. The order of the two limits matters and is as stated.

**(11) CONDITIONAL** on the same two inputs, plus analyticity and non-vanishing of $`L(\operatorname{Sym}^2E,s)`$ at the edge (classical). Re-checked: $`\partial_t^2\big(\tfrac{t^2}2(\log C-r(\log t+\gamma-\tfrac32))\big)=\log C-r(\log t+\gamma)`$; the terms $`2a/t`$ and the constants of $`G-D`$ die under $`\partial_t^2`$; each cosine contributes $`-2(T\lambda)^{-2}\int k(x)\cos(\lambda Tx)\,dx`$ with $`k(x)=x^{-3}\int_0^xv^2\phi''`$, which equals $`2x^{-3}`$ for $`x\ge2`$; the prime squares in $`(e^{t/2},e^t]`$ contribute $`\tfrac12\sum(\beta_p-1)/p\to-\tfrac12\log2`$. The formula $`W(t)=\log C-r(\log t+\gamma-\tfrac32)+2a/t+2\int_t^\infty(G-D)\,du/u^3`$ is ledger S3, which I had checked numerically to $`10^{-7}`$ on 389a1 and 5077a1 ([`check61.py`](../checks/check61.py)). The outcome $`\prod_{p\le x}n_p/p\approx\sqrt2\,(e^\gamma\log x)^r/C_E`$ is Goldfeld's theorem (1982) in a smooth mean.

**Floating-point check of (11)** ([`check11.py`](../checks/check11.py), 22 s): $`a_p`$ by direct point counts for $`p\le e^{10.5}`$, $`\phi\propto\exp(-1/((v-1)(2-v)))`$, $`C_E`$ from [`numerics/curves.json`](../numerics/curves.json). The column is $`\int\phi(v)\big[\sum_{p\le e^{Tv}}\log(n_p/p)-r\log(Tv)-r\gamma-\tfrac12\log2\big]dv+\log C_E`$, predicted $`\to0`$. Dropping $`\sqrt2`$ would shift it by $`0.3466`$.

| curve | $`r`$ | $`T=3`$ | $`T=3.75`$ | $`T=4.5`$ | $`T=5.25`$ |
|---|---:|---:|---:|---:|---:|
| 11a1 | 0 | −0.0119 | +0.0000 | −0.0092 | −0.0059 |
| 37a1 | 1 | −0.0796 | −0.0286 | −0.0306 | −0.0120 |
| 389a1 | 2 | −0.1163 | −0.0698 | −0.0280 | −0.0072 |
| 5077a1 | 3 | −0.1044 | −0.1983 | +0.0111 | −0.0383 |

Consistent with (11) at the $`10^{-2}`$ level; the residual is not monotone at these $`T`$, so this confirms the sign and the constant, not the rate.

## 5. The question from Lemma 4.1: answer (ii)

### 5.1 Exact setting

Fix $`E`$ and everything [`lattice.md`](lattice.md) uses that is *not* gluing: $`M`$ with its height form on $`V`$; the compact groups $`G_p=E(\mathbb Q_p)`$ with their reductions to $`\mathcal E(\mathbb F_p)`$, and $`\pi_0E(\mathbb R)`$, with product $`G^\bullet`$; the presentations $`\pi_v:F_v\twoheadrightarrow B_v`$ with their metrics, including the planes $`(T_p,F)`$ of §4; $`\exp_{\mathbb R}`$, $`j`$, $`\exp_{\mathbb C}`$. These fix $`\Omega,R,d,c_p`$, every $`n_p`$, hence every Euler factor and $`C_E`$.

A **gluing datum** is $`\mathfrak b=(A',\rho',b')`$: a finite abelian group $`A'=\bigoplus_{i\le k'}\mathbb Z/m_i'`$, a homomorphism $`\rho':M\to G^\bullet`$ whose real component is the true component map, and elements $`b_i'\in G^\bullet`$. Define $`Y'_B`$, $`U'_S`$, $`\mathcal L_S(\mathfrak b)`$, $`\mathcal L_S(\mathfrak b)(u)`$ by the formulas (1), (3), §2, (8) of [`lattice.md`](lattice.md) with $`(A',\rho',b')`$ in place of $`(\mathrm{Ш},\rho,b)`$. The **true datum** is $`\mathfrak b_E=(\mathrm{Ш},\rho,\text{Kummer representatives})`$.

### 5.2 Lemma N1 (the covolume does not see the gluing). PROVED

For **every** gluing datum, $`\mathcal L_S(\mathfrak b)`$ is a full lattice, and (4), (5), (9) hold with $`h'=\lvert A'\rvert`$:
```math
\operatorname{covol}\mathcal L_S(\mathfrak b)=\frac{\Omega R\,\lvert A'\rvert}{d^2}\prod_{p\mid N}c_p\prod_{p\in S}\frac{n_p}{p},
 \qquad
 \operatorname{covol}\mathcal L_S(\mathfrak b)(u)=\frac{\Omega R\,\lvert A'\rvert\prod c_p}{d^2}u^r\prod_{p\in S}L_p(E,1+u)^{-1}.
```
Under the analytic inputs of §4, (10) and (11) hold with $`h'`$.

*Proof.* The second proof of (4) in §2 used only: $`\pi`$ surjective; $`\rho'`$ injective on $`C_0`$, which holds because the real component is the true one; and $`\operatorname{covol}\bigoplus m_i'\mathbb Z=\lvert A'\rvert`$. The proofs of (5) and (9) are unchanged. $`\square`$

So every statement about the volumes of the $`\mathcal L_S`$, at every level and under every block-diagonal deformation, holds verbatim with $`\mathrm{Ш}`$ replaced by any finite abelian group, with the Selmer representatives replaced by arbitrary local points, and with the embedding $`M\to\prod_pE(\mathbb Q_p)`$ replaced by any homomorphism. Two instructive fakes: $`A'=\mathrm{Ш}\oplus(\mathbb Z/m)^2`$ with zero new $`b_i'`$ (this is the $`J_q\oplus F`$ remark of [`torsor-duality.md`](torsor-duality.md) §6, which I extend here); and the **local sign twist** $`\rho'_{p_0}=-\rho_{p_0}`$ at one prime, everything else unchanged, which keeps every local group, every $`a_p`$, $`M`$, the heights, and changes the closure of $`M`$ in $`G^\bullet`$.

### 5.3 Lemma N2 (every gluing datum satisfies the two duality inputs). PROVED

For a gluing datum put $`\overline M'=\overline{\rho'(M)}\subset G^\bullet`$,
```math
Y'_\infty=\frac{\mathbb Z^{k'}\oplus G^\bullet}{\langle(m_i'e_i,b_i')\rangle+0\times\overline M'},\qquad
   H'=(Y'_\infty)^\vee,\qquad \lambda':H'\to(G^\bullet)^\vee\ \text{dual to}\ G^\bullet\to Y'_\infty .
```
Then $`H'`$ is a discrete torsion group, $`\ker\lambda'\simeq A'`$ is finite, and $`\operatorname{im}\lambda'=(\overline M')^\perp`$. For every finite quotient $`B`$, $`J'_B=\lambda'^{-1}(B^\vee)=(Y'_B)^\vee`$, $`0\to A'\to J'_B\to I'^\perp\to0`$, and $`\lvert I'\rvert\,\lvert J'_B\rvert=h'\lvert B\rvert`$. The Fourier identity (3) of [`torsor-duality.md`](torsor-duality.md) holds. If $`A'=A_0\oplus A_0`$, $`A'`$ carries a perfect alternating pairing.

*Proof.* The relation subgroup is closed (a discrete $`\mathbb Z^{k'}`$ plus a compact group), so $`Y'_\infty`$ is a compact extension of $`A'`$ by $`G^\bullet/\overline M'`$. Dualize. $`\square`$

Under local Tate duality $`(G^\bullet)^\vee=\bigoplus_vH^1(\mathbb Q_v,E)`$, and Cassels–Poitou–Tate says exactly that $`(H^1(\mathbb Q,E),\operatorname{loc})`$ has finite kernel $`\mathrm{Ш}`$ and image $`\overline M^\perp`$. So the two inputs, as used anywhere in [`lattice.md`](lattice.md), [`lattice-dual.md`](lattice-dual.md) §7 and [`torsor-duality.md`](torsor-duality.md) §2, are the statement "$`(H,\lambda)`$ has finite kernel and image $`\overline M^\perp`$", and N2 says every gluing datum has that property.

### 5.4 Corollary N3 (the no-go, with its hypotheses). PROVED

Let $`\Phi`$ be a statement about gluing data. Suppose its proof for $`\mathfrak b_E`$ uses only:

* (H1) local Tate duality, in the form $`(G_v^\bullet)^\vee=H^1(\mathbb Q_v,E)`$;
* (H2) Cassels–Poitou–Tate, in the form $`\ker\operatorname{loc}=\mathrm{Ш}`$ finite and $`\operatorname{im}\operatorname{loc}=\overline M^\perp`$, with or without the alternating pairing on $`\mathrm{Ш}`$;
* (H3) covolumes of lattices in orthogonal direct sums computed by projection and kernel, finite presentations of the groups $`B`$, $`I`$, $`J_B`$, $`Y_B`$, the logarithm lattices, the planes of §4, and block-diagonal real linear maps;
* (H4) any analytic fact about $`L(E,s)`$, which depends on the $`a_p`$ only.

Then $`\Phi`$ holds for every gluing datum, by N1 and N2. All gluing data share $`\Omega,R,d,(c_p),(a_p)`$, and $`h'=\lvert A'\rvert`$ is arbitrary (arbitrary among squares if the pairing is kept). Hence $`\Phi`$ cannot imply $`h=f(\Omega,R,d,(c_p),(a_p))`$ for any function $`f`$. Strong BSD is such a relation. Every volume identity obtainable under (H1)–(H4) is a monomial identity in which $`h`$ enters as $`\operatorname{covol}\bigoplus m_i\mathbb Z`$, and, apart from divisibilities, the only relation among $`h,\lvert B\rvert,\lvert I\rvert,\lvert J_B\rvert`$ valid for all gluing data is $`\lvert I\rvert\,\lvert J_B\rvert=h\lvert B\rvert`$ ($`h'`$ and $`\rho'`$ vary freely and $`\lvert J'_B\rvert`$ is then determined). This is the precise sense of "equivalent to $`\lvert I\rvert\lvert J_B\rvert=h\lvert B\rvert`$".

The mechanism in one line: every function of a torsor class that factors through localization is constant on cosets of $`\mathrm{Ш}=\ker\operatorname{loc}`$, so Poisson and counting identities see $`H^1(\mathbb Q,E)`$ only through $`\overline M^\perp`$, with $`h`$ as an external multiplicity. [`lattice-dual.md`](lattice-dual.md) §7 reaches the same conclusion for its Poisson formula ("retains the unknown order in its prefactor").

**What N3 does not cover.** (a) The *shape* of $`\mathcal L_S`$ (elementary divisors of $`U_S`$, which by (2) encode $`J_B`$; theta series; minima) does depend on the gluing. N1 says only that the volume does not, and BSD is a volume statement. (b) Arguments using $`H^1(\mathbb Q,E)`$ as actual Galois cohomology: restriction and corestriction in towers, Euler systems, visibility. A fake datum over $`\mathbb Q`$ need not extend to a norm-compatible system. (c) Arguments that use the local decomposition of the height. In a gluing datum the height form on $`V`$ is independent of $`\rho'`$; for $`E`$ it is $`\sum_v\lambda_v`$ of functions on the $`G_v`$. (d) Relative statements (isogeny invariance, restriction of scalars) are consequences of the same duality theory and compare two data; they never give an absolute value.

### 5.5 Repairing "D is not discrete" changes nothing. PROVED

The scale note’s point is that $`D=\overline M\times\operatorname{loc}H^1`$ is self-annihilating but not discrete. One can repair this: $`M\to V\times G^\bullet`$, $`P\mapsto(\overline P,\rho P)`$, is discrete and cocompact (discrete because only torsion has small height and torsion embeds in $`G^\bullet`$), of covolume $`\sqrt R/d`$ for height measure times probability Haar measure. Its annihilator $`\mathcal H\subset V^*\times(G^\bullet)^\vee`$ is a discrete cocompact group with torsion subgroup $`\overline M^\perp=H^1(\mathbb Q,E)/\mathrm{Ш}`$, and $`M\times\mathcal H`$ is a self-dual lattice in a self-dual group. Poisson summation for it, with a Gaussian times the indicator of $`\ker(G^\bullet\to B)`$, is
```math
\sum_{P\in M_0}f(\overline P)=\frac{d}{\sqrt R\,\lvert I\rvert}\sum_{\phi\in\Lambda_0^*}\widehat f(\phi)
   =\frac{d\,\lvert J_B\rvert}{h\,\lvert B\rvert\sqrt R}\sum_{\phi\in\Lambda_0^*}\widehat f(\phi),
```
that is Jacobi inversion for the congruence subgroup $`M_0`$, an identity of the same kind as J1 of the ledger. The volume statement it yields is $`\sqrt R/d`$. Torsor classes enter as the multiplicity $`\lvert I^\perp\rvert=\lvert J_B\rvert/h`$: again only $`\overline M^\perp`$, never $`\mathrm{Ш}`$, and no Euler factor.

### 5.6 Lemma N4 (the scale note’s zeta-integral claim). PROVED for good $`p`$

Let $`X`$ be Bloch's extension of $`E`$ by $`\mathbb G_m^r`$, $`\mathcal X`$ its model over $`\mathbb Z_p`$ at a good $`p`$, and $`\nu:X(\mathbb Q_p)\to X(\mathbb Q_p)/\mathcal X(\mathbb Z_p)\simeq\mathbb Z^r`$. With the measure of the invariant differential, $`\operatorname{vol}\mathcal X(\mathbb Z_p)=\#\mathcal X(\mathbb F_p)/p^{r+1}=(1-p^{-1})^rn_p/p`$, and
```math
\int_{\nu\ge0}p^{-\sum s_i\nu_i}\,dx=\frac{n_p}{p}\prod_{i=1}^r\frac{1-p^{-1}}{1-p^{-s_i}} .
```
For any Schwartz–Bruhat function on the vector bundle $`\bigoplus L_i`$ restricted to $`X(\mathbb Q_p)`$ the integral lies in $`\mathbb C[p^{\pm s_i}]\prod_i(1-p^{-s_i})^{-1}`$, with coefficients that are volumes in the compact group $`E(\mathbb Q_p)`$. So $`a_p`$ enters through coefficients only, and the factor $`1-a_pp^{-s}+p^{1-2s}`$ cannot arise. The reason: the quasi-characters $`\prod\lvert t_i\rvert^{s_i}`$ factor through $`\nu`$, so they are trivial on the compact group $`\mathcal X(\mathbb Z_p)`$, which surjects onto $`E(\mathbb Q_p)`$. The $`s`$-dependence is that of $`\zeta_p(s_i)`$. In this model, **no deformation of this lattice by adelic integration on $`X`$ contains $`L_p(E,s)`$.** The deformation (8) of [`lattice.md`](lattice.md) does contain $`L_p(E,1+u)`$, because it inserts $`F`$ by hand; by N1 it is blind to the gluing. The two statements are compatible.

Also checked: $`\prod_{p\le x}\operatorname{vol}\mathcal X(\mathbb Z_p)=\prod(1-1/p)^rn_p/p\to\sqrt2/C_E`$ in the smooth mean of (11), by Mertens (**CONDITIONAL** as (11)). So the product measure on $`X(\mathbb A)`$ needs no convergence factors in that sense, and the block volumes of $`\mathcal L_S`$ at finite places are the local Tamagawa volumes of the $`E`$-part ($`\int_{E(\mathbb Q_p)}\lvert\omega\rvert=c_pn_p/p`$, **PROVED**, standard). That $`X(\mathbb Q)`$ is discrete and cocompact in $`X(\mathbb A)`$ with Bloch's volume formula is **UNVERIFIED** here (Bloch 1980, from memory; I did not re-derive it).

### 5.7 On alternative (i): no candidate. OPEN

I looked for a self-dual structure on $`\mathcal L_S`$ or a related object that is not covered by N3, and found none. What the search shows:

* **Self-duality is the formal half even where the theorem is known (HEURISTIC, standard).** Over a function field, Artin–Tate follows from two facts about $`H=H^2(\overline X,\mathbb Z_\ell(1))`$: unimodularity (Poincaré duality, which through the Leray sequence is Artin–Verdier duality, that is (H1)+(H2)), and $`L=\det(1-Fq^{-s}\mid H)`$ (Lefschetz). Lemma 4.1 of [`heights-lattice.md`](heights-lattice.md) turns the pair into the formula. Over $`\mathbb Q`$ the first fact has its analogue in (H1)+(H2). The missing fact is the second: a finite-rank module with one operator whose characteristic series is $`L(E,s)`$.
* **Where [`lattice.md`](lattice.md) sits in this dictionary (HEURISTIC).** The planes $`(T_p,F)`$ realize the Euler product as a determinant on $`\bigoplus_pT_p`$ with commuting local operators. That is the point-count side of a trace formula. (6) for all $`j`$ with one $`F`$ is the local shadow of the constant field extensions $`\mathbb F_{q^j}(C)`$, which are global fields with residue degree $`j`$ everywhere. Over $`\mathbb Q`$ no global field has this property, as the note itself remarks after (7). Equivalently $`L(E,s)=\zeta(s)\zeta(s-1)/\zeta(\mathcal E,s)`$ up to bad factors, a zeta function of closed points of the surface, so a Tate-style mechanism would have to be two-dimensional (Parshin, Fesenko; pointer from memory, unverified).
* **What a proof must use.** By N1–N3, a quantity that changes under a fake gluing datum, for example under the local sign twist. Global reciprocity determines $`\overline M^\perp`$ from $`\overline M`$; it does not constrain $`\overline M`$ by local data. Known mechanisms that pass this test use towers (Kato, Skinner–Urban) and give $`p`$-parts with $`p`$-adic regulators; for $`r\ge2`$ no comparison of the $`p`$-adic and complex leading terms is known. That gap is the standard one.

## 6. Checks run, and files

| check | what | result |
|---|---|---|
| [`frobplane.py`](../checks/frobplane.py) (11 KB) | (6) on four non-CM curves, $`p<60`$, $`j\le3`$ | 155 cases, 0 mismatches |
| [`check11.py`](../checks/check11.py) (2 KB) | (11): sign and $`\sqrt2`$ | residuals $`\le0.04`$ at $`T=5.25`$, against $`0.35`$ if $`\sqrt2`$ is dropped |
| by hand | $`H^1(\mathbb R,E[n])`$ and $`E(\mathbb R)/n`$ for even $`n`$, both signs of $`\Delta`$ | orders $`4,2`$ and $`1,1`$ |

Not checked: (2) on a curve with nontrivial $`\mathrm{Ш}`$ by computing Selmer groups; the cochain pairing of [`lattice-dual.md`](lattice-dual.md); `lattice-check.cc`.

## 7. Next step

Use N1–N3 as a filter on every live route in [`LEDGER.md`](LEDGER.md): replace $`(\mathrm{Ш},\rho,b)`$ by a fake gluing datum (add $`(\mathbb Z/m)^2`$ to $`A`$; or flip the sign of $`\rho`$ at one prime). If the route's key identity is unchanged, the route cannot determine $`h`$ and can be closed. A route survives only if it names a quantity that changes under the sign twist. I know of none over $`\mathbb Q`$ alone; that is the precise form of the obstruction.
