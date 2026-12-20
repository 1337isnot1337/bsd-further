# A section count for a ratio of completed elliptic functions

> [Review of the modes](modes-audit.md). The derivation of (1) in the modes note depends on (4). The system construction in (4)–(5) still needs verification.

This is a proposed extension of Chapter 8 of the December rank paper. It is conditional on the supplied geometric system and its quoted results. It needs independent review. The desired comparison to integral lattices and finite cohomology is still missing.

For $`0<a<s`$, define a volume by taking a limit of normalized ranks of intersections of diagonal cuts on increasingly many factors. The construction below uses only restriction kernels, their ranks and degrees, and the parameters $`a,s`$. Its value is
```math
{\cal V}(a,s)=
        \left(\frac{\Lambda(E,1+s)}{\Lambda(E,1+a)}\right)^2.             \tag{1}
```
Here $`\Lambda(E,z)=\alpha^z\Gamma(z)L(E,z)`$, $`\alpha=\sqrt{N_E}/(2\pi)`$. The diagonal cut used throughout is exactly the definition headed “Diagonal condition” in the rank paper, lines 44409–44432. All widths, ranks and degrees use that paper's normalized units. In particular the count takes place *after* passing to the limiting arithmetic category.

Primary inputs are

* [rh-sym / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex) (I, §§9–12).
* [bsd-rank / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex) (III, Chapter 8).
* [`spectral.md`](spectral.md) (§§1–3 for the spectral lower bound and the degree formula).

## 1. The data to be retained on an edge

For a profile with
```math
e^{t/2}P=a_0(t)+4\langle\gamma,f(t)\rangle,\quad
        a_0\ge 8|f|,
```
use real step functions of compact support. Ignore endpoints, taking open pieces with zero endpoint values. Write $`Q_\nu(P)=\widehat f(\nu)`$ with the positive Fourier sign. By the second Haar moment this is the mixed degree
```math
\int e^{(1/2+i\nu)t}\gamma P(t,\gamma)\,dt\,d\gamma .
```
Retain the nonnegative distinct ordinates $`\nu`$ of elliptic zeros with weights $`r_\nu`$ equal to the analytic rank at zero and twice the multiplicity at a positive ordinate. Omit any zero-weight coordinate. Denote the resulting vector by $`Q`$. Its squared norm is $`\sum r_\nu |Q_\nu|^2`$, using Euclidean norm on the complexification of the four real quaternion coordinates. Reversal acts by the involution $`q^\dagger`$ combining quaternion and scalar conjugation. Translation by $`y=(t,\gamma)`$ on the right multiplies the coordinate on the right by $`e^{(1/2+i\nu)t}\gamma`$. The complex scalar here commutes with quaternions.

There is a useful uniform error estimate. Partition the line into fixed short boxes of length $`h`$ as in I, §11.2. In any presentation by a sum of step profiles, split the individual intervals at the box boundaries. In box $`j`$ let $`b_j`$ be the sum of the scalar amplitudes on all the resulting pieces, without any length factors. Set
```math
\eta(P)=\|(b_j)\|_2+
     \left(\tfrac12\sum_{u\in Z_0}|\widehat a_0(u)|^2\right)^{1/2}
```
where $`Z_0`$ is the signed zeta spectrum with multiplicities. Then uniformly in positive excess width,
```math
\|Q\|^2\le E(P)\le \|Q\|^2+C_E\eta(P)^2 .           \tag{2}
```
The lower bound is §1 of the spectral note. For the upper bound apply I, (11.4), with zero starting profile, averaging the right rotations as in I, (12.1). In each short box the cost estimate (11.5) applied to all pairwise intersections of the pieces gives $`O(b_j^2)`$, exactly as in the proof following (11.5). The finite-prime corrections are bounded by the squared $`L^2`$ norm, hence by $`O(\sum b_j^2)`$. In the four-corner calculation in the spectral note the nonzero-ordinate terms and the center give exactly the spectral sums. For the remaining primitive, intervals in the same or adjacent boxes have four-corner difference bounded by a constant. At separation $`d\ge2`$ boxes the linear and constant terms cancel and the remainder is $`O(e^{-c(d-1)h})`$. Summation against $`b_j b_{j+d}`$ proves (2). These arguments apply to overlapping step profiles because the cost of their square is bounded by expanding before taking the interval intersections. The error is subadditive in the given presentations. A common translation of the rescaled steps changes the box bound by at most a fixed factor.

## 2. Profiles realizing finitely many modes

Fix a finite nonempty set $`S`$ of these ordinates. Let $`q_\nu\in\mathbb H\otimes_{\mathbb R}\mathbb C`$ for $`\nu>0`$, with real quaternion $`q_0`$ if present. We approximate this vector extended by zero on the other ordinates. On an arbitrary open interval of length $`L\ge 2`$, take $`a_0=b/L`$ and
```math
f(t)= L^{-1}\left(q_0+2\Re_{\mathbb C}
                     \sum_{\nu\in S,\ \nu>0}q_\nu e^{-i\nu t}\right)
```
with absent terms omitted. Choose $`b\ge 8(|q_0|+2\sum_{\nu>0}|q_\nu|)`$. Replace the angular numerator by its values at midpoints of equal subintervals of length comparable to $`L^{-1/4}`$. Use this same mesh after translation or reversal. Uniformly in the position of the interval,
```math
\eta(P)+\|Q(P)-q\|\ll_{E,S} b\,L^{-1/12}.              \tag{3}
```
Indeed $`b_j\ll bL^{-3/4}`$ on $`O(L)`$ boxes. The scalar transform costs $`O(b/L)`$ in norm since zeta has no central zero. Before step approximation the elliptic transform has error $`O_{E,S}(b/L)`$ in norm by integrating exponentials, using discreteness and reciprocal-square summability at each fixed frequency. The step error in $`L^1`$ is $`O_S(b L^{-1/4})`$ and its total variation is $`O_S(b)`$, including the jumps at both ends. Sum its squared transform up to $`T=L^{1/4}`$ by the first bound, and above $`T`$ by the variation bound divided by the frequency. The classical zero count $`O_E(T\log(2T))`$ gives $`O_{E,S}(b^2 L^{-1/4}\log(2L))`$ in squared norm. This proves (3). All translated and reversed profiles used below retain this estimate with their transformed amplitudes and target coordinates.

## 3. Centered volumes

For an ordered list of vertices orient the forward edges from earlier to later. In the notation of III subtract the comass at the source and the mass at the target to obtain the effective widths $`k_i`$. Let a sequence of additions on each edge have $`\eta\to0`$, forward comass tending to zero and $`Q`$ converging in norm. Prescribe converging effective widths. We allow the vertex order to vary. Then the volume has a limit depending only on the effective widths and the limiting vectors. For the moment suppose the limiting vectors have finite support. Denote this volume by $`V`$.

Here are details of the use of III, the Centering proposition (line 46782). Its one-edge estimate (8.35) uses only (8.26) and an upper bound on energy at every positive excess. Thus it applies with $`p=(\|Q\|^2+C_E\eta^2)^{1/2}`$. In the zero-limit case the lower bound follows by adding edges at fixed effective widths. The upper bound in the same proposition deletes the first incident vertex, whose total added comass tends to zero, then restores its fixed background via (8.17) and (8.20). It uses only the one-edge bound, vanishing comass, and regularity. These hold here even for prescribed fixed step backgrounds. For general limits, (3) supplies an opposite vector on every forward edge with arbitrarily small error and comass by moving its window far left. Comparing with these canceling additions as in (8.36) gives existence, order independence, and local Lipschitz bounds in the norm of §1. The constants depend only on the number of vertices, a bound for effective widths and the background rank. They are independent of the number of modes. The sequence criterion extends to arbitrary limiting vectors in the norm completion by the same cancellation proof, taking finite approximations to the opposite vector with error tending to zero. At each stage the set of modes and the window length are both finite.

In particular the secant bounds, deletion, permutation and product rules of III pass to these limits. Scaling one vertex by $`c>0`$ multiplies volume and its effective width by $`c`$. The outgoing coordinate acquires the factor $`\sqrt c\,e^{i\nu\log c}`$, by III, lines 47095–47111. Dropping this phase in a single-vertex scaling would give a wrong action. When all vertices are scaled together, the two phases on every edge cancel.

## 4. The simultaneous determinant formula

Assume $`S`$ finite and all target coordinates in $`\mathbb H`$ itself. For each $`\nu\in S`$ take a quaternionic Hermitian matrix $`D_\nu`$ with the target of edge $`i\to j`$ in entry $`(j,i)`$. Impose
```math
k_i=\sum_{\nu\in S}r_\nu (D_\nu)_{ii}.
```
Only this weighted diagonal is part of the geometric data. With empty background, for all the $`D_\nu`$ positive semidefinite, the formula is
```math
V(D)=[z_1\cdots z_n]\prod_{\nu\in S}
             \det(I+\operatorname{diag}(z_i)D_\nu)^{r_\nu}.      \tag{4}
```
As in III take the analytic germ at the identity of the fourth root of the real determinant. For (4) one can restrict all final entries to real scalars. Complexified quaternion coordinates are allowed in approximating sequences.

Here are the changes to the proof of III, §§8.10–8.14.

**The moving probe.** For a column $`x=(x_\nu)`$ adjoin one vertex with effective width $`t`$, and retain the losses $`R_t=tV-V_{\rm aug}`$ of III. Use (8.37) with the value of $`p`$ in §3 above, so the square roots of the losses are Lipschitz under variation of a probe entry. The bound is uniform in $`t`$ on bounded sets of base widths and probe coordinates for fixed dimension. The limit $`R=\sup_t R_t`$ exists by the same width monotonicity. The moving-width assertion of the Large widths proposition (line 46936) continues to hold on the fixed set $`S`$. In its replacement of incident profiles, a profile of length $`L`$ and prescribed target can now be taken from (3), with its small coordinate error included in $`p`$ for each cancellation. For the two disjoint lists of canceling profiles of length $`0.1\log t`$, the mass and comass estimates are unchanged because the scalar envelope is unchanged. The energy after cancellation is $`O((\log t)^{-1/6})`$ when replacing an arbitrarily long incident wave by its opposite in that shorter window. The replacements used for all the steps up to terminal width $`T`$ have length at least $`T`$. Thus the averaged loss increments in (8.38) are summable over steps $`t\mapsto t^{1.3}`$, with bound $`O((\log t_0)^{-1/6})`$. This is sufficient for both moving-width inequalities. The lower bound uses just monotonicity and fixed-width convergence.

**Producing the direction.** Write $`[x]_\nu=x_\nu x_\nu^*`$. The desired analogue of (8.39) is
```math
V(D+c[x])-V(D)=\int_0^c R(D+v[x],x)\,dv .              \tag{5}
```
Use the increasing chains and projection in (8.40) with the new profiles on the same separated windows. The subdivision at the end of I, §11.2 needs regular endpoints, which hold by (2). In shrinking profiles for projection one may trim every open mesh piece by an arbitrarily small proportion, bounded by $`L^{-5}`$. This leaves the box estimates valid and introduces Fourier errors $`O_S(b\min(L^{-5},L^{1/4}/|u|))`$ by variation and integration. Their squared sum is $`o(b^2 L^{-1})`$ by the same zero count as in (3), including the scalar spectrum. Thus the target and error bounds are uniform under these changes.

For the change in the base on deleting the probe during the addition to edge $`i`$, write $`p_{j,\nu}=Q_\nu(P_j)^\dagger`$. The new edge towards $`j`$ has coordinate $`p_{j,\nu}e^{(1/2+i\nu)t}\gamma`$ at $`z=(t,\gamma)`$. Integrating against the added profile gives $`p_{j,\nu}\Delta p_{i,\nu}^\dagger`$, since the very same exponential defines its mixed degree. There are no cross-frequency terms. The integrated effective width change is exactly the change in one-edge energy by (8.42). Equations (2) and (3) therefore give the mean step, in units of the step size $`\tau`$, as
```math
\pm(x_{j,\nu} x_{i,\nu}^*)_{\nu\in S}\quad(j\ne i),\qquad
    \pm\sum_{\nu\in S}r_\nu|x_{i,\nu}|^2\quad(j=i),
```
up to $`O_{S,x}(L^{-1/12})`$. This uses only the finitely many endpoint profiles in the mean step. Outside $`S`$ the total norm of the errors from translated or reversed waves is bounded by (3) times the rescaled total amplitude, since all target coordinates there vanish. Use the stopping rule of III with the full complexified coordinates on $`S`$ and the total amplitude. The probability bound follows from the same fixed finite law, and the cumulative error tends to zero. This proves convergence of the base histories even though individual random increments may leave the real subspace.

In (8.41) the base is scaled back by $`\epsilon`$ and the probe by $`1/\epsilon`$. The shifts cancel on base edges, so the normalized increment law is independent of $`\epsilon`$. On the incident edges there is a phase $`e^{2i\nu\log\epsilon}`$ or its inverse. For each fixed $`L`$, sign, and initial effective probe width $`t`$, take $`R_j\to\infty`$ with $`e^{-2i\nu R_j}\to1`$ simultaneously on $`S`$ by recurrence on a finite torus. Choose the number of steps from
```math
N_j=\operatorname{round}(tc\,e^{R_j}),\qquad
                   \epsilon=tc/N_j .
```
This retains all the large-$`N`$ choices of the iteration in III and makes the additional phases arbitrarily close to one. Take $`c>0`$, the zero case being immediate. Thus the loss for the moving probe is evaluated at the intended real column in the limit. Summing (8.41) in the forward direction and in the reverse direction with slightly decreased base widths gives (5) by the moving-width bounds, exactly as in III, lines 47345–47395.

**Left derivatives.** The two-probe submodularity bound (8.44) is unaffected, since it is proved by disjoint placement of cells followed by deletion and centering. Together with (5) it makes losses monotone along each simultaneous direction $`[x]`$. Each tuple of positive semidefinite matrices is a finite sum of such directions, by taking columns in one component at a time. As in III, §8.12, lower semicontinuity of $`R`$ as the increasing supremum of continuous losses identifies $`R(D,x)`$ with the left derivative in direction $`[x]`$.

**Propagation.** Let $`F`$ be the polynomial on the right of (4). It uses only the weighted diagonal, since selecting a diagonal term uses up its row variable. Schur elimination in every component at an appended vertex of total width $`t`$ gives
```math
F_{\rm aug}=t F-\partial_{[x]}F.
```
The linear coefficient of the pivot factors is the weighted sum $`t`$. In dimension two $`F=k_1 k_2-\sum r_\nu|(D_\nu)_{12}|^2`$.

For clarity, use the positive definite cone of *tuples* in the induction of III, §8.14. For a width increment $`\Delta`$ distribute the increment equally per unit of weight among the diagonal pivots. The proof of (8.47) uses the preceding derivative identity, the secant bound and (8.32), so applies to $`g=-\Delta(V-F)\ge0`$. In size two (8.45) similarly uses only the cell projections and the centered limit. Its evaluation uses the two-vertex polynomial just displayed. For the remaining propagation steps call two indices neighbors when any component couples them.

* For a leaf $`j`$ attached to $`x`$, put $`u_\nu=(D_\nu)_{jj}`$ and choose $`q_{j,\nu}=\sqrt{u_\nu-\delta}`$, $`q_{x,\nu}=(D_\nu)_{xj}/q_{j,\nu}`$, with all other entries zero. One sufficiently small $`\delta>0`$ works on the finite tuple by the positive Schur complements. Removing $`[q]`$ isolates $`j`$. On restoring it, deleting $`x`$ leaves the probe coupled only to the isolated vertex. Assign every probe diagonal $`t/\sum r_\nu`$ with $`t`$ sufficiently large for all components. This gives the splitting needed in (8.47).
* For a direction supported on two vertices, deletion of one leaves at most a leaf at the probe. The large last diagonal construction in III, lines 47745–47762, can therefore be performed separately on each component. Choose $`t`$ large enough uniformly on compact sets of positive definite tuples with bounded columns.
* For an arbitrary direction the preceding large-diagonal result after deleting one index supplies the hypothesis of (8.47) on a compact positive segment. Hence the differential inequality propagates equality from a small tuple of positive scalar matrices. Continuity gives (4) on the boundary.

This argument uses no rule asserting that arbitrary individual row scalings preserve the real subspace.

## 5. A prescription without the ordinates

For a real quaternion-valued step function $`g`$ on compact intervals set
```math
{\cal N}(g)={\cal G}(8|g|,g)-{\cal G}(8|g|,0)
```
in the rescaled-pair notation of §3 of the spectral note. By that note this gives $`\sum r_\nu |\widehat g(\nu)|^2`$. Scalar functions below use the real quaternion direction. Put
```math
d=s^2-a^2,\qquad
  g(t)=\sqrt d\,e^{-at}1_{t>0},\qquad
  h(t)=\frac d{2a} e^{-a|t|}.
```
Use compactly supported step approximations on mesh $`1/j`$ truncated at $`|t|=j`$, with equal values on reflected steps for $`h`$. Define
```math
\kappa=\lim_j {\cal N}(g_j).
```
Both sets of approximations converge in $`L^1`$ and have uniformly bounded variation. Thus the transforms converge in the weighted spectral norm by the bound $`O_{a,s}((1+|u|)^{-1})`$. In particular
```math
\widehat h(\nu)=|\widehat g(\nu)|^2=q_\nu
                  =\frac{d}{a^2+\nu^2},
         \qquad \kappa=\sum r_\nu q_\nu .
```
This first use of a degree measurement sets a *linear* trace correction.

Fix $`n`$ vertices, ordered by their indices, of effective width $`1+\kappa/n`$. Here are explicit common forward profiles. For fixed $`j`$ put $`H=h_j/n`$, $`D=2j+2`$. For a positive integer $`M`$ choose $`J=\lfloor M^{3/4}\rfloor`$ distinct $`k`$ from $`1,\ldots,M`$ having the smallest values of
```math
{\cal N}(H(\cdot+kD)-H).
```
Break ties in increasing order of $`k`$. Take the rescaled angular coefficient to be $`J^{-1}\sum_{k\ {\rm chosen}}H(\cdot+kD)`$. For its scalar envelope take $`8\sup|H|/J`$ on $`(-MD-j-1,0)`$. All copies are disjoint and supported there. In particular the forward comass is $`O_j(1/J)`$, and the box part of $`\eta`$ is $`O_{j,n}(\sqrt M/J)`$ since a fixed short box meets boundedly many pieces at fixed $`j`$. The zeta part is $`O_{j,n}(1/J)`$ by reciprocal-square summability. The constant scalar envelope over the gaps matters here. Giving it the same recurrent pattern as the angular part could retain scalar zeros.

For any tolerance, the shifts $`k`$ giving a smaller squared error than that tolerance have positive lower density. First truncate the spectral norm to a finite set, controlling the omitted error by four times its original squared tail. Visits of the powers of $`(e^{-i\nu D})`$ to any identity neighborhood in the finite torus have bounded gaps, by compactness of the closed subgroup they generate. Thus all selected errors tend to zero as $`M\to\infty`$, since $`J/M\to0`$. The mixed vector converges in norm to that of $`H`$. Section 3 now applies.

Take the normalized rank of the intersection of the diagonal cuts, using the actual widths corresponding to these effective widths. Let $`M\to\infty`$, then $`j\to\infty`$. The result $`V_n`$ is the volume for edge coordinates $`q_\nu/n`$ on all forward edges. Both limits exist by §3. Define $`{\cal V}(a,s)=\lim_{n\to\infty} V_n`$.

## 6. Computing the limit

For a finite nonempty set $`S`$ use $`\kappa_S=\sum_{S}r_\nu q_\nu`$, effective width $`1+\kappa_S/n`$, and the same edges restricted to $`S`$. Choose $`d_\nu\ge0`$ with $`\sum_S r_\nu d_\nu=1`$ and use
```math
D_\nu=d_\nu I_n+(q_\nu/n)\mathbf 1\mathbf 1^T .
```
These matrices are positive semidefinite. To compute (4) work modulo $`z_i^2=0`$ for all $`i`$, and put $`Z=\sum z_i`$. The ordinary rank-one determinant formula, valid here because the matrices are real, gives
```math
\prod_{\nu\in S}\det(I+\operatorname{diag}(z_i)D_\nu)^{r_\nu}
           = e^Z\prod_{\nu\in S}(1+q_\nu Z/n)^{r_\nu}.
```
Write $`e_b`$ for elementary symmetric functions of the $`q_\nu`$ with $`r_\nu`$ repetitions. Taking $`S`$ increasing to all modes at fixed $`n`$ is justified by §3 and $`e_b\le\kappa^b/b!`$. Hence
```math
V_n=\sum_{b=0}^n
                    \frac{n(n-1)\cdots(n-b+1)}{n^b}\,e_b .
```
The coefficients increase to one at fixed $`b`$, so
```math
{\cal V}(a,s)=\prod_{\nu\ge0}(1+q_\nu)^{r_\nu}.
```
The paired Hadamard product of the completion gives exactly (1), since $`1+q_\nu=(s^2+\nu^2)/(a^2+\nu^2)`$ and the central factor is $`(s/a)^{2r}`$. In fact the finite-$`n`$ relative error is bounded by
```math
0\le 1-\frac{V_n}{{\cal V}}\le
           \frac1{2n}\left(\sum_\nu r_\nu\frac{q_\nu}{1+q_\nu}\right)^2
       =\frac1{2n}\left(\sum_\nu r_\nu\frac{s^2-a^2}{s^2+\nu^2}\right)^2 . \tag{6}
```
Indeed under the product weights the index $`b`$ has the law of a sum of independent Bernoulli variables with parameters $`q_\nu/(1+q_\nu)`$. The factor multiplying $`e_b`$ is the probability that $`b`$ independent uniform choices among $`n`$ labels are all different, taken as zero if $`b>n`$. Use the union bound on pairs and the second factorial moment. The bound stays finite as $`a\downarrow0`$ for fixed $`s`$. No rate for the earlier limits is asserted.

## 7. The arithmetic question

One gets
```math
\lim_{s\to\infty}\lim_{a\downarrow0}
       \frac{a^{2r}{\cal V}(a,s)}{\alpha^{2s}\Gamma(1+s)^2}
                      = C_E^{-2}.
```
Thus for the two products of §6 of [`relative.md`](relative.md), write $`{\cal V}_A,{\cal V}_B`$ for the products of the individual counts over their rational factors with multiplicities. Equal orders of vanishing, conductors and archimedean factors give
```math
\lim_{s\to\infty}\lim_{a\downarrow0}
                     {\cal V}_A(a,s)/{\cal V}_B(a,s)
                          =(C_B/C_A)^2 .
```
In the imaginary quadratic case the desired evaluation is the square of
$`R_B\#\mathrm{Ш}(B)t_A^2/(R_A\#\mathrm{Ш}(A)t_B^2)`$.
The construction supplies a rank of intersections on the analytic side and leaves a comparison with the integral point and torsor measurements on the arithmetic side. The trace correction $`\kappa`$ alone gives no such evaluation. In particular the rank here is normalized in a limiting category, so a claim of integrality based simply on the word “rank” would be invalid.

## 8. Removing the square in (1)

There is a way to use just one of the two signed ordinates in the determinant. It uses the two real coordinates $`1,I`$ with $`I^2=-1`$ in $`\mathbb H`$ and the commuting complex scalar $`i`$. A circularly polarized profile of this kind was suggested by the separate Claude calculation on repeated waves. In the complexification put
```math
e=(1+i I)/2.
```
Then $`e^\dagger=e`$, $`e^2=e`$, and $`|e|^2=1/2`$. Set $`e_0=1`$, $`e_\nu=e`$ for positive frequencies and $`m_\nu=r_\nu |e_\nu|^2`$, so the weights are now exactly the multiplicities.

**Restricted determinant rule.** In (4) take real symmetric scalar matrices $`D_\nu`$, put the off-diagonal target $`(D_\nu)_{ji} e_\nu`$ on the edge, and take $`k_i=\sum m_\nu (D_\nu)_{ii}`$. The formula then holds with exponent $`m_\nu`$.

To check the rule use (5) on real scalar columns with probe targets $`x_{j,\nu}e_\nu`$. In the mean step the new off-diagonal is governed by
```math
(x_{j,\nu}e_\nu)(x_{i,\nu} e_\nu)^\dagger
              =x_{j,\nu}x_{i,\nu}e_\nu .
```
The mean diagonal increment is $`\sum m_\nu x_{i,\nu}^2`$ by (2). Individual increments need not lie on the projected line. The complexified space already used for the finite-law iteration in §4 controls their fluctuations. After this mean step the arguments for monotonicity, Schur elimination, and propagation take place on real symmetric scalar matrices with the new weights. In particular one needs no determinant convention on the full complexified quaternion algebra.

For the construction in §5 write $`B_R`$ and $`A_R`$ for the scalar kernels
```math
B_R(t)=\frac{1_{1/R<|t|<R}}{2\pi t},\qquad
      A_R(t)=\frac{1_{|t|<R}}{2R},\quad R>1 .
```
For a function $`h`$ as there and any desired central target $`\theta\ge0`$ use
```math
H_R=\tfrac12 h+(h*B_R) I+
                    (\theta-\tfrac12\widehat h(0)) A_R .
```
At fixed $`R`$ this is integrable with bounded variation and can be approximated by compact steps as in §5. The envelopes still use real Euclidean norms in four dimensions. Now $`\widehat B_R(u)=i\pi^{-1}\int_{1/R}^R\sin(ut)\,dt/t`$ is uniformly bounded and tends to $`(i/2)\operatorname{sgn}(u)`$. Thus as $`R\to\infty`$ the target at every positive frequency is $`q_\nu e`$, and that at the center is $`\theta`$. Convergence holds in the weighted norm, since $`|\widehat A_R(u)|\le 1/(R|u|)`$ off zero and $`\widehat h`$ is square summable on the spectrum.

Use $`H_R/n`$ for the common edge template and take the $`R`$ limit after the step approximation, before the $`n`$ limit. Replace $`\kappa`$ by
```math
\kappa'=\tfrac12\kappa+
                   r(\theta-\tfrac12\widehat h(0)).
```
This is a geometric prescription since $`r=\lim_{R\to\infty}{\cal N}(A_R)`$, with zero value allowed. Section 6 with the new weights gives
```math
{\cal W}_\theta(a,s)=
           (1+\theta)^r\prod_{\nu>0}(1+q_\nu)^{m_\nu}.
```
The two useful choices are
```math
\begin{aligned}
          {\cal W}_{s/a-1}(a,s)&=\Lambda(E,1+s)/\Lambda(E,1+a),\\
   {\cal W}(s):=\lim_{a\downarrow0}{\cal W}_0(a,s)
                &=\Lambda(E,1+s)/(\alpha C_E s^r).
 \end{aligned}                                                     \tag{7}
```
For the second line the *entire limiting edge vector has zero central coordinate*. The trace correction stays bounded in this limit at fixed $`s`$, by reciprocal-square summability on the noncentral spectrum. The error estimate (6) holds with just the positive ordinates and multiplicities $`m_\nu`$ in this case, and with $`s^2/(s^2+\nu^2)`$ at $`a=0`$. For each $`n`$ it is legitimate to take $`a\downarrow0`$ before the final $`n`$ limit, since the noncentral coordinates converge in the spectral norm, and the adjusted widths also converge.

Consequently the proposed normalization can be tested directly against the paired average $`F_k`$ of [`jet-lattice.md`](jet-lattice.md). For $`b_E=\Omega_E\prod c_p(E)`$ the identity needed is
```math
\lim_{s\to\infty}\frac{s^r{\cal W}(s)}
                           {\alpha^s\Gamma(1+s)}
            =\frac1{b_E}\lim_{j\to\infty} F_{j!}(1).
```
The left side is $`1/C_E`$. The right side uses the point and torsor lattices, and equals $`d_E^2/(b_E\operatorname{Reg}_E\#\mathrm{Ш}(E))`$. This shows explicitly that an identity based solely on the *central component* of the new profiles could not compute their full volume. For instance this component is identically zero while the volume changes strictly with $`s>0`$.

## 9. An alternative with one real coordinate

For (7)'s first ratio one can stay in the real subspace of §4. A separate comparison calculation gave the identity
```math
\sqrt{\frac{u^2+s^2}{u^2+a^2}}-1
    =\frac1\pi\int_{a^2}^{s^2}
       \sqrt{\frac{s^2-x}{x-a^2}}\frac{dx}{u^2+x}.
```
Indeed substitute $`x=a^2+(s^2-a^2)\sin^2 t`$, then use the elementary integral of $`1/(u^2+x)`$ in $`t`$ obtained by putting $`y=\tan t`$. Use the same positive mixture of $`e^{-\sqrt{x}|t|}/(2\sqrt x)`$ in place of $`h`$, and of $`{\cal N}(e^{-\sqrt{x}t}1_{t>0})`$ in place of $`\kappa`$, taking compact step limits first. The mixture is over a bounded interval away from zero at fixed $`a`$, with integrable weight. This time §6 directly gives $`\Lambda(E,1+s)/\Lambda(E,1+a)`$. It includes $`s/a-1`$ at zero. For any finite collection of elliptic curves one can choose the same shifts in §5 by minimizing the sum of the squared errors. This again works by finite simultaneous recurrence.

## 10. A fixed profile and the top coefficient

The projection in §8 has an advantage for the Taylor coefficients. Put $`s=1,\theta=0`$ in its construction and take $`a\downarrow0`$. For each $`n\ge1`$ use the **unscaled** common edge profile, without the divisor $`n`$, and use effective width
```math
\beta=\lim_{a\downarrow0}\kappa'
                      =\sum_{\nu>0}m_\nu/\nu^2
```
at every vertex. Thus the prescription is the same for every $`n`$. There is no independent width increment. Write $`P_n`$ for the limiting intersection rank, $`P_0=1`$. Taking $`D_\nu=\nu^{-2}\mathbf1\mathbf1^T`$ for each positive mode in the restricted determinant rule and passing to the limit gives
```math
P_n=n!\,e_n((\nu^{-2})_{\nu>0}),\qquad
     \Lambda(E,1+z)=\alpha C_E z^r
                              \sum_{n\ge0}P_n\frac{z^{2n}}{n!},       \tag{8}
```
where the ordinates in $`e_n`$ have their ordinary multiplicities. The first equality follows by extracting the multilinear coefficient of $`\prod (1+Z/\nu^2)^{m_\nu}`$. There is no $`e^Z`$ factor because all the diagonal budget was assigned to the rank-one terms. The second follows from the paired product.

There is an effective asymptotic normalization using no elliptic coefficients beyond $`a_1=1`$. Set $`m=2n+r`$ and
```math
A_{n,r}(\alpha)=\frac{2 n!}{\alpha m!}
      \int_0^\infty e^{v-e^v/\alpha}v^m\,dv .
```
Then
```math
\frac{C_E P_n}{A_{n,r}(\alpha)}
      =1+O_E\!\left(\exp[-c\,m/\log m]\right)                  \tag{9}
```
for any fixed $`0<c<\log 2`$ and all sufficiently large $`m`$.

To verify (9), split the Mellin integral at $`y=1`$ after conductor scaling and use the functional equation. At the matching parity the two halves agree, and (8) gives
```math
C_E P_n=\frac{2n!}{\alpha m!}
       \sum_{k\ge1} a_k(E)\int_0^\infty e^{v-ke^v/\alpha}v^m\,dv .
```
The series is absolutely convergent at each fixed $`m`$. For $`k\ge2`$ put $`w=v+\log k`$. The ratio of the sum of their absolute contributions to that of $`k=1`$ is bounded by the expectation of
```math
\sum_{2\le k\le e^w}
         \frac{|a_k(E)|}{k}\,(1-(\log k)/w)^m
```
for the probability density proportional to $`e^{w-e^w/\alpha}w^m`$ on $`w>0`$. Use $`|a_k|\le d(k)\sqrt k\le2k`$. Below $`w=(1+\epsilon)\log m`$ the sum is at most $`2\sum_{k\ge2} k^{-m/((1+\epsilon)\log m)}`$, which gives the claimed rate on choosing $`\epsilon>0`$ small enough. Above that cutoff bound the sum by $`2e^w`$. For all large $`m`$, $`2w+m\log w\le e^w/(2\alpha)`$ throughout this range since the ratio to $`e^w`$ decreases there. The remaining integral is $`O_\alpha(\exp(-m^{1+\epsilon}/(2\alpha)))`$, and its normalizing denominator is bounded below by restricting to $`[1,2]`$.

It follows that with this fixed profile, a proof of
```math
\lim_{n\to\infty}\frac{P_n}{A_{n,r}(\alpha)}
                =\frac{1}{\Omega_E\prod c_p}\lim_{j\to\infty}F_{j!}(1)
```
would suffice. In particular the only large external parameter on the left after constructing the profile is the number of vertices. Equation (9) evaluates the left side analytically, leaving its evaluation by arithmetic intersection theory open.

**Checks.** On $`y^2+y=x^3+x^2-2x`$ of conductor 389 with $`r=2`$, I computed the Mellin moments with $`a_p`$ from point counts and the other coefficients by the Hecke recurrence. Simpson integration in $`0\le v\le10`$ at 4096 and 8192 panels, truncating the exponential series after $`\lfloor76\alpha e^{-v}\rfloor+3`$ terms, gave the following relative errors for $`A_{n,r}/P_n`$ compared with $`C_E\approx0.75931650028843`$. The tail starting at $`k=2`$ was summed separately.

| $`n`$ | Relative error |
|---:|---:|
| 8 | $`1.0718\cdot10^{-2}`$ |
| 16 | $`6.2207\cdot10^{-4}`$ |
| 32 | $`4.1884\cdot10^{-6}`$ |
| 64 | $`5.5763\cdot10^{-10}`$ |
| 128 | $`5.9166\cdot10^{-17}`$ |

Both resolutions agreed on the displayed digits. This is a floating-point check of the Mellin estimate, using (8) to compute $`P_n`$ analytically. The geometric intersection ranks were not computed independently. The substitution in §9 was tested by 512 midpoint nodes for 30 triples $`a,s,u`$ with relative disagreement below $`10^{-12}`$.
