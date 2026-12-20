# Spectral norm and interpolation

> Early calculation, unreviewed. This earlier argument uses the restriction-system assumptions. Compare [separation of the spectrum](../notes/separation.md) and [the audit of the modes](../notes/modes-audit.md).

## 1. The full spectral inequality

My main source is the following file at commit `da599f2cecbc41da346df8a6f7af76ef37f27771`.

[rh-sym / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex)

I use (10.15), (11.1), (11.3)–(11.7), (11.10), the proof of Lemma 11.4, Theorem 11.6 and (12.1), particularly lines 46914–47065, 47150–47206 and 47357–47435.

Write
```math
\rho P=a(x)+4\langle\gamma,f(x)\rangle,\qquad a\ge8|f|,
```
where $`a,f`$ are compactly supported step functions. Put
```math
\widehat g(u)=\int_{\mathbb R}g(x)e^{iux}\,dx
```
and let $`Z_0,Z_E`$ be the signed ordinates of the completed zeta and elliptic functions, counted with multiplicity. Define
```math
B(P)=\frac12\sum_{u\in Z_0}|\widehat a(u)|^2+
       \sum_{u\in Z_E}\|\widehat f(u)\|^2.
```
Both series converge absolutely by the step-function Fourier bound and the reciprocal-square zero sums.

My first result is
```math
\boxed{E(P,t)\ge B(P)\qquad(t>0).} \tag{1}
```

This extends to step profiles whose individual intervals have length less than one. On each nonzero constant piece the square of the normalized angular numerator is a polynomial of degree two taking values in $`[1/4,9/4]`$. Equation (11.5) gives regularity by subdivision and finite maxima.

### The exact comparison error

Write $`\mathscr E_w(P)=E(P,w-\mu(P))`$. For a fixed template $`P`$, let $`Q`$ consist of $`n`$ disjoint copies with rescaled data
```math
\frac1n\big(A_j a(x-jD),B_j f(x-jD)\big),\qquad
 |B_j|\le A_j\le M.
```
Take $`D>d_P+1`$, where $`d_P`$ is the support diameter. The initial profile $`P_*`$ may be $`P`$ or zero.

I obtain, uniformly in $`D`$ and every admissible width,
```math
\mathscr E_w(P_*+Q)-\mathscr E_w(P_*)
 \le B(P_*+Q)-B(P_*)+O_{E,P,M}(n^{-1}).
 \tag{2}
```

Here are the individual checks.

* **Local costs.** A fixed subdivision of the template suffices for every copy. Equation (11.5) and homogeneity give $`O_{E,P}(A_j^2/n^2)`$ per copy. The sum is $`O_{E,P,M}(1/n)`$. The global estimate (11.6) alone would lose this saving.
* **Omitted coincidences.** In (11.4) only fixed primes with $`\log p\le d_P`$ are excluded from the old-new terms. The new rescaled profile has supremum $`O_{P,M}(1/n)`$, so the old-new overlap at every lag is $`O_{P,M}(1/n)`$. Equation (11.10) sums their weights. The other finite-prime modifications in (12.1) obey the same bound on the mixed terms, and the new-new overlap is at most the new squared $`L^2`$ norm, again $`O_{P,M}(1/n)`$.
* **Mass and comass.** Add the exact increment of $`\mu\nu`$ before estimating any term in (11.4), as at lines 47419–47425. No upper bound on the exponentially growing comass is needed.
* **Angular coefficient.** Averaging the four conjugations gives $`4\Re(h_p^j)\langle v,v'\rangle=2b(p^j)\langle v,v'\rangle`$. The two signed atoms of (11.7) account for this factor two. The scalar coefficient is half the elliptic coefficient.

For completeness, the primitive calculation needed for the last comparison is more precise than the stated rectangle estimates (11.8)–(11.9). Set $`c_0=1/2,\ c_E=1`$, and use $`r_{0,k}=2k+1/2,\ r_{E,k}=k+1`$. The proof of Lemma 11.4 gives
```math
H_\bullet(x)=\frac{m_\bullet x^2}{2}
 +2c_\bullet\sum_{u>0}\frac{1-\cos ux}{u^2}
 +b_\bullet|x|
 -c_\bullet\sum_{k\ge0}\frac{1-e^{-r_{\bullet,k}|x|}}{r_{\bullet,k}^2},
 \tag{3}
```
with $`m_0=0,\ m_E=r_{\rm an}`$.

Use the four-corner formula at lines 47195–47199. The trigonometric and quadratic terms in (3) give exactly $`B`$. For distinct copies the linear term cancels, as do the constant parts of the gamma series. The remaining pairing is bounded by
```math
C_P\exp\big(-\tfrac12(|i-j|D-d_P)\big).
```
The gamma and linear pairings on one copy are bounded constants before scaling. Consequently the residual new-new contribution is
```math
O_{P,M}\left(\frac1{n^2}
 \left(n+\sum_{i\ne j}e^{-|i-j|D/2}\right)\right)
 =O_{P,M}(1/n).
```
The old-new contribution is $`O_{P,M}(1/n)`$ by the corresponding geometric series. This proves (2).

Using just the bounded remainder in the printed rectangle estimates would give $`O(1)`$ here. Retaining the gamma series is essential.

### Simultaneous cancellation

Choose finite sets $`U_0,U_E`$ of distinct positive ordinates. Choose $`D>d_P+1`$ such that $`u\mapsto e^{iuD}`$ is injective on the distinct elements of $`Z_0\cup Z_E\cup\{0\}`$. The excluded spacings form a countable set.

Take
```math
\begin{aligned}
 B_j&=-1-2\sum_{v\in U_E}\cos(vjD),\\
 A_j&=1+2|U_E|+2|U_0|-2\sum_{v\in U_0}\cos(vjD).
 \end{aligned}
```
Then $`A_j\ge|B_j|`$. The new mass is $`O_{P,M,D}(1/n)`$, so a fixed original width remains admissible for large $`n`$.

The Fourier multipliers are $`n^{-1}\sum_j A_je^{iujD}`$ and $`n^{-1}\sum_j B_je^{iujD}`$. By the finite geometric sum, the latter tends to $`-1`$ at zero and the selected signed elliptic ordinates, and zero at the other elliptic ordinates. The former tends to $`-1`$ at the selected signed scalar ordinates and zero at the others. The scalar constant contributes nothing because $`\zeta(1/2)\ne0`$.

These limits hold separately even when a scalar and elliptic ordinate coincide. The multipliers are uniformly bounded for the chosen finite sets, permitting dominated convergence.

Nonnegativity from (10.15) and (2) now bound the original energy below by the sum of the canceled spectral terms. Exhausting the finite sets proves (1), with the elliptic central contribution $`r_{\rm an}|\widehat f(0)|^2`$.

## 2. Exact recovery of the norm and leading coefficient

Let $`\tau_y`$ translate the rescaled data and set
```math
P_{n,D}=\frac1n\sum_{j=1}^n\tau_{jD}P.
```
Taking $`P_*=0`$ in (2) and applying (1) gives
```math
0\le E(P_{n,D},t)-B(P_{n,D})\le C_P/n.
```
For fixed $`n`$, each Fourier multiplier of the average has modulus at most one. Simultaneous recurrence on any finite set of ordinates produces arbitrarily large integer $`D`$ making all of its multipliers arbitrarily close to one. Exhaustion gives
```math
\boxed{B(P)=\lim_{n\to\infty}\limsup_{D\to\infty}
                  E(P_{n,D},t).} \tag{4}
```
The limsup is justified without assuming the existence of an ordinary inner limit. Genericity of $`D`$ was needed for cancellation only.

For a unit vector $`e`$, write
```math
X_E(x)=B((8,e)1_{(0,x)})-B((8,0)1_{(0,x)}).
```
Then
```math
X_E(x)=rx^2+4\sum_{u>0}\frac{1-\cos ux}{u^2}.
```
In particular, for $`s>0`$,
```math
D_E(s)=\frac12\int_0^\infty(X_E(x)-rx^2)
              \int_0^s t^2e^{-tx}\,dt\,dx
       =\sum_{u>0}\log(1+s^2/u^2).
```
The paired Hadamard product, with $`\alpha=\sqrt N/(2\pi)`$, gives
```math
\frac{\Lambda(E,1+s)}{\alpha s^r}=C_Ee^{D_E(s)}.
 \tag{5}
```
Thus the determinant formula in §4 of [`spectral.md`](../notes/spectral.md) has the correct constant and sign.

A useful additional consequence of (3) is that the recovered norm itself determines every good-prime trace by a derivative jump:
```math
\boxed{\Delta X_E'(\log p)=-\frac{2a_p(E)\log p}{p}.}
 \tag{6}
```
Indeed, away from zero the gamma and linear corrections are smooth, and the positive-lag atom in (11.7) has mass $`-a_p\log p/p`$. Here $`\Delta`$ denotes right derivative minus left derivative.

## 3. A further arithmetic consequence of the norm

The following is my additional derivation. It uses the October first-moment calculation, low-corank BSD, the December rank and finiteness results, and classical Rankin–Selberg orthogonality.

Let $`E_1,\ldots,E_d`$ be pairwise nonisogenous rational elliptic curves of conductor $`N`$ and common rank $`r`$. Put $`j=r\bmod2`$, $`H_0=24N`$, and vary positive squarefree $`D\equiv1\pmod{H_0}`$.

Define the arithmetic weight
```math
V_i(D)=
 \mathbf1_{\operatorname{rank}E_i^D=j}
 \frac{\Omega_{E_i^D}\operatorname{Reg}_{E_i^D}
             \#\mathrm{Ш}(E_i^D)\prod_p c_p(E_i^D)}
      {|E_i^D(\mathbb Q)_{\rm tors}|^2}.
```
The supplied results imply $`V_i(D)=L^{(j)}(E_i^D,1)`$.

For fixed nonnegative smooth $`\Phi`$ supported in $`(1,2)`$, let
```math
\mu_{i,X}(D)=
 \frac{\Phi(D/X)V_i(D)}{\sum_D\Phi(D/X)V_i(D)}.
```

**The weighted arithmetic distributions of different curves become mutually singular.** More precisely, for $`i\ne k`$ and every fixed $`Y`$,
```math
\limsup_{X\to\infty}\sum_D\sqrt{\mu_{i,X}(D)\mu_{k,X}(D)}
 \ll_{E_i,E_k}
 \exp\left(-\frac1{32}
 \sum_{\substack{p\le Y\\p\nmid H_0}}
 \frac{(\Delta X_{E_i}'(\log p)-\Delta X_{E_k}'(\log p))^2}
      {(\log p)^2}\right).
 \tag{7}
```
The right side is $`O((\log Y)^{-1/4})`$. In particular the affinity on the left tends to zero. This form uses only fixed-progression asymptotics, so it does not require uniformity in a growing modulus.

### Proof

Use the first-moment source

[Goldfelds / build/sections/01-nonvanishing.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/01-nonvanishing.tex)

Lemma 10.1, equations (10.1), (10.6)–(10.9), especially lines 209–281, give the leading constants for odd sign. For even sign the same proof uses the simple-pole kernel $`e^{z^2}\Gamma(1+z)/z`$. This change is an additional deduction already described in §1 of [`twists.md`](../notes/twists.md). It removes the leading logarithm. The estimates away from the origin continue to apply.

For $`p\nmid H_0`$, put
```math
\lambda_i(p)=a_p(E_i)/\sqrt p,\qquad
 L_i^\epsilon(p)=
 (1-\epsilon\lambda_i(p)/\sqrt p+1/p)^{-1},
```
```math
D_i(p)=p^{-1}-p^{-2}
      +(1-p^{-1})(L_i^+(p)+L_i^-(p))/2.
```
Comparing the leading residues with and without an imposed nonzero residue class modulo $`p`$ gives
```math
\begin{aligned}
 \Pr_i(\chi_D(p)=\epsilon)&=
 \frac{(1-p^{-1})L_i^\epsilon(p)}{2D_i(p)}
                  &&(\epsilon=\pm1),\\
 \Pr_i(\chi_D(p)=0)&=\frac{p^{-1}-p^{-2}}{D_i(p)}.
 \end{aligned}
```
For any fixed finite set of such primes, the limiting joint distribution is the product of these factors. This follows first for prescribed nonzero signs using the Chinese remainder theorem and the factorization of the residue. Inclusion-exclusion supplies the zero signs.

Cauchy–Schwarz on each cell of this finite partition bounds the affinity of the original measures above by that of the coarsened distributions. The latter converges to the product of the local affinities. Expanding the displayed probabilities, uniformly using $`|\lambda_i|\le2`$, gives
```math
\sum_{\epsilon=0,\pm1}
     \sqrt{\Pr_i(\epsilon)\Pr_k(\epsilon)}
 =1-\frac{(\lambda_i(p)-\lambda_k(p))^2}{8p}
       +O(p^{-3/2}).
```
Taking products and substituting (6) gives (7).

Finally Rankin–Selberg orthogonality gives
```math
\sum_{p\le Y}\frac{(\lambda_i(p)-\lambda_k(p))^2}{p}
 \ge 2\log\log Y-O(1).
```
For the needed one-sided estimate, the two self-convolutions have simple poles at one, while the cross-convolution is holomorphic there because the newforms are distinct. Apply their logarithmic Euler products at $`1+1/\log Y`$, discard the absolutely convergent higher powers, and use the elementary prime upper bound to replace the Abel weights by the cutoff at bounded cost. This proves the claimed decay.

Thus (7) is a direct inequality between restriction-energy data and distributions of actual low-rank regulators and Sha orders.

## 4. Finite positive interpolation of the determinants

The separation in (7) yields a finite exact identity.

For all sufficiently large $`X`$, choose $`D_1,\ldots,D_d`$ from the common progression in $`(X,2X)`$ so that the matrix
```math
M_{ik}=V_i(D_k)
```
has positive diagonal and, after dividing column $`k`$ by $`M_{kk}`$, tends to the identity as $`X\to\infty`$.

Indeed,
```math
\mathbb E_{\mu_{k,X}}
       \sum_{i\ne k}\sqrt{\mu_{i,X}(D)/\mu_{k,X}(D)}
 \longrightarrow0.
```
Choose a point in the support at which this sum is at most its expectation. The normalizing masses have ratios tending to positive finite constants by the same first moments. This proves the assertion about the columns.

Let $`f_i`$ be the attached normalized newforms. On their real span define the functionals
```math
\ell_k(g)=L^{(j)}(g\otimes\chi_{D_k},1).
```
The matrix just proved invertible is $`\ell_k(f_i)`$. Let $`g_k`$ be the basis dual to the $`\ell_k`$. Therefore
```math
f_i=\sum_k V_i(D_k)g_k.
```

For $`s>0`$ define the common analytic coefficients
```math
w_k(s)=\frac1{\alpha s^r}
 \int_1^\infty g_k(it/\sqrt N)
       \big(t^s+(-1)^r t^{-s}\big)\,dt.
```
Since every form in the span has central vanishing of order at least $`r`$, these have removable singularities at zero, with
```math
w_k(0)=\frac{2}{\alpha r!}
       \int_1^\infty g_k(it/\sqrt N)(\log t)^r\,dt .
```
The Mellin identity is at lines 62135–62155 of

[bsd-rank / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex).

Using (5) and linearity proves
```math
\boxed{C_{E_i}e^{D_{E_i}(s)}
       =\sum_{k=1}^d w_k(s)V_i(D_k)\qquad(s\ge0).} \tag{8}
```

The $`D_k`$ can be chosen so that every $`w_k(s)`$ is positive for every $`s\ge0`$. To see this, normalize the columns of $`M`$ as above. The vector on the left of (8) is strictly positive. Its coordinate ratios are uniformly bounded above and below on $`[0,\infty)`$, since at zero the ratios are $`C_{E_i}/C_{E_l}>0`$, and at infinity they tend to one by the common conductor, rank and $`L(E_i,1+s)\to1`$. An inverse matrix sufficiently close to the identity preserves positivity uniformly on this set of vectors. Undoing the positive column rescalings preserves positivity as well.

In particular, the spectral determinant admits the finite representation
```math
\boxed{
 e^{D_{E_i}(s)}
 =\frac{\sum_k w_k(s)V_i(D_k)}
        {\sum_k w_k(0)V_i(D_k)}.}
 \tag{9}
```
The arithmetic inputs here are rank-zero twists for even $`r`$, and rank-one twists for odd $`r`$.

## 5. The remaining gap

Write $`T(A)=|A(\mathbb Q)_{\rm tors}|`$ and
```math
R(A)=\frac{\operatorname{Reg}_A\#\mathrm{Ш}(A)\prod_p c_p(A)}
                   {T(A)^2}.
```
The positive discriminants used above satisfy
$`\Omega_{E_i^{D_k}}=\Omega_{E_i}/\sqrt{D_k}`$, with the full real-period convention.

Equation (8) at zero consequently gives
```math
\frac{C_{E_i}}{\Omega_{E_i}}
 =
 \sum_k\frac{w_k(0)}{\sqrt{D_k}}\,
  \mathbf1_{\operatorname{rank}E_i^{D_k}=j}\,R(E_i^{D_k}).
 \tag{10}
```
To complete strong BSD by this route requires an independent proof of the finite arithmetic identity
```math
\boxed{
 R(E_i)=
 \sum_k\frac{w_k(0)}{\sqrt{D_k}}\,
  \mathbf1_{\operatorname{rank}E_i^{D_k}=j}\,R(E_i^{D_k}).}
 \tag{11}
```

The weights have explicit Mellin definitions. They still contain the higher-order analytic comparison. Positivity and invertibility do not force (11). In fact, the near-diagonal matrix argument would give a positive representation for any prescribed strictly positive vector using suitably chosen coefficients. The essential missing assertion is that the particular Mellin coefficients give the integral Mordell–Weil covolumes and the finite cohomology orders.

The arithmetic hypotheses and normalizations I used are in the following sources.

* [exact-low / build/sections/01-introduction.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/01-introduction.tex), Theorem 1.1 and (1.1)–(1.2), lines 26–62.
* [sha-finite / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex), Theorem 1.1 and Kummer sequence (1.1), lines 168–183 and 319–333.
* [bsd-rank / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex), rank theorem lines 259–288 and height normalization on division points lines 3394–3407.

**Conclusion.** The spectral construction succeeds through exact recovery of the leading coefficient. The additional separation inequality (7) and finite interpolation (8)–(10) connect that construction to low-rank arithmetic volumes. I have not established (11) in higher rank, so this is not a proof of the full leading coefficient formula.
