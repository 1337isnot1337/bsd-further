# A regularized determinant of the zero spectrum

> Early calculation, unreviewed. The analytic determinant and the arithmetic Euler characteristic are calculated separately. See [the scale integral](../notes/scale-integral.md).

**Outcome.** I have no proof of the leading-term formula in rank ≥ 2. The spectral route is a closed loop: energies → zeros → determinant returns $`C_E=L^{(r)}(E,1)/r!`$ by Hadamard plus the explicit formula, with no arithmetic object in between. The December arithmetic side carries only the rank, so it supplies no independent second evaluation. Below are the explicit maps, three exact identities, the obstructions, and the residual gap.

Nothing was run. All derivations are by hand against the cited lines. I checked statements of the December papers, not their proofs.

Sources (commit da599f2):
- RH: [rh-sym / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex)
- RK: [bsd-rank / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex)
- OCT: [exact-low / build/sections](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections)

## 1. Exact identities (my derivations)

Hypotheses used: RH Theorem 1.1, rank equality (RK lines 273–278), finite Ш, and order ≤ 1 with functional equation (RH line 47157).

Notation:
- $`\Lambda(E,1+z)=(\sqrt N/2\pi)^{1+z}\Gamma(1+z)L(E,1+z)`$, with zeros $`z=\pm iu`$ of multiplicity $`m(u)`$, and $`m(0)=r`$.
- $`c=\log(2\pi/\sqrt N)+\gamma`$.
- $`H(t)=\tfrac r2t^2+ct+G(t)-D(t)`$ is the second primitive of the prime-power measure $`K_E`$ (RH eq. (11.7); proof of Lemma 11.4, lines 47161–47199; eq. (1.1)).
- $`G=2\sum_{u>0}m(u)(1-\cos ut)/u^2`$ and $`D=\sum_{n\ge1}(1-e^{-nt})/n^2`$.

**Theorem A (relative determinant).** For every real $`x>0`$,
```math
\log C_E=-cx-\sum_{n\ge1}\Big[\log\big(1+\tfrac xn\big)-\tfrac xn\Big]-r\log x-\sum_{u>0}m(u)\log\Big(1+\frac{x^2}{u^2}\Big)+\log L(E,1+x),
```
and $`|\log L(E,1+x)|\le 2\log\zeta(x+\tfrac12)`$ for $`x>\tfrac12`$. Hence
```math
C_E^{-1}=\lim_{x\to\infty}x^r e^{cx}\prod_{u>0}\Big(1+\frac{x^2}{u^2}\Big)^{m(u)}\prod_{n\ge1}\Big(1+\frac xn\Big)e^{-x/n}.
```

*Proof.* $`\xi(z)=\Lambda(E,1+z)/z^r`$ is entire of order ≤ 1, nonzero at 0, and even, since $`\epsilon=(-1)^r`$ is forced by $`\xi(0)\ne0`$. Hadamard with paired zeros gives $`\xi(z)=\xi(0)e^{Bz}\prod(1+z^2/u^2)`$, and evenness gives $`B=0`$. Also $`\xi(0)=(\sqrt N/2\pi)C_E`$. Take logarithms at real $`x`$ and insert the Weierstrass product for $`1/\Gamma(1+x)`$. The bound uses $`|A(p^j)|\le 2p^{j/2}`$. ∎

This is the regularized determinant: zeros of Λ relative to the poles of the Gamma factor, normalized where the Euler product is 1. Its inputs are exactly the four ingredients of $`H`$.

**Theorem B (energy transform).** Put $`\mathcal S_E(a)=K_E[1_{(0,a)},1_{(0,a)}]/a^2=2H(a)/a^2`$. This is the elliptic term of RH eq. (12.1) for one wave with $`|q|=1`$, all primes, $`\omega_p=1`$. Then for all $`x>0`$,
```math
\log L(E,1+x)=-\int_{\log 2}^{\infty}\mathcal S_E(a)\,e^{-xa}\Big(1+xa+\tfrac{(xa)^2}{2}\Big)\frac{da}{a},
```
```math
\log C_E=\lim_{T\to\infty}\Big[r\log(e^{\gamma-3/2}T)-\int_{\log 2}^{T}\mathcal S_E(a)\frac{da}{a}\Big].
```
Moreover $`G(t)-D(t)=-\tfrac r2t^2-ct`$ on $`[0,\log 2]`$, so the zeros alone determine $`c`$ and $`N`$.

*Proof.* $`\log L(E,1+x)=-\int_{t>0}t^{-1}e^{-xt}K_E(dt)`$ for $`x>\tfrac12`$. Integrate by parts twice using $`H''=K_E`$ and $`H=0`$ on $`[0,\log 2]`$, then continue in $`x`$ using $`H=O(t^2)`$. The limit is eq. (1) of [`asymptotic.md`](../notes/asymptotic.md), and I rechecked its constant $`\psi(3)=3/2-\gamma`$. ∎

**Proposition R (spectrum from repeated translates).** Fix $`q\in\mathbb H`$, $`b\ge 8|q|`$, $`L\in[1,2]`$, $`\tau>0`$, $`\phi\in\mathbb R`$. Let $`P_n`$ be the sum of $`n`$ waves on $`(k\tau,k\tau+L)`$, $`0\le k<n`$, with amplitude $`b/n`$ and quaternion $`e^{\mathbf i k\phi}q/n`$. Put
```math
\sigma_E=|q|^2\!\!\sum_{u\in\mathbb R:\ u\tau+\phi\in 2\pi\mathbb Z}\!\! m(|u|)\,\mathrm{sinc}^2(uL/2),\qquad
\sigma_\zeta=\!\!\sum_{\gamma>0:\ \gamma\tau\in2\pi\mathbb Z}\!\! m_\zeta(\gamma)\,\mathrm{sinc}^2(\gamma L/2).
```
Then $`\sigma_E-3b^2\sigma_\zeta\le\liminf E(P_n,t_0)\le\limsup E(P_n,t_0)\le\sigma_E+b^2\sigma_\zeta`$.

For all but countably many $`\tau`$, $`\sigma_\zeta=0`$ and the limit is $`\sigma_E`$. Letting $`\tau\to0`$ with $`\phi=-u_0\tau`$ isolates $`m(u_0)`$.

*Proof sketch.*
- **Upper bound.** Use RH (11.4) with $`P=0`$, the four-translate average, and identity (12.1). The mesh bound at lines 47097–47100 gives interval costs $`\ll b^2/(n\tau h)\to0`$.
- **Spectral form.** $`K_E[f,f]=r(\int f)^2+2c\|f\|_2^2+2\sum_{u>0}m(u)|\hat f(u)|^2-\int\frac{k_f(0)-k_f(x)}{e^{|x|}-1}dx`$. Every term except the resonant zero terms tends to 0, by the Fejér factor $`|\sin(n\theta/2)/(n\sin(\theta/2))|`$.
- **Lower bound.** Follow lines 47401–47435 with $`Q_n`$ equal to $`P_n`$ translated by $`M_n\tau`$ with $`q\to-q`$. Choose $`M_n\ge4n+4`$ and $`M_n\phi\to0\bmod 2\pi`$. The omitted cross terms have $`j\ge3`$ and vanish in the limit. ∎

One point for whoever runs this approach: the positive scalar part does not alternate, so zeta zeros with $`\gamma\tau\in2\pi\mathbb Z`$ alias into the energy. $`\tau`$ must avoid them.

## 2. The arithmetic side

- **Euler characteristic.** $`\chi_{ar}(E)=\Omega_E\prod_\ell c_\ell\cdot\mathrm{Reg}_E\cdot h/d^2`$. The $`p`$-adic integral complex is the Kummer Selmer complex, OCT `03-models.tex` (models:selmer-complex), lines 31–34.
- **Its cohomology.** Torsion lengths $`\tau_g,s,\tau_g`$ in degrees 1, 2, 3, with dual free parts (models:kummer-volume-formula, lines 511–536). Local volumes are $`c_\ell L_\ell(E,1)^{-1}`$ (models:haar-identities, lines 484–494). The lemma is stated for rank one over $`K`$; reading its proof as rank-independent is mine, as in [`selmer.md`](../notes/selmer.md) §3.
- **Adelic form (Bloch's construction, recalled from memory, no local source).** Let $`X`$ be the extension of $`E`$ by $`\mathbb G_m^r`$ classified by a basis of $`E(\mathbb Q)/\mathrm{tors}`$. Then $`X(\mathbb Q)`$ is discrete and cocompact in $`X(\mathbb A)`$. With convergence factors $`L_p(E,1)\zeta_p(1)^r`$ and $`\rho=C_E`$, $`\tau(X)=\Omega_E\prod c_\ell\,\mathrm{Reg}_E/(d\,C_E)`$. So BSD ⟺ $`\tau(X)=d/h`$.
- **Naive measure.** By [`twists.md`](../notes/twists.md) §2 and Mertens, the naive product measure with primes in increasing order (smoothed) is $`\sqrt2`$ times Tamagawa. So BSD ⟺ covolume $`=\sqrt2\,d/h`$. This is [`volume.md`](../notes/volume.md) eq. (2) in other words.

## 3. Obstructions

1. **Closed loop.** Every energy limit forced by the sandwich is a limit of $`S(P_n)`$ in (12.1), a functional of the local factors only. So Proposition R followed by Theorem A outputs $`C_E`$ for any order-1 function with this functional equation. "Determinant = $`\chi_{ar}`$" is BSD verbatim.

2. **The slack sits at the determinant's order.** Theorem B needs $`\mathcal S_E(a)-r=2c/a+O(a^{-2})`$ integrated against $`da/a`$ over all $`a\ge\log 2`$.
   - RH (11.2) gives $`0\le E-r\le 64C_E/a`$ for $`a\ge1`$, with unspecified $`C_E`$ and nothing below $`a=1`$.
   - So single-wave energies constrain $`\log C_E`$ by an unknown $`O(1)`$.
   - The cause is structural: (9.42)/(9.43) are inequalities (RH lines 1145–1147; "the inclusion can be strict", line 45518).

3. **Trace, not determinant.** RK uses $`E(\mathbb Q)`$ only through an orthonormal real basis approximated by division points (lines 779–802; eq. (u:model:gram), lines 3394–3413), contributing $`\sum\|te_i\|^2=mt^2`$.
   - This is invariant under commensurable change of lattice.
   - A real quadratic space has only its dimension; over ℚ the one further invariant is the discriminant in $`\mathbb R_{>0}/\mathbb Q^{\times2}`$.
   - So that argument cannot contain $`\mathrm{Reg}_E`$, $`d`$ or $`h`$. RK line 269 says the coefficient is not determined.

4. **ℚ-linearity.** The December categories are ℚ-linear with real ranks (RH lines 33170–33191), so any object of finite exponent is zero. Bounded exponents have limiting depth 0 (lines 32380–32383). Ш, torsion and component groups can enter only extensively, for example through $`E^K`$, where $`\chi_{ar}(E^K)=\chi_{ar}(E)^K`$ and $`L(E^K,s)=L(E,s)^K`$. This is a constraint, not a no-go.

5. **Function-field calibration.** There the same comparison is the Artin–Tate–Milne theorem (statement at lines 272–283 of [tate-div / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex)). Its classical proof uses a unimodular ℓ-adic lattice with Frobenius, not intersection numbers on $`B\times B`$. The formal route (isogeny, products, restriction of scalars) is blocked by [`descent.md`](../notes/descent.md) §6.

## 4. Residual gap

The gap is $`C_E=\chi_{ar}(E)`$ for $`r\ge2`$. It splits into two parts.

- **G1, square class.** $`C_E/(\Omega_E\prod c_\ell\,\mathrm{Reg}_E)\in(\mathbb Q^\times)^2`$. This is free of Ш and torsion, since $`h`$ is a square, and invariant under commensurable lattices. It is the most that the division-point channel of obstruction 3 could reach, and it is open.
- **G2, valuations.** $`v_p(M_E)=v_p(h)`$ for each $`p`$. The arithmetic valuation is isolated conditionally in [`selmer.md`](../notes/selmer.md) (*) and (**). The complex-to-$`p`$-adic comparison is missing.

What a December-style proof would need:
- equality in (9.43) and (10.15) with the defect computed;
- a determinant-type test, counting integral translations, in place of the quadratic energy;
- an extensive realization on $`E^K`$.
