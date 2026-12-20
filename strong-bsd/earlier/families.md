# The theta series in the twist calculation

> Early calculation, unreviewed. The reproducing identity reformulates the gap. See [the later twist calculation](../notes/twists.md).

## Setting

E/ℚ has even rank r ≥ 2, conductor N; b, C, d_E, R_E, h_E, H(t), Φ, φ are as in [`twists.md`](../notes/twists.md). Let 𝔉 be the positive squarefree n ≡ 1 mod 24N, 𝔉(t) those with n ≡ 1 mod H(t), and

W(n) := √n·U₀(n) = 1[rank E⁽ⁿ⁾ = 0] · h_n · ∏_{p|n} #E(𝔽_p)[2] / d_n².

## What I re-checked in twists.md

- **Local factor.** The mean of χ_n(k²) over squarefree n gives 1 + (p/(p+1))·Σ_{j≥1} λ(p^{2j})p^{-j} at p ∤ H; multiplying by (1 − p⁻²) gives D_p(0). This matches the source's H_p(z) − p⁻² (lines 213–258 of [Goldfelds / build/sections/01-nonvanishing.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/01-nonvanishing.tex)).
- **Factor 2.** The 2X/H in (2) is 1 + root number.
- **√2.** It comes from prime squares in (e^{t/2}, e^t]; the Mertens case (ζ: r = −1, C = 1) reproduces log t + γ in (4).
- **Not re-derived:** the nonzero-frequency bounds and the H-uniformity argument in §1 of twists.md. The source lemma is stated for fixed H only.

## Theorem A: the weights are squared theta coefficients, and E sits at a zero

The supplied Goldfeld paper already contains the needed statement: Proposition "Even coefficients", lines 52–94 of [Goldfelds / build/sections/05-coefficients.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/05-coefficients.tex). Apply it to the filter σ = +1 with trivial unit squareclasses at S ⊇ {p | 6N}; this filter contains 𝔉 and the index 1, and it is nonempty by (2) of twists.md.

It gives a holomorphic weight-3/2 cusp form g = Σ a(n)qⁿ with level supported on S such that:

1. For all n ∈ 𝔉, W(n) = κ·|a(n)|², with κ = W(n₀)/|a(n₀)|² for any n₀ ∈ 𝔉 with a(n₀) ≠ 0. This is eq. (cs:even-square-ratio), lines 205–210, with 𝓛(h) = √|h|·L(E⁽ʰ⁾,1)/Ω^{sgn h} (eq:h:algebraic-value, `…/sections/01-preliminaries.tex` lines 150–152) and L(E⁽ⁿ⁾,1) = b·U₀(n) from §1 of twists.md.
2. a(1) = 0, since a(D) ≠ 0 iff L(E⁽ʰ⁾,1) ≠ 0 (line 84). By the Hecke recurrence (cs:hecke-recurrence), lines 64–68, a(m²) = 0 for every m prime to S.

So the base curve is the index-1 coefficient of the generating series of signed square roots of the twist weights, and that coefficient vanishes.

**Forced local conditions.**
- At p | 6N and at p ≤ e^t, n is a local square, so E⁽ⁿ⁾ ≅ E over ℚ_p. This is the only way L_p(E,1) enters.
- At p | n the reduction is I₀*, with c_p = #E(𝔽_p)[2]. The spherical factor is one (source lines 213–217), so the whole Tamagawa product sits inside |a(n)|².
- At ∞, n > 0 gives Ω(E⁽ⁿ⁾) = Ω_E/√n and the period Ω⁺.

**Odd rank.** The §5 family of twists.md (D = −n < 0) is the filter σ = −1. It uses the packet of E itself and the period Ω⁻, hence ρ_E. It has no base index: the "limit" has E's finite places and E⁽⁻¹⁾'s real place, which is not a curve over ℚ.

**Small simplification.** For T large, d_n = #E(ℚ)[2] for every n ∈ 𝔉(T), because torsion grows in only finitely many quadratic fields. This is a standard external fact, not in the repo.

## Theorem B: reproducing identity and an order-r coefficient

Take ∫Φ = 1 and define

𝔪(t) := lim_{X→∞} (H(t)/X) · Σ_{n∈𝔉(t)} Φ(n/X)·|a(n)|²/√n.

1. **Exact value.** 𝔪(t) = (2/(κb)) · ∏_{p|H(t)} L_p(E,1) · ∏_{p∤H(t)} D_p(0). This follows from (2) of twists.md and Theorem A. Since κb = √n₀·L(E⁽ⁿ⁰⁾,1)/|a(n₀)|², it is an identity about g and L-functions with no arithmetic input.
2. **Smoothed asymptotic.** ∫φ(v)·log 𝔪(Tv) dv = log(√2·C/(κb)) − r·∫φ(v)(log(Tv) + γ) dv + O(T^{-A}), from (3) and (4) of twists.md. So the rank is the decay exponent of the mass of |g|² on indices tending to 1 adelically.
3. **Rank-0 base.** The same formula gives 𝔪(t) → √2·|a(1)|²: the mean over neighbours is √2 times the centre value. This is a purely modular statement and can be tested numerically (for example on Tunnell's form for y² = x³ − x).
4. **Equivalence.** Strong BSD for E holds if and only if

   R_E·h_E/d_E² = W(n₀) · lim_t (e^γ t)^r · 𝔪(t) / (√2·|a(n₀)|²)   (φ-smoothed).

   Both sides are arithmetic. This is an "order-r Waldspurger formula at a vanishing coefficient". It is equivalent to (1) of twists.md and to (2) of [`volume.md`](../notes/volume.md).

## Obstructions

- **O1: the theta evaluation is not independent.** By B.1, any automorphic computation of 𝔪(t) returns M_H(0). The only arithmetic input is the rank-0 dictionary W = κ|a|², and that is already spent. E(ℚ) and Sha(E) appear nowhere on the modular side.
- **O2: finite duality cannot fix h_E.** Replace (Sha(E), J_S(E)) by (Sha(E)⊕F, J_S(E)⊕F) for any finite odd-order F with a perfect alternating form. Then (1) of volume.md, the Kummer sequences, the Greenberg–Wiles ratios, and the 2-Selmer statements of [`truncation.md`](../notes/truncation.md) and volume.md all still hold, and every twist weight is unchanged. The cross-field intersections are 2-torsion ("Odd-primary classes" in truncation.md), so nothing detects F.
- **O3: quadratic characters carry one layer mod 2.** In ℤ[(ℤ/2)^k] one has 2·I^j ⊂ I^{j+1} and χ(I^j) ⊂ 2^j·ℤ. Even granting a Mazur–Tate-type refinement (unproved), quadratic twists would only give W(n)/2^r mod 2. This matches the 2^{r+s} divisibility in volume.md §1 and the truncation loss.
- **O4: the torsor series is formal.** For squarefree m, let A(m) be the number of characters of ∏_{p|m} E(𝔽_p), nontrivial at each p, that vanish on E(ℚ). Then h_E·Σ_m A(m)m^{-s} counts tame torsors by conductor, and A(m) = lim_{x→∞} Θ(x)⁻¹ · Σ_{P∈E(ℚ)} e^{-πĥ(P)/x} · ∏_{p|m} (N_p·1[P ≡ O mod p] − 1). For r > 0 the P = O term, the only one containing 1/L(E,s), drops out in the limit. What remains is index statistics of E(ℚ) → ∏E(𝔽_p), which is tied to h_E only through the same duality as O2.

## Residual gap

The missing statement is B.4. In rank two it reads: with a(1) = 0, 𝔪(t) ~ √2·R_E·h_E / (κ·d_E²·e^{2γ}·t²).

Still unproved:
- B.4 itself, for any curve of rank ≥ 2.
- Rationality of C·d_E²/(b·R_E).
- The H-uniformity of the first moment beyond the argument in twists.md.

Nothing in the cited papers compares a regularized coefficient at a zero of g with an archimedean regulator. That comparison has to come from E itself (an Euler-system or cohomological input), not from the twist family.
