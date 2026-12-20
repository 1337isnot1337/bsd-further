# Two variables for the Mazur–Tate element

> Early calculation, unreviewed. The calculation with the real augmentation ideal only concerns its associated graded ring. More information can survive in simultaneous integral lifts. See [the finite comparisons](../notes/finite-tests.md) and [the real limit](../notes/fricke.md).

## Setup

- f = Σ aₙqⁿ is the newform of E, level N, root number w, and c_r = L^(r)(E,1)/r!.
- For x ∈ Q, D_x(s) = Σ aₙ e(nx) n^(−s) is entire, and D_x(1) = −2πi∫_x^{i∞} f is the modular symbol λ(x).
- For (M,N)=1 and G_M = (Z/M)^×, define Θ_M(s) = Σ_{a∈G_M} D_{a/M}(s)·[a] ∈ C[G_M].
- Θ_M(1) is the Mazur–Tate element. Its s-jets at s=1 are the logarithmic jets; its I-adic jets (I the augmentation ideal) are the tame leading terms.

## A. Two-variable Mazur–Tate element

1. **Interpolation.** For primitive χ mod M, χ(Θ_M(s)) = τ(χ)·L(f,χ̄,s).
2. **Norm relation.** For a prime p ∤ NM, the projection G_{Mp} → G_M sends Θ_{Mp}(s) to p^(1−s)·(a_p − Y_p − Y_p⁻¹)·Θ_M(s), where Y_p = p^(s−1)[p].
3. **Functional equation.** Put Ξ_M(s) = (M√N/2π)^s Γ(s) Θ_M(s) and J = w·[−N]⁻¹·ι, with ι the inversion [a] ↦ [a⁻¹]. Then J² = 1 and Ξ_M(s) = J Ξ_M(2−s).
4. **Jets.** Ξ_M^(k)(1) lies in the (−1)^k-eigenspace of J. For k=1: Θ′_M(1) + JΘ′_M(1) = −2(log(M√N/2π) − γ)·Θ_M(1).

**Proof.**

- (1) is the Gauss sum identity Σ_a χ(a)e(na/M) = χ̄(n)τ(χ).
- (2) Summing e(nb/Mp) over lifts b of a gives p·1_{p|n}·e((n/p)a/M). With a_{pm} = a_p a_m − p·a_{m/p} this yields p^(1−s)a_p D_{a/M} − p^(2−2s) D_{pa/M}. Removing the one lift divisible by p subtracts D_{p⁻¹a/M}. With the basis [a] in the definition of Θ, the two subtractions therefore multiply Θ by p^(2−2s)[p]⁻¹ and [p] respectively. This gives the displayed orientation.
- (3) Take γ = [[P,q],[Na,M]] ∈ Γ₀(N), so PM − qNa = 1 and q ≡ −(Na)⁻¹ mod M. Let B = γ∘W_N. Then B(a/M + it) = q/M + i/(NM²t). With f(−1/Nz) = −wNz²f(z), this gives f(q/M + i/(NM²t)) = w·NM²t²·f(a/M + it). The Mellin transform in y = tM√N gives Λ_a(s) = wΛ_{a*}(2−s) with a* = −(Na)⁻¹, and [a*] = [−N]⁻¹[a]⁻¹.
- (4) Differentiate (3) at s=1, using (log of the gamma factor)′(1) = log(M√N/2π) − γ. ∎

Two consequences:

- The Euler factor depends only on Y_p, the image of Frobenius at p in R_{>0} × G_M. So the real and tame directions are two coordinates of one idelic object.
- The formula determines the J-symmetric part of the first derivative. It supplies no integral structure for the antisymmetric part.

## B. What the real associated graded ring sees

Let A = R[G][[u]] with u = s−1, and 𝔪 = (u, I_R). Then 𝔪^r = u^r·A + I_R[[u]], and 𝔪^r/𝔪^(r+1) ≅ R through the augmentation of the u^r-coefficient.

**Proof.** I_R = (1−e)R[G] for the trivial idempotent e, so I_R² = I_R. Every term u^i I_R^j with j ≥ 1 lies in I_R[[u]]. ∎

For Θ_p(s), the joint leading term is therefore (a_p−2)·c_r and nothing else. Integrally, I^k/I^(k+1) is finite, so it dies after tensoring with R. Thus this real associated graded ring retains only the augmented coefficient. The calculation places no restriction on other constructions with integral lifts.

## C. Proposed reconstruction of fixed global symbols

For r ≥ 1, let Γ ⊂ Q^×_{>0} be free of rank k, and I_p the augmentation ideal of Z[F_p^×]. Then Sym^r(Γ) → ∏_p I_p^r/I_p^(r+1) (over primes outside the support of Γ) is injective. If ξ has coefficients bounded by B, finitely many explicit Frobenius classes determine it.

**Proof.**

- Take a prime ℓ > r not dividing the index of Γ in its saturation, with ℓⁿ > 2B. Let L = Q(ζ_{ℓⁿ}, Γ^(1/ℓⁿ)).
- Since ℓ is odd, Γ/Γ^(ℓⁿ) injects into K^×/K^(×ℓⁿ) for K = Q(ζ_{ℓⁿ}), so Gal(L/K) ≅ (Z/ℓⁿ)^k.
- By Chebotarev, every t ∈ (Z/ℓⁿ)^k occurs as a Frobenius. At such p ≡ 1 mod ℓⁿ, the discrete logs satisfy ind(γ_i) ≡ u⁻¹t_i mod ℓⁿ for a unit u.
- I_p^r/I_p^(r+1) ≅ Z/(p−1), and ξ maps to q(ind γ₁,…,ind γ_k) for its degree-r form q. So q(t) ≡ 0 mod ℓⁿ on {0,…,r}^k.
- The Vandermonde determinant is a unit because ℓ > r, so all coefficients vanish mod ℓⁿ, hence vanish. ∎

Effectivity: the primes are bounded by (log disc L)² under GRH for ζ_L, an additional hypothesis. Unconditionally the bound is a power of disc L.

## Limits of the argument

Reconstruction is not the bottleneck. c_r is already an exact function of finitely many modular symbols: a_pλ(x) = λ(px) + Σ_{j mod p} λ((x+j)/p), then the rapidly convergent series. That route passes through the aₙ and discards the group-ring structure.

The real obstruction is the shape of the heights. As I recall it (normalizations not rechecked against Mazur–Tate or Mazur–Stein–Tate), each height is ℓ_v(σ_v(P)/d(P)):

- d(P) is the global denominator.
- σ_v is a local function at the place v itself: the Néron function at ∞, the p-adic sigma function at p, and a tame sigma on the kernel of reduction at a tame modulus p.

The reconstruction in C requires one fixed tensor. Applying it to local factors that vary with p would need an additional compatibility theorem.

## Higher trace formula route

One algebraic fact: if ⟨,⟩ = Σ_v ⟨,⟩_v on disjoint representatives, the rank 2 regulator is Σ_{v,v′} [⟨P,P⟩_v⟨Q,Q⟩_{v′} − ⟨P,Q⟩_v⟨P,Q⟩_{v′}]. A second derivative of a product of local factors has the same bi-local shape by Leibniz. A rank 2 Gross–Zagier formula would have to match the (v,v′) terms, including mixed (∞,p) ones.

I could not execute it, for two reasons:

- **No cycles.** For a rank 2 curve with w=+1 and K satisfying the Heegner hypothesis, ord L(E/K,s) ≥ 3. So L′(E/K,1)=0 and Gross–Zagier makes every Heegner point torsion.
- **No moduli space.** I know of no two-leg analogue over Z of the shtuka spaces used in the function-field case.

## Missing statement

Put ρ_∞ = c_r/(Ω·Reg).

- **(M1)** ρ_∞ ∈ Q.
- **(M2)** ord_p(ρ_∞) = ord_p(#Sha·∏c_ℓ/#tors²) for every p.

Given positivity and finite Sha, (M1) and (M2) together are equivalent to the required equality by unique factorization.

## Circularity audit

- The formal arguments in A, B and C do not use a BSD formula.
- Weak BSD and finite Sha are used only to make ρ_∞ and the algebraic side well defined.
- Elliptic RH is used nowhere.
- Rank 0 BSD touches the construction only through the quadratic-character components χ(Θ_M(1)) = τ(χ)L(E^χ,1), a 2-adic sliver of the tame leading term.
- No identity here links c_r(E) to L-values of rank ≤ 1 curves.
