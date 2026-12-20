# A difference quotient for Heegner points

> Early calculation, unreviewed. Orthogonality here concerns specified character projections. It gives no general obstruction to an identity using other cycles or lifts. Compare [the lift calculation](../notes/heegner.md).

## Setup and inputs

- E/Q has conductor N and rank E(Q) ≥ 2.
- K is imaginary quadratic with discriminant D < −4, and every prime dividing N splits in K.
- K_c is the ring class field, 𝒢_c = Gal(K_c/K), h = [K_1:K], y_c ∈ E(K_c) are Heegner points, and y_K = Tr_{K_1/K} y_1.
- ⟨,⟩ is the Néron–Tate pairing, extended Hermitian-linearly to E(K_c)⊗C. It is Galois-invariant.
- For Ψ ∈ 𝒢_c^∧, e_Ψ = |𝒢_c|⁻¹ Σ Ψ⁻¹(g) g and P_Ψ = |𝒢_c| e_Ψ y_c. The e_Ψ are self-adjoint orthogonal idempotents, so ⟨P_Ψ, P_Ψ′⟩ = 0 for Ψ ≠ Ψ′.

Theorems used:

- **(N) Norm relation:** for ℓ inert, ℓ ∤ cND, Tr_{K_{cℓ}/K_c} y_{cℓ} = a_ℓ y_c.
- **(K) Kolyvagin:** if y_K is non-torsion, then rank E(K) = 1.
- **(GZZ) Gross–Zagier–Zhang:** for Ψ primitive of conductor c with (c, ND) = 1, L′(E/K,Ψ,1) = C_c·ĥ(P_Ψ), where C_c > 0 depends only on (E, K, c). I use only positivity and independence of Ψ; I have not re-derived the constant.

None of the supplied conjectural inputs is used in §§1–5, so there is no circularity.

## 1. Discrete conductors

**Proposition 1.** The group of all Hecke characters of K trivial on A_Q^× is discrete.

*Proof.* A_K^× = A_K^1 × R_{>0}, and R_{>0} lies in the image of A_Q^×. So A_K^×/K^×A_Q^× is a quotient of the compact group A_K^1/K^×, and the dual of a compact group is discrete. ∎

So no continuous path of self-dual twists passes through χ = 1. The only continuous deformation is |·|^s, which Heegner points do not see. "χ → 1" can only mean something algebraic, as in §3.

## 2. Rank barrier

**Proposition 2.** For every squarefree product n of inert primes not dividing ND, Tr_{K_n/K} y_n = (Π_{ℓ|n} a_ℓ)·y_K is torsion. Hence ⟨g·y_n, Q⟩ = 0 for all g ∈ 𝒢_n and Q ∈ E(K).

*Proof.* By (K), rank E(K) ≥ 2 forces y_K to be torsion. (N) gives the trace formula. Then ⟨y_n, Q⟩ = |𝒢_n|⁻¹⟨Tr y_n, Q⟩ = 0. ∎

Consequences:

- The closure of the real Heegner module in the height norm is orthogonal to E(K)⊗R. No limit of Heegner vectors converges to a nonzero rational point.
- Any first-derivative height formula for an L-function with L(E,s) as a factor returns zero, since that factor vanishes to order ≥ 2.
- Genus (biquadratic) test vectors fall under this. For E^d over K with genus character χ_{d,d′}, the L-function is L(E,s)·L(E^{dd′},s) = L(E/K,s). By the Yuan–Zhang–Zhang formula every test vector then gives a torsion point.
- A factorization that retains E also retains the factor L(E,s).

## 3. Taylor expansion at the trivial character

Fix ℓ inert, ℓ ∤ ND. Then G_ℓ = Gal(K_ℓ/K_1) = ⟨σ⟩ is cyclic of order ℓ+1. Put D^{(k)} = Σ_{i=0}^{ℓ} C(i,k) σ^i, so D^{(0)} = Tr_ℓ and D^{(1)} = D_ℓ is Kolyvagin's operator.

**Proposition 3.** For χ ∈ G_ℓ^∧ and ζ = χ(σ)⁻¹, exactly in Z[ζ][G_ℓ]:

Σ_i χ⁻¹(σ^i) σ^i = Σ_{k=0}^{ℓ} (ζ−1)^k D^{(k)}.

*Proof.* ζ^i = Σ_k C(i,k)(ζ−1)^k. ∎

So the Kolyvagin derivative is literally the first Taylor coefficient of χ ↦ P_χ at χ = 1. The parameter ζ−1 is small only at primes above p | ℓ+1. In the archimedean metric all terms are of comparable size, so this is a finite identity and not an asymptotic expansion.

## 4. Difference-quotient theorem

Let Z_ℓ := D_ℓ y_ℓ − (ℓ a_ℓ/2)·y_1 ∈ E(K_ℓ)⊗Q.

**Theorem 4.**

- (a) Z_ℓ = h⁻¹ Σ_{Ψ primitive mod ℓ} P_Ψ/(Ψ(σ)−1).
- (b) ĥ(Z_ℓ) = h⁻² Σ_Ψ ĥ(P_Ψ)/|Ψ(σ)−1|² = (h² C_ℓ)⁻¹ Σ_Ψ L′(E/K,Ψ,1)/|Ψ(σ)−1|², summed over primitive Ψ mod ℓ.
- (c) Z_ℓ ⊥ E(K_1)⊗R, and Z_ℓ ⊥ Z_ℓ′ for ℓ ≠ ℓ′.

*Proof.* For ω ≠ 1 with ω^n = 1, multiplying S = Σ_{i=0}^{n−1} i ω^i by ω−1 gives (n−1) − Σ_{j=1}^{n−1} ω^j = n, so S = n/(ω−1). For ω = 1, S = n(n−1)/2.

Take n = ℓ+1. Since σ e_Ψ = Ψ(σ) e_Ψ, D_ℓ e_Ψ = S(Ψ(σ)) e_Ψ. The Ψ trivial on G_ℓ sum to (ℓ/2)·Tr_ℓ y_ℓ = (ℓ a_ℓ/2) y_1 by (N). The others give (a), using e_Ψ y_ℓ = P_Ψ/(hn). Orthogonality of the e_Ψ and (GZZ) give (b).

For (c): Z_ℓ has zero G_ℓ-trace, while E(K_1) and Z_ℓ′ are G_ℓ-invariant inside E(K_{ℓℓ′}). Averaging over G_ℓ gives ⟨Z_ℓ, x⟩ = n⁻¹⟨Tr Z_ℓ, x⟩ = 0. ∎

The same computation for n = ℓ_1⋯ℓ_k gives ĥ(D_n y_n) = h⁻² Σ_Ψ W(Ψ) ĥ(P_Ψ). The weight W(Ψ) has a factor |Ψ(σ_i)−1|⁻² at each ℓ_i dividing the conductor of Ψ and (ℓ_i/2)² at the others. For imprimitive Ψ of conductor m, P_Ψ(y_n) = (Π_{ℓ | n/m} a_ℓ)·P_Ψ(y_m).

What this says about the proposed limit:

- **It is not zero.** ĥ(Z_ℓ) > 0 exactly when some primitive Ψ mod ℓ has L′(E/K,Ψ,1) ≠ 0.
- **It is not the regulator.** By (c), the Gram matrix of Z_{ℓ_1}, Z_{ℓ_2} is diagonal, and both vectors are orthogonal to E(K). It contains no off-diagonal pairing of two independent rational points.
- **It is not canonical as a real number.** Replacing σ by σ^a permutes the weights and changes ĥ(Z_ℓ). Only the class mod M is canonical up to a unit.

## 5. The link to E(Q) is only a congruence

Let M be odd with M | ℓ+1 and M | a_ℓ, and assume E(K_ℓ)[M] = 0. Let P(ℓ) = Σ_{s∈S} s·D_ℓ y_ℓ, with S coset representatives of G_ℓ in 𝒢_ℓ. Its class is 𝒢_ℓ-invariant mod M and gives Kolyvagin's c(ℓ) ∈ H¹(K, E[M]). When E has root number +1, this class lies in the E(Q)-eigenspace.

**Proposition 5.** Tr_{K_ℓ/K} P(ℓ) = (ℓ(ℓ+1)/2)·a_ℓ·y_K is torsion, so P(ℓ) ⊥ E(K). If c(ℓ) is the image of Q ∈ E(K), so that P(ℓ) = Q + M·R with R ∈ E(K_ℓ), then

M²·ĥ(R) = ĥ(P(ℓ)) + ĥ(Q).

*Proof.* Tr_{G_ℓ} D_ℓ = (ℓ(ℓ+1)/2)·Tr_ℓ, then apply (N), Proposition 2 and Pythagoras. ∎

Q is defined only modulo M·E(K), and replacing Q by Q + M·Q″ replaces R by R − Q″. The identity therefore puts no constraint on ĥ(Q). The map E(K) → E(K)/M forgets Néron–Tate heights.

In lattice terms, Kolyvagin classes describe the glue group between E(K) and its orthogonal complement in E(K_ℓ). The resulting formal regulator relation leaves the original comparison open.

## 6. Where the gap is

The missing statement is an archimedean second-derivative formula: an identity L″(E,1) = c·det(⟨Q_i, Q_j⟩) for constructed Q_1, Q_2 ∈ E(Q) of controlled index. Even rationality of L″(E,1)/(Ω·Reg) is not reached. Specifically:

- **What the stated inputs give.** Using weak BSD and rank-one BSD for a twist E^K with ord L(E^K,s) = 1, BSD for E is equivalent to the leading-term formula for L‴(E/K,1). That reduction is formal and stops there.
- **What Heegner points give.** The projected components under consideration are orthogonal to E(K) (§2, §4). The derivative at χ = 1 exists only mod M (§1, §3, §5). It can constrain the structure of Selmer and Sha, and even that needs non-vanishing of the Kolyvagin system, which is known only under hypotheses. It never touches L″(E,1) or the real regulator.
- **Why rank one is different.** There the trivial-character object y_K is itself a global point with an archimedean formula. In rank two that object is torsion.
- **The positive-characteristic input does not transfer.** There q^{−s} is a continuous character variable and higher derivatives come from shtukas with several legs. Proposition 1 shows there is no continuous anticyclotomic family over Q.
- **p-adic versions** (Λ-adic or derived heights, from memory and not used above) would yield p-adic or finite-group-valued regulators, not the Néron–Tate one.

## Caveats

- Statement (b) holds for any normalization of ĥ, provided C_ℓ is taken in the same one.
- Proposition 2 is proved here only for squarefree inert conductors. The general case needs the split and non-squarefree norm relations.
- I do not know whether Theorem 4 is in the literature. It is elementary, and I checked it line by line.
