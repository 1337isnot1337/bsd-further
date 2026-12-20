# Transformation laws for extension periods

> Early calculation, unreviewed. The proposed rigidity argument tests the symmetries specified here. The additional symmetry required for a leading-term formula is unresolved. See [the period comparison](../notes/periods.md).

## 1. Ω·Reg as one determinant of 1-motive periods

**Setup.**
- ω is the minimal Néron differential, with period lattice Zω₁+Zω₂ and ω₁ > 0 the real period of E⁰(R). So Ω_E = c_∞·ω₁, where c_∞ = #π₀(E(R)).
- σ and ζ are the Weierstrass functions, η₁ = 2ζ(ω₁/2), and κ = η₁/ω₁.
- Λ₀ ⊂ E(Q) is a free subgroup of rank r whose points lie in E⁰(R) and in the identity component of the Néron model at every p. Its index in E(Q)/tors is m, so Reg(Λ₀) = m²·Reg_E.
- P₁..P_r is a basis of Λ₀ with real elliptic logarithms u_i, and ζ_i = ζ(u_i).
- x(P) = a/d_P² on the minimal model, and q_ij = d_{P_i+P_j}/(d_{P_i}d_{P_j}) ∈ Q_{>0}.

**Proposition 1 (heights).** h_ij := ⟨P_i,P_j⟩ = −log|σ(u_i+u_j)/(σ(u_i)σ(u_j))| + κ·u_iu_j + log q_ij.

*Proof.* Sum Néron's local heights applied to λ_v(P+Q) − λ_v(P) − λ_v(Q).
- At p, points of the identity component have λ_p = ½·max(0, −ord_p x)·log p plus a discriminant term.
- At ∞, λ(z) = −log|e^{−zη(z)/2}σ(z)Δ^{1/12}|, and η(u) = κu for real u.
- The discriminant terms cancel by the product formula. ∎

The local normalisations are quoted from memory (Silverman, *Advanced Topics*, Ch. VI). Signs do not affect what follows.

**Proposition 2 (Deligne determinant).** Put Λ_ij = log|σ(u_i+u_j)/(σ(u_i)σ(u_j))| − u_iζ_j − log q_ij and b_j = η₁u_j − ζ_jω₁. Let D be the determinant of the (r+1)×(r+1) matrix with blocks [Λ, u; bᵀ, ω₁]. Then D = (−1)^r·ω₁·det(h), so Ω_E·Reg_E = ±(c_∞/m²)·D.

*Proof.*
1. The Schur expansion gives D = ω₁·det Λ − bᵀ·adj(Λ)·u.
2. Put B = Λ + uζᵀ. The matrix determinant lemma gives det B = det Λ + ζᵀadj(Λ)u and adj(B)u = adj(Λ)u.
3. Hence D = ω₁·det B − η₁·uᵀadj(B)u = ω₁·det(B − κuuᵀ).
4. By Proposition 1, B − κuuᵀ = −h. ∎

**Interpretation.** Let M = [Λ₀ → G] be the 1-motive with G the extension of E by G_m^r classified by the same points, with everywhere-integral lifts.
- The entries of D are integrals of ω and of the third-kind forms d log(σ(z+u_j)/(σ(z)σ(u_j))·e^{−ζ_j z}) over the F_∞-invariant chains: the real cycle and the real paths O→P_i.
- So D is Deligne's period c⁺ of M, the pairing of T_B(M)⁺ with the (r+1)-dimensional Hodge step.
- This is Scholl's reformulation of BSD mod Q* as Deligne's conjecture for a critical mixed motive (recalled from memory), here checked by direct computation.

**Consequences.**
- Ω·Reg is an honest polynomial in periods.
- The non-period κ cancels only because the correction κuuᵀ has rank one.
- Reg alone, or Ω²·Reg, does not have this property.

## 2. The group

**Proposition 3.** Let T = T_B(M)⊗Q, with graded pieces V^∨(1), H = H₁(E), V, where V = Λ₀⊗Q. After replacing Λ₀ by 2Λ₀, MT(M) = MT(E) ⋉ U, where Lie U = (V^∨⊗H) ⊕ Sym²V^∨(1). The bracket is [α,α′]_ij = ⟨α_i,α′_j⟩ + ⟨α_j,α′_i⟩, and dim U = 2r + r(r+1)/2.

*Proof.*
- **Upper bound.** The integral lifts are symmetric up to sign, because the symmetry of the Poincaré biextension extends over the Néron model. This gives a symmetric isomorphism M ≅ M^∨, hence an alternating form T⊗T → Q(1). So MT(M) lies in the stabiliser in GSp(T) of the isotropic subspace W₋₂, acting trivially on V, and the unipotent radical of that stabiliser is the U above.
- **Weight −1.** The P_i are independent over End(E_Q̄). In the CM case, apply complex conjugation to a relation and add and subtract. So Gr₋₁ Lie U = V^∨⊗H.
- **Weight −2.** The brackets of the weight −1 part span Sym²V^∨(1). ∎

## 3. Transformation law, insufficiency, rigidity

Assume E has no CM. P is the period torsor of M, with G_B acting on the left and G_dR on the right. Z is the centraliser of F_∞ in G_B, and Q_F is the stabiliser of the Hodge filtration in G_dR.

**Theorem 4.**
1. **No absolute tensor.** U₋₂ = Sym²V^∨(1) acts on the function h by translation, h ↦ h + s. So the translates of D span a space containing all minors of h, and D is not a semi-invariant of G. No rank-one object of ⟨M⟩^⊗ has period Ω·Reg.
2. **Deligne law.** D is semi-invariant under Z×Q_F.
3. **Insufficiency.** The generic double cosets Z\G/Q_F form P(Sym²V^∨), with coordinate [h]. So the rational functions on P with the same two-sided law as D are exactly D·F(h)/det(h), with F homogeneous of degree r. For r ≥ 2 this family has transcendence degree r(r+1)/2 − 1 ≥ 2. For example, ω₁·h₁₁⋯h_rr has the same law as Ω·Reg.
4. **Rigidity.** Among these, the ones whose expression in h is SL(V)-invariant, meaning independent of the basis of Λ₀, are exactly Q·D.

*Proof.*
- **(1)** A right translation by 1+s changes Λ by 2πi·s and nothing else in D.
- **(2)** I checked the left action of exp(V^∨⊗H⁺) explicitly. It sends u_i ↦ u_i + a_iω₁ and ζ_i ↦ ζ_i + a_iη₁, and B and κuuᵀ change by the same amount, so h is fixed. The remaining generators act through determinant characters.
- **(3)** Write G = GL₂ ⋉ U, Z = T ⋉ exp(V^∨⊗H⁺) and Q_F = Borel ⋉ exp(V^∨⊗F⁰H).
  - T has an open orbit on P¹ with stabiliser the scalars.
  - Then V^∨⊗H = V^∨⊗ℓ ⊕ V^∨⊗F⁰ for the two complementary lines, so the Heisenberg group factors as U⁺·U₋₂·U^F.
  - What is left is U₋₂ modulo scalars acting with weight 2.
- **(4)** The polynomial invariants of SL_r on symmetric matrices are Q[det]. ∎

## 4. The Mellin side

**Lemma 5.** ∫₀^∞ e^{−ay}(log y)^r dy = d^r/ds^r[Γ(s)a^{−s}] at s=1. So each Mellin logarithmic term lies in Q[γ, ζ(2..r), log a]/a with a nonzero γ^r coefficient; for instance Γ″(1) = γ² + π²/6. The γ-dependence of Λ^{(r)}(E,1) cancels only through L^{(k)}(E,1) = 0 for k < r. Termwise these are exponential-type periods, not Betti–de Rham periods.

**Lemma 6.** log τ satisfies no linear ODE over Q̄(X₀(N)).

*Proof.* dτ is an algebraic form divided by ϖ², where ϖ is a period function. If 1/ϖ² were D-finite, then ϖ′/ϖ would be algebraic, by the Harris–Sibuya theorem on reciprocals (quoted from memory). But ϖ′/ϖ has a nonzero E₂ component, and E₂ is transcendental over modular functions. ∎

So f(τ)(log τ)^r dτ is not a section of any algebraic flat bundle on a modular curve. The Mellin integrals carry no motivic transformation law as they stand.

## 5. Where the gap is

- **G1 (rationality).** What is missing is a motivic lift of L^{(r)}(E,1)/r!: a function on the period torsor of M, or of a motive containing M, with the Deligne law. Given that, Theorem 4(4) plus weak BSD would give L^{(r)}(E,1)/r! ∈ Q*·Ω·Reg. Producing the lift is Deligne's conjecture for M, which is equivalent to the target, so nothing is gained without an independent geometric integral for L^{(r)}(E,1).
- **Why the December theorem does not help.** As I read it, it bounds relations from above: only G°-stable ones exist. It never produces one. I also could not verify that it covers M, whose realisation is relative cohomology with weights 0 to 2, not the cohomology of a smooth variety.
- **G2 (the exact constant).** Even with G1, identifying the rational number with #Sha·∏c_p/#tors² needs every p-adic valuation. A 2-adic realisation gives at most p = 2, and I know of no Euler system in rank ≥ 2.

**Circularity check.**
- Sections 1–4 use none of the BSD inputs.
- Weak BSD enters only in the conditional step in G1, and finite Sha only to make the target well defined.
- I found no use for the rank ≤ 1 formula, twist density, RH or characteristic p. BSD over a quadratic field factors as E times its twist, and no bridge from shtukas to Q is available.
- Defining the lift as (L^{(r)}/(Ω·Reg))·D would be circular.
