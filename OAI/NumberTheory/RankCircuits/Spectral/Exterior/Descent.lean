/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Deck

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open EC Matrix

variable
  {ι : Type*} [Fintype ι] {T : Theta} {n : ℕ} {D E : Matrix ι ι ℤ} {z w : ι → Z} {f g : (ι → Z) → ℂ}

private def avg (n : ℕ) (D : Matrix ι ι ℤ) (a : ι → ℤ) (l : Z) (f : (ι → Z) → ℂ) :=
  (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, deck D a (k • l) f

private theorem avgfix (hf : Loose T n D z f) (a) {l} (hl : pr l = 0)
    : deck D a l (avg n D a l f) = avg n D a l f := by
  unfold avg
  rw [map_smul, map_sum]
  have e (k : ℕ) : deck D a l (deck D a (k • l) f) = deck D a ((k + 1) • l) f := by
    rw [succ_nsmul', deck_add hl (by simp [hl])]
  simp_rw [e]
  congr 1
  have h := Finset.sum_range_succ' (fun k => deck D a (k • l) f) n
  rw [Finset.sum_range_succ, hf.fixed a hl, zero_smul, deck_zero] at h
  exact add_right_cancel h.symm

private abbrev Moves (ι : Type*) := (ι → ℤ) × {l : Z // pr l = 0}

private def Good
    (T : Theta) (n : ℕ) (D : Matrix ι ι ℤ) (z : ι → Z) (s : Finset (Moves ι)) (f : (ι → Z) → ℂ)
    : Prop :=
  Loose T n D z f ∧ ∀ m ∈ s, deck D m.1 m.2.val f = f

private theorem upgrade
    [DecidableEq (Moves ι)] (sym : D.IsSymm) {s} (hf : Good T n D z s f) (m : Moves ι)
    : Good T n D z (insert m s) (avg n D m.1 m.2.val f) := by
  have per (k : ℕ) : pr (k • m.2.val) = 0 := by rw [map_nsmul, m.2.property, smul_zero]
  constructor
  · exact Loose.smul (Loose.sum (fun k _ => hf.1.shift sym m.1 (per k))) _
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact avgfix hf.1 _ b.2.property
    · rw [avg, map_smul, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [deck_comm sym b.2.property (per k), hf.2 b hb]

/-- For a fixed period the shifts also add in the integer vector.
Symmetry makes the two cross terms equal, and the squared sign is one. -/
private theorem deck_add_left (sym : D.IsSymm) {l} (hl : pr l = 0) (a b : ι → ℤ) :
    deck D (a+b) l f = deck D a l (deck D b l f) := by
  have cross : eps l ^ ((D *ᵥ b) ⬝ᵥ a) * eps l ^ ((D *ᵥ a) ⬝ᵥ b) = 1 := by
    rw [swap a b D sym, ← mul_zpow, ← sq, eps_sq hl, _root_.one_zpow]
  have t : tens (a+b) l = tens a l + tens b l := funext fun _ => add_smul ..
  funext x
  simp only [deck_apply, cut, t, add_assoc, mulVec_add, pair_add_left, pair_add_right,
    pair_tens, phase.add_left, phase.zsmul_left, phase_self, _root_.one_zpow, mul_one,
    add_dotProduct, dotProduct_add, zpow_add₀ (eps_ne _)]
  rw [← mul_assoc (eps l ^ ((D *ᵥ b) ⬝ᵥ a)), cross, one_mul]
  ring

private def stabilizer {A X : Type*} [AddCommGroup A] (op : A → X → X) (x : X)
    (zero : op 0 x = x) (add : ∀ a b, op (a+b) x = op a (op b x)) : AddSubgroup A where
  carrier := {a | op a x = x}
  zero_mem' := zero
  add_mem' := fun {a b} ha hb => (add a b).trans ((congrArg (op a) hb).trans ha)
  neg_mem' := fun {a} ha => by
    have h := add (-a) a
    rw [neg_add_cancel, zero, show op a x = x from ha] at h
    exact h.symm

theorem descent
    (hn : n ≠ 0) (sym : D.IsSymm)
    {s t h : (ι → Z) → ℂ} (hs : Sec T E w s) (ht : Sec T E w t) (hh : Sec T (E + D) (w + z) h)
    (hf : Loose T n D z f) (hg : Loose T n D z g) (eqn : h = s * f + t * g)
    : ∃ u v, Sec T D z u ∧ Sec T D z v ∧ h = s * u + t * v := by
  classical
  have finite (S : Finset (Moves ι))
      : ∃ u v, Good T n D z S u ∧ Good T n D z S v ∧ h = s * u + t * v := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f, g, ⟨hf, by simp⟩, ⟨hg, by simp⟩, eqn⟩
    | insert m S _ ih =>
      obtain ⟨u, v, hu, hv, e⟩ := ih
      refine ⟨_, _, upgrade sym hu m, upgrade sym hv m, ?_⟩
      have ek (k : ℕ) : s * deck D m.1 (k • m.2.val) u + t * deck D m.1 (k • m.2.val) v = h := by
        have per : pr (k • m.2.val) = 0 := by rw [map_nsmul, m.2.property, smul_zero]
        have eq := hh.fixed m.1 per
        conv_lhs at eq => rw [e, map_add, deck_mul, deck_mul, hs.fixed m.1 per, ht.fixed m.1 per]
        exact eq
      rw [avg, avg, mul_smul_comm, mul_smul_comm, ← smul_add, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      simp_rw [ek, Finset.sum_const, Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)]
  -- It suffices to average along the two lattice generators in each coordinate.
  let u : pr.ker := ⟨Z.mk 1 0, by simpa using period 1 0⟩
  let v : pr.ker := ⟨Z.mk 0 1, by simpa using period 0 1⟩
  let e (i : ι) : ι → ℤ := Pi.single i 1
  let S : Finset (Moves ι) := Finset.univ.image fun p : ι × Bool =>
    (e p.1, if p.2 then u else v)
  have strict {q} (hq : Good T n D z S q) : Sec T D z q := by
    refine hq.1.strict hn fun a l hl => ?_
    let V := stabilizer (fun b => ⇑(deck D b l)) q (by ext; simp [deck_apply, cut])
      (deck_add_left sym hl)
    change a ∈ V
    rw [← Finset.univ_sum_single a]
    refine V.sum_mem fun i _ => ?_
    let P := stabilizer (fun r : pr.ker => ⇑(deck D (e i) r.val)) q (deck_zero _)
      (fun r s => deck_add r.property s.property _)
    have gen (b : Bool) : (if b then u else v) ∈ P :=
      hq.2 _ (Finset.mem_image.mpr ⟨(i,b), Finset.mem_univ _, rfl⟩)
    obtain ⟨j, k, eq⟩ := (pr_eq_zero_iff l).mp hl
    have decomp : (⟨l, hl⟩ : pr.ker) = j • u + k • v := by
      apply Subtype.ext
      change l = j • Z.mk 1 0 + k • Z.mk 0 1
      ext <;> simp [eq]
    have hi : e i ∈ V := show (⟨l, hl⟩ : pr.ker) ∈ P from
      decomp.symm ▸ P.add_mem (P.zsmul_mem (gen true) j) (P.zsmul_mem (gen false) k)
    simpa only [e, ← Pi.single_smul', smul_eq_mul, mul_one] using V.zsmul_mem hi (a i)
  obtain ⟨a, b, ha, hb, eq⟩ := finite S
  exact ⟨a, b, strict ha, strict hb, eq⟩

end OAI.NumberTheory.RankCircuits.Spectral.Exterior
