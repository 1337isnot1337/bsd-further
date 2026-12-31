/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Registry
public import OAI.NumberTheory.RankCircuits.XL.Seed.Clasp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open Dance
namespace Breath

variable {K : Type} [Field K] [NumberField K] {S : Finset Nat.Primes}
variable (b : Breath K S) (d : ℕ+) (Q : Subgroup (Deck K))

def high : b.action.Plus Q →+ (tracks (S := S)).Plus Q := b.ink_sync.up Q

lemma high_plus (x) :
    b.high Q (b.action.plus Q x) = tracks.plus Q ⟨b.ink x.val,b.ink_sync.map_fixed x.prop⟩ :=
  rfl

lemma etch_sweeps (x : b.action.fixed Q) (z : ℤ) :
    Nat.card (Deck K) • etch (b.pass d (x.val,z)) ∈ (faces.sweep Q).range := by
  have e : b.pass d (x.val,z) ∈ scrolls.fixed Q :=
    fun g hg ↦ Prod.ext (congrArg Subtype.val (x.prop g hg)) rfl
  obtain ⟨m,hm⟩ := Subgroup.card_subgroup_dvd_card Q
  rw [hm,mul_comm,mul_smul,← faces.sweep_card _ (etch_sync.map_fixed e)]
  exact (faces.sweep Q).range.nsmul_mem ⟨_,rfl⟩ _

lemma print_sweeps (x : b.action.fixed Q) (z : ℤ)
    (hx : b.high Q (b.action.plus Q x) = 0) :
    b.print d (x.val,z) ∈ (cardboard.sweep Q).range := by
  rw [high_plus,plus_zero] at hx
  obtain ⟨J,e⟩ := hx
  obtain ⟨w,g⟩ := b.etch_sweeps d Q x z
  exact ⟨(J,w), by rw [cardboard,product_sweep]; exact Prod.ext e g⟩

/-- The integer and unit coordinates give distinct negative defects.
The first coordinate can be recovered from any lift of a representative. -/
lemma defectEmbedding {g} (gen : Subgroup.zpowers g = Q) :
    ∃ f : (ZMod (Nat.card Q) × (b.high Q).ker) ↪ (b.turn d).Minus Q g,
      ∀ p (c : ((b.turn d).sweep Q).ker) y l,
        f p = (b.turn d).minus Q g c → b.record d y = c.val →
        b.print d l = cardboard.sweep Q y → p.1 = (l.2 : ZMod (Nat.card Q)) := by
  have : NeZero (Nat.card Q) := ⟨Nat.card_pos.ne'⟩
  choose x e using fun k : (b.high Q).ker ↦ b.action.plus_surj Q k.val
  let a (p : ZMod (Nat.card Q) × (b.high Q).ker) : b.U × ℤ := ((x p.2).val, p.1.val)
  have residue (p) (l : b.U × ℤ) (h : a p - l ∈ (b.motion.sweep Q).range) :
      p.1 = (l.2 : ZMod (Nat.card Q)) := by
    obtain ⟨y, hy⟩ := h
    rw [motion, product_sweep] at hy
    have hz : (((p.1.val : ℤ) - l.2 : ℤ) : ZMod (Nat.card Q)) = 0 :=
      int_mod ⟨y.2, congrArg Prod.snd hy⟩
    simpa [sub_eq_zero] using hz
  have sep (p q) (h : a p - a q ∈ (b.motion.sweep Q).range) : p = q := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simpa [a] using residue p (a q) h
    · obtain ⟨y, hy⟩ := h
      rw [motion, product_sweep] at hy
      rw [← e, ← e, ← sub_eq_zero, ← map_sub, plus_zero]
      exact ⟨y.1, congrArg Prod.fst hy⟩
  obtain ⟨f, read⟩ := (b.short d).boundary Q gen a sep
    (fun p ↦ b.print_sweeps d Q (x p.2) _ (by
      rw [e]
      exact p.2.prop))
  exact ⟨f, fun p c y l eq hy hl ↦ residue p l (read p c y l eq hy hl)⟩

lemma low {g} (gen : Subgroup.zpowers g = Q) :
    Finite (b.high Q).ker ∧
    Nat.card Q * Nat.card (b.high Q).ker ≤ Nat.card ((b.turn d).Plus Q) := by
  obtain ⟨f, _⟩ := b.defectEmbedding d Q gen
  have bound := Nat.card_le_card_of_injective _ f.injective
  rw [Nat.card_prod, Nat.card_zmod, ← defect_size _ _ gen] at bound
  exact ⟨Finite.of_injective (fun x ↦ f (0, x)) (fun _ _ h ↦
    congrArg Prod.snd (f.injective h)), bound⟩

lemma xkill (a) : ((b.file_sync d).up Q) (b.high Q a) = 0 := by
  obtain ⟨x,rfl⟩ := b.action.plus_surj Q a
  rw [high_plus,Sync.up_plus,plus_zero]
  change b.file d (b.ink x.val) ∈ ((b.turn d).sweep Q).range
  obtain ⟨w,hw⟩ := b.etch_sweeps d Q x 0
  refine ⟨-b.bind d w,?_⟩
  rw [map_neg, ← (b.bind_sync d).map_sweep, hw, eq_comm, eq_neg_iff_add_eq_zero]
  exact b.ink_join d (x.val,0)

lemma span (z : (b.turn d).Plus Q) :
    ∃ J w, z = ((b.file_sync d).up Q) J + ((b.bind_sync d).up Q) w := by
  obtain ⟨x,rfl⟩ := (b.turn d).plus_surj Q z
  obtain ⟨⟨J,w⟩,m,e⟩ := (b.short d).lift_fixed (b.clear Q) x.prop
  refine ⟨tracks.plus Q ⟨J,fun g hg ↦ congrArg Prod.fst (m g hg)⟩,
    faces.plus Q ⟨w,fun g hg ↦ congrArg Prod.snd (m g hg)⟩, ?_⟩
  rw [Sync.up_plus,Sync.up_plus,← map_add]
  exact congrArg _ (Subtype.ext (e.symm.trans (b.join d J w).symm))

variable (σ : b.action.Plus Q →+ faces.Plus Q)

/--
The signed ray group modulo sweeps. The sign takes values in
positive defects of faces, which are zero in our totally complex
application.
-/
abbrev Mint := (tracks (S := S)).Plus Q ⧸ σ.ker.map (b.high Q)

def coin : (tracks (S := S)).Plus Q →+ b.Mint Q σ := QuotientAddGroup.mk' _

lemma coin_zero (J) : b.coin Q σ J = 0 ↔ J ∈ σ.ker.map (b.high Q) :=
  QuotientAddGroup.eq_zero_iff _

lemma sharp {g} (gen : Subgroup.zpowers g = Q) (surj : Function.Surjective σ)
    [Finite (b.Mint Q σ)]
    (upper : Nat.card (b.Mint Q σ) ≤ Nat.card Q) :
    Nat.card (b.Mint Q σ) = Nat.card Q ∧
    Function.Injective (σ.comp (b.high Q).ker.subtype) ∧
    Nat.card ((b.turn d).Plus Q) = Nat.card Q * Nat.card (b.high Q).ker := by
  obtain ⟨fin,lo⟩ := b.low d Q gen
  have hi := brace (B := b.Mint Q σ) (b.high Q) σ surj _ _ (b.xkill d Q) (b.span d Q)
    (b.coin Q σ) (b.coin_zero Q σ)
  exact sandwich _ ((b.bind_sync d).up Q) fin lo hi upper

lemma sharp_sweep {g} (gen : Subgroup.zpowers g = Q) (surj : Function.Surjective σ)
    [Finite (b.Mint Q σ)]
    (upper : Nat.card (b.Mint Q σ) ≤ Nat.card Q)
    (x) (hx : σ (b.action.plus Q x) = 0) (hd : b.ink x.val ∈ (tracks.sweep Q).range) :
    x.val ∈ (b.action.sweep Q).range := by
  have mem : b.action.plus Q x ∈ (b.high Q).ker := by
    rw [AddMonoidHom.mem_ker,high_plus,plus_zero]; exact hd
  rw [← plus_zero]
  exact congrArg Subtype.val (show (⟨_,mem⟩ : (b.high Q).ker) = 0 from
    (b.sharp 1 Q σ gen surj upper).2.1 (by rw [map_zero]; exact hx))

end Breath

end OAI.NumberTheory.RankCircuits.XL.Seed
