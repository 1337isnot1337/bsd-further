/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Switch
public import OAI.NumberTheory.RankCircuits.Flags.ViewMove

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.View g}
variable {S I : Obj.{0}} [HIdx S]

/-- Precondition for packing via a board. -/
structure Stacks (z : g.R) {X : C.Obj} (b : Board S X) : Prop where
  log : PackLog z S
  covers : b.Covers (fun P => zHt P ≼ 1)

structure Wrapped (z : g.R) (b : Board S V.carrier) (p : V.Pt)
    : Prop extends Stacks z b where
  bound : ∃ r, r ≼ₐ[z] 1 ∧ p.box r
  quiet ⦃P⦄ : zHt P = 0 → p.leak (b.seat P) p ≺ₐ[z] 1

structure Packed (z : g.R) (b : Board S V.carrier) (X : (S ⟶ᵢ I) → V.Pt)
    : Prop extends Stacks z b where
  reg : Legal X
  bound (d) : ∃ r, r ≼ₐ[z] 1 ∧ (X d).box r
  follows ⦃d e P⦄ : zHt P = 0 → Fits P d e → (X d).leak (b.seat P) (X e) ≺ₐ[z] 1


variable {z : g.R} {b : Board S V.carrier}

lemma Wrapped.repeat {p} (hp : Wrapped z b p) :
    Packed z b (fun (_ : S ⟶ᵢ I) => p) :=
  ⟨hp.toStacks, by legal, fun _ => hp.bound, fun _ _ _ h _ => hp.quiet h⟩

namespace Packed

variable {X Y : (S ⟶ᵢ I) → V.Pt} (hx : Packed z b X)

lemma const (h : Stacks z b) {a : g.R} (ha : a ≼ₐ[z] 1) :
    Packed z b (fun (_ : S ⟶ᵢ I) => V.const a) := by
  apply Wrapped.repeat
  refine ⟨h, ⟨|a|, by trop only [ha], ?_⟩, ?_⟩
  · flat (0 : V.Pt); cash
  · intros; rw [Arena.Pt.leak_const]; trop only

include hx

lemma act {f : (S ⟶ᵢ I) → V.carrier.Aut} (lf : Legal f)
    (hf : ∀ ⦃d e P⦄, zHt P = 0 → Fits P d e →
      SemiconjBy (b.seat P) (f d).hom (f e).hom) :
    Packed z b (fun d => V.act (f d) (X d)) := by
  have lx := hx.reg
  refine ⟨hx.toStacks, by legal, ?_, ?_⟩
  · simpa only [Arena.Obj.Iso.box] using hx.bound
  · intro d e P h k
    have l : (b.seat P).comp (f d).hom = (f e).hom.comp (b.seat P) := hf h k
    rw [Arena.Obj.act_eq, Arena.Obj.act_eq, Arena.Obj.leak_move, l,
      Arena.Obj.leak_move_right]
    rw [show (f e).symm.hom.comp ((f e).hom.comp (b.seat P)) = b.seat P by ext; simp]
    exact hx.follows h k

lemma add (hy : Packed z b Y) : Packed z b (fun d => X d + Y d) := by
  have lx := hx.reg; have ly := hy.reg
  refine ⟨hx.toStacks, by legal, ?_, ?_⟩
  · intro d
    obtain ⟨r,m,l⟩ := hx.bound d
    obtain ⟨s,n,u⟩ := hy.bound d
    exact ⟨_, by trop only [m,n], l.add u⟩
  · intro d e P h k
    trop only [hx.follows h k, hy.follows h k,
      (X d).leak_add_add (b.seat P) (X e) (Y d) (Y e)]

lemma shift {a : g.R} (ha : a ≼ₐ[z] 1) :
    Packed z b (fun d => (X d).shift a) :=
  hx.add (const hx.toStacks ha)

variable {J : Obj.{0}} {Z : (S ⟶ᵢ J) → V.Pt}

/-- Sorting two entries keeps both in the larger of their two boxes. -/
lemma sort_box (hz : Packed z b Z) (d : S ⟶ᵢ I) (e : S ⟶ᵢ J) :
    ∃ r, r ≼ₐ[z] 1 ∧ (X d ⊓ Z e).box r ∧ (X d ⊔ Z e).box r := by
  obtain ⟨r, m, l⟩ := hx.bound d
  obtain ⟨s, n, u⟩ := hz.bound e
  refine ⟨max r s, by trop only [m, n], ?_⟩
  have left := l.mono (le_max_left r s)
  have right := u.mono (le_max_right r s)
  exact ⟨⟨le_inf left.1 right.1, inf_le_left.trans left.2⟩,
    ⟨left.1.trans le_sup_left, sup_le left.2 right.2⟩⟩

/-- The two entries can follow different transitions along the same matrix. -/
lemma sort_leak (hz : Packed z b Z) {P : zMat S} {d d' : S ⟶ᵢ I} {e e' : S ⟶ᵢ J}
    (h : zHt P = 0) (hd : Fits P d d') (he : Fits P e e') :
    (X d ⊓ Z e).leak (b.seat P) (X d' ⊓ Z e') ≺ₐ[z] 1 ∧
    (X d ⊔ Z e).leak (b.seat P) (X d' ⊔ Z e') ≺ₐ[z] 1 := by
  trop only [hx.follows h hd, hz.follows h he,
    (X d).leak_sort (b.seat P) (X d') (Z e) (Z e')]

lemma inf (hy : Packed z b Y) : Packed z b (fun d => X d ⊓ Y d) := by
  have lx := hx.reg; have ly := hy.reg
  refine ⟨hx.toStacks, by legal, fun d => ?_, fun _ _ _ h k => (hx.sort_leak hy h k k).1⟩
  obtain ⟨r, m, l, _⟩ := hx.sort_box hy d d
  exact ⟨r, m, l⟩

lemma sup (hy : Packed z b Y) : Packed z b (fun d => X d ⊔ Y d) := by
  have lx := hx.reg; have ly := hy.reg
  refine ⟨hx.toStacks, by legal, fun d => ?_, fun _ _ _ h k => (hx.sort_leak hy h k k).2⟩
  obtain ⟨r, m, _, u⟩ := hx.sort_box hy d d
  exact ⟨r, m, u⟩

end Packed

variable {A : Obj.{0}} [HIdx A] [Nonempty S]

omit [HIdx S] [HIdx A] in
lemma hp_nonempty (x : HP S A) : Nonempty A :=
  ⟨hpGet x (Classical.ofNonempty)⟩

omit [HIdx A] in
lemma PackLog.focus (x : HP S A) (h : PackLog z S) : PackLog z A := by
  have l : 0 ≤ hlog (hcard A) ∧ hlog (hcard A) ≤ hlog (hcard S) := by
    have hs : HFinite S := inferInstance
    have hn : Nonempty S := inferInstance
    revert x
    standardize with hs hn
    intro x
    have : Nonempty A := hn.map x.get
    have := Finite.of_surjective x.get x.surject
    have ha : (1:ℝ) ≤ Nat.card A := by exact_mod_cast (Nat.card_pos (α:=A))
    exact ⟨Real.log_nonneg ha, Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.card_le_card_of_surjective x.get x.surject)⟩
  unfold PackLog at *; trop only [h,l]

lemma Wrapped.focus (x : HP S A) {p} (hp : Wrapped z b p) :
    Wrapped z (b.focus x) p := by
  refine ⟨⟨hp.log.focus x, (hp.covers.focus x).slim⟩, hp.bound, ?_⟩
  intro P h
  exact hp.quiet (le_antisymm ((zHt_inf x P).trans_eq h) (zHt_nonneg _))

end OAI.NumberTheory.RankCircuits.Pas
