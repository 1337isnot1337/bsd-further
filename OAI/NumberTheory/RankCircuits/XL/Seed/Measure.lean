/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Defect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function
open Dance

/-! Additive measurements on finite elementary modules. -/

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

structure Pale (p : Nat.Primes) (A : Type) [AddCommGroup A] : Prop where
  fin : Finite A
  kills : ∀ x : A, (p : ℕ) • x = 0

lemma Pale.inj (h : Pale p B) (mono : Injective i) : Pale p A :=
  have := h.fin
  ⟨Finite.of_injective _ mono,fun a ↦ mono (by rw [map_nsmul,map_zero,h.kills])⟩

lemma Pale.surj (h : Pale p A) (onto : Surjective i) : Pale p B :=
  have := h.fin
  ⟨Finite.of_surjective _ onto, fun b ↦ by obtain ⟨a,rfl⟩ := onto b; rw [← map_nsmul,h.kills,map_zero]⟩

lemma Pale.sub (h : Pale p A) (S : AddSubgroup A) : Pale p S := h.inj S.subtype_injective

structure Test (p : Nat.Primes) (G : Type) [Group G] where
  val : {A : Type} → [AddCommGroup A] → Dance G A → ℝ
  cost
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {r : Dance G A} {s : Dance G B} {t : Dance G C} {i : A →+ B} {j : B →+ C}
    : Pale p B → Short r s t i j → val s = val r + val t

namespace Dance.Sync
variable (u : r.Sync s i)

def ker (u : r.Sync s i) : Dance G i.ker := r.sub u.stable_ker
def cok (u : r.Sync s i) : Dance G (B ⧸ i.range) := s.quotient u.stable_range
def ran (u : r.Sync s i) : Dance G i.range := s.sub u.stable_range
lemma rest : r.Sync u.ran i.rangeRestrict := fun g a ↦ Subtype.ext (u g a)
lemma in_ran : u.ran.Sync s i.range.subtype := fun _ _ ↦ rfl
lemma in_ker : u.ker.Sync r i.ker.subtype := fun _ _ ↦ rfl
lemma out : s.Sync u.cok (QuotientAddGroup.mk' _) := fun _ _ ↦ rfl

end Dance.Sync

namespace Test
variable (T : Test p G)

lemma zero (r : Dance G A) [Subsingleton A] : T.val r = 0 := by
  have h : Short r r r 0 0 :=
    ⟨fun _ _ ↦ Subsingleton.elim ..,fun _ _ ↦ Subsingleton.elim ..,
      fun _ _ _ ↦ Subsingleton.elim ..,fun _ ↦ ⟨0,Subsingleton.elim ..⟩,
      fun _ ↦ iff_of_true (Subsingleton.elim ..) ⟨0,Subsingleton.elim ..⟩⟩
  simpa using (T.cost ⟨inferInstance,fun _ ↦ Subsingleton.elim ..⟩ h).symm

lemma iso (u : r.Sync s i) (h : Pale p A) (bij : Bijective i) : T.val r = T.val s := by
  let r0 := r.sub (U := ⊥) (fun g _ (h : _ = 0) ↦ by rw [h,map_zero]; exact zero_mem _)
  have e : Short r0 r s (AddSubgroup.subtype _) i :=
    ⟨fun _ _ ↦ rfl,u,Subtype.val_injective,bij.surjective, fun a ↦ by
      rw [← i.map_zero,bij.injective.eq_iff]
      exact ⟨by rintro rfl; exact ⟨0,rfl⟩,by rintro ⟨a,rfl⟩; exact a.2⟩⟩
  simpa only [T.zero r0,zero_add] using T.cost h e

private lemma of_bijective (u : r.Sync s i) (bij : Bijective i) : T.val u.ker = T.val u.cok := by
  have : Subsingleton i.ker :=
    ⟨fun x y ↦ Subtype.ext (bij.injective (x.2.trans y.2.symm))⟩
  have : Subsingleton (B ⧸ i.range) :=
    subsingleton_of_forall_eq 0 fun x ↦ by
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      exact (QuotientAddGroup.eq_zero_iff _).mpr (bij.surjective b)
  rw [T.zero,T.zero]

end Test
variable {f : A →+ B} {g : B →+ A}

def Pairing (p : Nat.Primes) (f : A →+ B) (g : B →+ A) :=
  (∀ x, g (f x) = (p : ℕ) • x) ∧ (∀ y, f (g y) = (p : ℕ) • y)

lemma Pairing.swap (h : Pairing p f g) : Pairing p g f := ⟨h.2,h.1⟩

lemma Pairing.pale [Finite A] [Finite B] (h : Pairing p f g) :
    Pale p f.ker ∧ Pale p (B ⧸ f.range) := by
  refine ⟨⟨inferInstance, fun x ↦ Subtype.ext ?_⟩,⟨inferInstance,fun y ↦ ?_⟩⟩
  · change _ • x.val = 0
    rw [← h.1,show f x.val = 0 from x.2,map_zero]
  · obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,h.2 y⟩

/-- Restrict both arrows of a pairing to the image of the opposite arrow. -/
private def inside (f : A →+ B) (g : B →+ A) : g.range →+ f.range :=
  f.rangeRestrict.comp g.range.subtype

private lemma Dance.Sync.inside_map (u : r.Sync s f) (v : s.Sync r g) :
    v.ran.Sync u.ran (inside f g) := fun σ x ↦ Subtype.ext (u σ x.val)

namespace Test
variable (T : Test p G)

/-- The map ker f → A / im g has kernel ker(f|im g) and cokernel
im f / f(im g). Splitting at its image only uses additivity on
the two elementary modules ker f and A / im g. -/
private lemma restrict [Finite A] [Finite B] (u : r.Sync s f) (v : s.Sync r g)
    (h : Pairing p f g) :
    T.val u.ker + T.val (u.inside_map v).cok =
      T.val (u.inside_map v).ker + T.val v.cok := by
  let a := inside f g
  let q := QuotientAddGroup.mk' g.range
  let k := q.comp f.ker.subtype
  have w : u.ker.Sync v.cok k := fun _ _ ↦ rfl
  let i : a.ker →+ f.ker := (g.range.subtype.comp a.ker.subtype).codRestrict _
    (fun x ↦ congrArg f.range.subtype x.2)
  have left : Short (u.inside_map v).ker u.ker w.ran i k.rangeRestrict := by
    refine ⟨fun _ _ ↦ rfl,w.rest,?_,k.rangeRestrict_surjective,fun x ↦ ?_⟩
    · exact fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg f.ker.subtype e))
    · rw [Subtype.ext_iff]
      change (x.val : A ⧸ g.range) = 0 ↔ _
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨fun hx ↦ ⟨⟨⟨_,hx⟩,Subtype.ext x.2⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.val.2⟩
  have sub : g.range ≤ a.range.comap f.rangeRestrict := fun x hx ↦ ⟨⟨x,hx⟩,rfl⟩
  let j := QuotientAddGroup.map g.range a.range f.rangeRestrict sub
  have right : Short w.ran v.cok (u.inside_map v).cok k.range.subtype j := by
    refine ⟨w.in_ran,?_,Subtype.val_injective,?_,fun x ↦ ?_⟩
    · intro σ x
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      exact congrArg (QuotientAddGroup.mk' _) (u.rest σ x)
    · exact QuotientAddGroup.map_surjective_of_surjective g.range a.range f.rangeRestrict
        ((QuotientAddGroup.mk'_surjective _).comp f.rangeRestrict_surjective) sub
    · have drop : g.range.map q = ⊥ :=
        (AddSubgroup.map_eq_bot_iff _).mpr (QuotientAddGroup.ker_mk' _).ge
      have ex : j.ker = k.range := by
        refine (QuotientAddGroup.ker_map g.range a.range f.rangeRestrict sub).trans ?_
        change (a.range.comap f.rangeRestrict).map q = k.range
        have ea : a.range = g.range.map f.rangeRestrict := by
          simp only [a,inside,AddMonoidHom.range_comp,AddSubgroup.range_subtype]
        unfold k
        rw [ea,AddSubgroup.comap_map_eq,AddMonoidHom.ker_rangeRestrict,
          AddSubgroup.map_sup,drop,bot_sup_eq,AddMonoidHom.range_comp,AddSubgroup.range_subtype]
      change x ∈ j.ker ↔ x ∈ k.range.subtype.range
      rw [ex,AddSubgroup.range_subtype]
  rw [T.cost h.pale.1 left,T.cost h.swap.pale.2 right,add_assoc]

lemma balance [Finite A] [Finite B] (u : r.Sync s f) (v : s.Sync r g)
    (h : Pairing p f g) : T.val u.ker + T.val v.ker = T.val u.cok + T.val v.cok := by
  induction hn : Nat.card A + Nat.card B using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    by_cases e : Nat.card g.range + Nat.card f.range < n
    · have step : Pairing p (inside f g) (inside g f) :=
        ⟨fun x ↦ Subtype.ext (h.1 x.val), fun y ↦ Subtype.ext (h.2 y.val)⟩
      have eq := ih _ e (u.inside_map v) (v.inside_map u) step rfl
      have key := congrArg₂ (· + ·) (T.restrict u v h) (T.restrict v u h.swap)
      rw [add_add_add_comm, add_add_add_comm (T.val (u.inside_map v).ker), eq,
        add_comm (T.val v.cok), add_comm _ (T.val u.cok + _)] at key
      exact add_right_cancel key
    · have hf := Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective
      have hg := Nat.card_le_card_of_surjective _ g.rangeRestrict_surjective
      have hf' := Nat.card_le_card_of_injective _ f.range.subtype_injective
      have hg' := Nat.card_le_card_of_injective _ g.range.subtype_injective
      have bf := f.rangeRestrict_surjective.bijective_of_nat_card_le (by omega)
      have bg := g.rangeRestrict_surjective.bijective_of_nat_card_le (by omega)
      rw [T.of_bijective u ((f.range.subtype_injective.bijective_of_nat_card_le (by omega)).comp bf),
        T.of_bijective v ((g.range.subtype_injective.bijective_of_nat_card_le (by omega)).comp bg)]

end Test

def logSize (X : Type) : ℝ := Real.log (Nat.card X)

lemma card_ses (mono : Injective i) (onto : Surjective j)
    (exact : ∀ b, j b = 0 ↔ ∃ a, i a = b) :
    Nat.card B = Nat.card A * Nat.card C := by
  have ib : Bijective i.rangeRestrict :=
    ⟨fun _ _ h ↦ mono (congrArg Subtype.val h),i.rangeRestrict_surjective⟩
  have jb : Bijective j.range.subtype :=
    ⟨Subtype.val_injective,fun c ↦ ⟨⟨_,onto c⟩,rfl⟩⟩
  rw [← j.ker.card_mul_index,AddSubgroup.index_ker,
    show j.ker = i.range from SetLike.ext exact,Nat.card_congr (.ofBijective _ ib),
    Nat.card_congr (.ofBijective _ jb)]

lemma logSize_ses [Finite B] (mono : Injective i) (onto : Surjective j)
    (exact : ∀ b, j b = 0 ↔ ∃ a, i a = b) :
    logSize B = logSize A + logSize C := by
  have := Finite.of_injective _ mono
  have := Finite.of_surjective _ onto
  rw [logSize,card_ses mono onto exact,Nat.cast_mul,Real.log_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

lemma logSize_sub_ses [Finite B] (e : Short r s t i j)
    {U : AddSubgroup A} {V : AddSubgroup B} {W : AddSubgroup C}
    (left : ∀ a, i a ∈ V ↔ a ∈ U)
    (right : ∀ b ∈ V, j b ∈ W) (lift : ∀ c ∈ W, ∃ b ∈ V, j b = c) :
    logSize V = logSize U + logSize W := by
  let k := (i.comp U.subtype).codRestrict V (fun u ↦ (left _).mpr u.2)
  let l := (j.comp V.subtype).codRestrict W (fun v ↦ right _ v.2)
  refine logSize_ses (i := k) (j := l)
    (fun _ _ h ↦ Subtype.ext (e.inj (congrArg V.subtype h))) ?_ ?_
  · intro c; obtain ⟨b,hb,eq⟩ := lift _ c.2
    exact ⟨⟨_,hb⟩,Subtype.ext eq⟩
  · intro b
    rw [Subtype.ext_iff]
    change j b.val = 0 ↔ _
    refine ⟨fun h ↦ ?_, by rintro ⟨_,rfl⟩; exact e.vanish _⟩
    obtain ⟨a,ha⟩ := (e.exact _).mp h
    exact ⟨⟨_,(left _).mp (ha.symm ▸ b.2)⟩,Subtype.ext ha⟩
