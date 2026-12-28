/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Bfold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

namespace Threader

variable {H : Type*} [Group H]

private theorem count_flip
    [Finite H] (f g : H →* H) (exact_f : f.ker ≤ g.range) (complex : f.range ≤ g.ker)
    : g.ker ≤ f.range := by
  refine (Subgroup.eq_of_le_of_card_ge complex ?_).ge
  -- The index of the image of a finite endomorphism is the size of its kernel.
  rw [← Subgroup.index_range (f := g), ← Subgroup.index_ker f]
  exact Subgroup.index_antitone exact_f

abbrev spool (s : H →* H) := s.eqLocus (.id H)

/-- Respects conjugations by any member of H. -/
def Natural {s : H →* H} (X : spool s → H) : Prop :=
  ∀ (x y : spool s) (w : H), SemiconjBy w x.val y.val → SemiconjBy w (X x) (X y)

variable {s : H →* H} {X Y : spool s → H}

private theorem commutes (h : Natural X) (k : Natural Y) (x) : Commute (X x) (Y x) :=
  k x x _ (h x x x.val rfl).symm

theorem Natural.shift (h : Natural X) (hs : Function.Bijective s) : Natural (s ∘ X) := by
  intro x y w hw
  obtain ⟨w, rfl⟩ := hs.2 w
  refine (h x y w (hs.1 ?_)).map s
  have key (z : spool s) : s z = z := z.property
  simpa only [map_mul, key] using hw.eq

theorem Natural.fold (h : Natural X) (hs : Function.Bijective s) (n : ℕ)
    : Natural (fun x => bfold s n (X x)) := by
  induction n with
  | zero => intro x y w hw; simp [bfold_zero]
  | succ n ih =>
    simp only [bfold_succ', bfold_map_self]
    intro x y w hw
    exact (h x y _ hw).mul_right (ih.shift hs x y _ hw)

variable (s)

/-- Hypothesis: norm-one assignments are coboundaries. -/
def Shuttle (d : ℕ) : Prop :=
  ∀ X : spool s → H,
    Natural X → (∀ x, bfold s d (X x) = 1) → ∃ Y : spool s → H, Natural Y ∧ ∀ x, X x * s (Y x) = Y x

variable [Finite H] {d : ℕ}

private theorem pick (hs : Function.Bijective s) (cycle : ∀ x, s^[d] x = x) (h : Shuttle s d)
    : ∃ X : spool s → H, Natural X ∧ ∀ x, bfold s d (X x) = x := by
  let K : Subgroup (spool s → H) := {
    carrier := Set.ofPred Natural
    one_mem' := fun _ _ _ _ => SemiconjBy.one_right _
    mul_mem' := fun hx hy a b w hw => (hx a b w hw).mul_right (hy a b w hw)
    inv_mem' := fun hx a b w hw => (hx a b w hw).inv_right
  }
  -- Natural assignments commute pointwise, even when H is nonabelian.
  letI : CommGroup K := {
    (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (funext fun a => (commutes x.property y.property a).eq)
  }
  let shift : K →* K := ((s.compLeft (spool s)).comp K.subtype).codRestrict K
    (fun x => Natural.shift x.property hs)
  let diff := MonoidHom.id K / shift
  have fixed (x) : x ∈ diff.ker ↔ x = shift x := div_eq_one
  let norm : K →* K := MonoidHom.mk' (bfold shift d)
    (fun x y => bfold_mul shift x y (fun _ _ => Commute.all _ _) d)
  have eval (x : K) (a : spool s) : (norm x).val a = bfold s d (x.val a) :=
    map_bfold ((Pi.evalMonoidHom _ a).comp K.subtype) (σ := shift) (τ := s) (fun _ => rfl) d x

  have norm_eq (x y : K) : norm x = y ↔ ∀ a, bfold s d (x.val a) = y.val a := by
    rw [Subtype.ext_iff, funext_iff]
    simp only [eval]

  -- Every norm is fixed. The coboundary hypothesis and the index comparison
  -- give the reverse inclusion.
  have lap : diff.ker ≤ norm.range := by
    refine count_flip norm diff ?_ ?_
    · intro x hx
      obtain ⟨Y, hY, e⟩ := h x x.property ((norm_eq x 1).mp hx)
      let y : K := ⟨Y, hY⟩
      refine ⟨y, show y / shift y = x from ?_⟩
      exact div_eq_iff_eq_mul.mpr (Subtype.ext (funext fun a => (e a).symm))
    · rintro _ ⟨x, rfl⟩
      apply (fixed _).mpr
      refine Subtype.ext (funext fun a => ?_)
      change (norm x).val a = s ((norm x).val a)
      have rot := bfold_rotate s d (x.val a)
      rw [cycle, ← eval, (commutes (norm x).property x.property a).eq] at rot
      exact (mul_left_cancel rot).symm

  -- The inclusion of the fixed subgroup is itself a fixed assignment.
  let target : K := ⟨Subtype.val, fun _ _ _ => id⟩
  have htarget : target = shift target := Subtype.ext (funext fun a => a.property.symm)
  obtain ⟨x, hx⟩ := lap ((fixed target).mpr htarget)
  exact ⟨x, x.property, (norm_eq x target).mp hx⟩

/-- A uniform coupling of cyclic norm with ordinary conjugacy. -/
theorem spindle (hs : Function.Bijective s) (cycle : ∀ x, s^[d] x = x) (h : Shuttle s d)
    : ∃ π : Equiv.Perm (spool s × H), ∀ a, bfold s d (π a).2 = a.2⁻¹ * a.1.val * a.2 := by
  obtain ⟨X, nat, norm⟩ := pick s hs cycle h
  let f (a : spool s × H) := a.2⁻¹ * X a.1 * s a.2
  have result (a : spool s × H) : bfold s d (f a) = a.2⁻¹ * a.1.val * a.2 := by
    unfold f
    rw [bfold_action, norm, cycle]

  -- Coinciding outputs force a fixed intertwiner.
  have collide (a b : spool s × H) (hab : f a = f b) : b.2 * a.2⁻¹ ∈ spool s := by
    let w := b.2 * a.2⁻¹
    have twisted : w * X a.1 = X b.1 * s w := by
      unfold w
      rw [map_mul, map_inv, ← mul_assoc (X b.1), eq_mul_inv_iff_mul_eq,
        mul_assoc b.2, mul_assoc b.2]
      change b.2 * f a = _
      rw [hab]
      unfold f
      rw [← mul_assoc, mul_inv_cancel_left]
    -- Folding converts the twisted relation into ordinary conjugacy.
    have inter := bfold_intertwine s twisted d
    rw [norm, norm, cycle] at inter
    exact mul_left_cancel (twisted.symm.trans (nat _ _ w inter).eq)

  -- Complete to an injective permutation by recording relative to a
  -- representative.
  let rep := Function.invFun f
  let φ (a : spool s × H) : spool s × H :=
    (⟨_, collide (rep (f a)) a (Function.invFun_eq ⟨a, rfl⟩)⟩, f a)
  have injective : Function.Injective φ := by
    intro a b hab
    have e : f a = f b := congrArg Prod.snd hab
    have h₂ : a.2 = b.2 := by
      have z : a.2 * (rep (f a)).2⁻¹ = b.2 * (rep (f b)).2⁻¹ :=
        congrArg Subtype.val (congrArg Prod.fst hab)
      rw [e] at z
      exact mul_right_cancel z
    refine Prod.ext (Subtype.ext ?_) h₂
    have z := congrArg (bfold s d) e
    rw [result, result, h₂] at z
    exact mul_left_cancel (mul_right_cancel z)
  exact ⟨Equiv.ofBijective φ ⟨injective, Finite.surjective_of_injective injective⟩, result⟩

end Threader

end OAI.NumberTheory.RankCircuits.LT
