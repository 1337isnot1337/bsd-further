/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Duet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

lemma Pale.pi (h : Pale p B) (X : Type) [Finite X] : Pale p (X → B) :=
  have := h.fin
  ⟨inferInstance, fun _ ↦ funext fun _ ↦ h.kills _⟩

namespace Dance

lemma Sync.mono (u : r.Sync s i) (ord : Nat.card G = p) (h : Pale p A)
    (det : ∀ x ∈ r.still, i x = 0 → x = 0) : Injective i := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have cp : (p:ℕ).Coprime (Nat.card i.ker) := by
    rw [p.2.coprime_iff_not_dvd]
    intro dvd
    have := h.fin
    let _ : MulAction G i.ker :=
      { smul := fun g ↦ u.ker g
        one_smul := u.ker.one
        mul_smul := u.ker.mul }
    have pg := IsPGroup.of_card (p := p) (n := 1) (by rw [ord,pow_one])
    obtain ⟨x,hx,ne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point
      i.ker dvd (a := 0) (fun g ↦ map_zero (u.ker g))
    have fx : x.val ∈ r.still := fun g _ ↦ congrArg Subtype.val (hx g)
    exact ne (Subtype.ext (det _ fx x.2).symm)
  have zero : (⟨a, ha⟩ : i.ker) = 0 :=
    cop_mem (U := ⊥) cp ((h.sub i.ker).kills _) card_nsmul_eq_zero'
  exact congrArg Subtype.val zero

variable [Finite G]
variable {Q : Subgroup G}

/-- Sweep reaches the fixed elements. -/
def Airy (r : Dance G A) (Q : Subgroup G) := r.fixed Q ≤ (r.sweep Q).range

def breeze (r : Dance G A) (Q : Subgroup G) (f : A →+ B) : A →+ Q → B where
  toFun x g := f (r g x)
  map_zero' := funext fun _ ↦ by rw [map_zero, map_zero]; rfl
  map_add' := fun _ _ ↦ funext fun _ ↦ by rw [map_add, map_add]; rfl

omit [Finite G] in
lemma breeze_apply (x : A) (g : Q) (f : A →+ B) :
    breeze r Q f x g = f (r g x) := rfl

private def rightShift (Q : Subgroup G) : Move Q Q where
  act g x := x * g⁻¹
  one x := by simp
  mul g h x := by simp [mul_assoc]

omit [Finite G] in
private lemma shift_apply (g x : Q) (y : Q → B) :
    (rightShift Q).row B g y x = y (x * g) := by
  change y (x * g⁻¹⁻¹) = _
  rw [inv_inv]

omit [Finite G] in
/-- For an action of a group of order `p` on a finite group killed by `p`,
the orbit map is injective if `f` detects zero on the fixed subgroup. -/
lemma breeze_injective (ord : Nat.card Q = p) (h : Pale p A) (f : A →+ B)
    (det : ∀ x ∈ r.fixed Q, f x = 0 → x = 0) :
    Injective (r.breeze Q f) := by
  have u : (r.pre Q.subtype).Sync ((rightShift Q).row B) (r.breeze Q f) := by
    intro g x
    funext k
    rw [shift_apply, breeze_apply, breeze_apply, Q.coe_mul, r.mul]
    rfl
  apply u.mono ord h
  intro x hx hz
  apply det x (fun g hg ↦ still_mem.mp hx ⟨g, hg⟩)
  simpa only [breeze_apply, Q.coe_one, Dance.one, Pi.zero_apply] using congrFun hz 1

omit [Finite G] in
private lemma breeze_contract [Fintype Q] {f : A →+ B} (bij : Bijective (r.breeze Q f)) :
    ∃ m : A →+ A, ∀ x, ∑ g : Q, r g (m (r (g.val)⁻¹ x)) = x := by
  let b := AddEquiv.ofBijective (r.breeze Q f) bij
  -- In orbit coordinates, project onto the identity coordinate.
  -- Its translates are the projections onto the individual coordinates.
  let single := AddMonoidHom.single (fun _ : Q ↦ B) 1
  let m := b.symm.toAddMonoidHom.comp (single.comp f)
  have coord (x : A) (g : Q) : f (r g (m x)) = if g = 1 then f x else 0 := by
    change b (b.symm (single (f x))) g = _
    rw [b.apply_symm_apply, AddMonoidHom.single_apply, Pi.single_apply]
  refine ⟨m, fun x ↦ bij.injective ?_⟩
  funext j
  rw [breeze_apply, map_sum, map_sum]
  simp only [← r.mul, ← Q.coe_mul, coord, mul_eq_one_iff_eq_inv']
  simp [breeze_apply]

/-- If the orbit map is bijective, the identity-coordinate projection
gives a sweep preimage of every fixed vector. -/
lemma airy_of_breeze {f : A →+ B} (bij : Bijective (r.breeze Q f)) : r.Airy Q := by
  let _ := Fintype.ofFinite Q
  obtain ⟨m, hm⟩ := breeze_contract bij
  intro x hx
  refine ⟨m x, ?_⟩
  rw [sweep_apply]
  simpa only [fun g : Q ↦ hx _ (Q.inv_mem g.2)] using hm x

lemma Airy.bij (e : r.Airy Q) (ord : Nat.card Q = p)
    (h : Pale p A) {f : A →+ r.fixed Q}
    (inv : LeftInverse f (r.fixed Q).subtype) :
    Bijective (breeze r Q f) := by
  let _ := Fintype.ofFinite Q
  have := h.fin
  have inj : Injective (r.breeze Q f) := by
    apply breeze_injective ord h
    intro x hx hz
    have eq : (⟨x, hx⟩ : r.fixed Q) = 0 := (inv ⟨x, hx⟩).symm.trans hz
    exact congrArg Subtype.val eq
  apply inj.bijective_of_nat_card_le
  -- For the reverse size bound, translate a section of the sweep.
  -- On constant functions the resulting map j recovers their value.
  let act := (rightShift Q).row (r.fixed Q)
  let sw := (r.sweep Q).codRestrict _ (r.sweep_fixed Q)
  obtain ⟨s,hs⟩ := h.right (i := sw) (by
    intro x; obtain ⟨a,ha⟩ := e x.2
    exact ⟨a,Subtype.ext ha⟩)
  let j : (Q → r.fixed Q) →+ A :=
    { toFun := fun y ↦ ∑ g : Q, r g (s (y g⁻¹))
      map_zero' := by simp
      map_add' := by simp [Finset.sum_add_distrib] }
  have v : act.Sync (r.pre Q.subtype) j := fun g y ↦ by
    change ∑ k : Q, r k (s (act g y k⁻¹)) = r g (∑ k : Q, r k (s (y k⁻¹)))
    rw [map_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun k ↦ ?_)).symm
    rw [Equiv.coe_mulLeft, shift_apply, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
      Q.coe_mul, r.mul]
  refine Nat.card_le_card_of_injective _ (v.mono ord ((h.sub _).pi _) ?_)
  intro y hy hz
  have const (k : Q) : y k = y 1 := by
    have eq := congrFun (still_mem.mp hy k) 1
    rwa [shift_apply, one_mul] at eq
  have : j y = r.sweep Q (s (y 1)) := by
    rw [sweep_apply]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun x ↦ r k.val (s x)) (const _)
  funext k
  rw [const k,← hs (y 1)]
  exact Subtype.ext (this.symm.trans hz)

lemma Airy.contract (e : r.Airy Q) (ord : Nat.card Q = p) (h : Pale p A) [Fintype Q] :
    ∃ m : A →+ A, ∀ x, ∑ g : Q, r g (m (r (g.val)⁻¹ x)) = x := by
  obtain ⟨f,hf⟩ := h.left (r.fixed Q).subtype_injective
  exact breeze_contract (e.bij ord h hf)

lemma Airy.duet_left (e : r.Airy Q) (ord : Nat.card Q = p) (h : Pale p A) (s : Dance G B) :
    (r.duet s).Airy Q := by
  let _ := Fintype.ofFinite Q
  obtain ⟨m,hm⟩ := e.contract ord h
  intro f hf
  refine ⟨f.comp m,DFunLike.ext _ _ fun x ↦ ?_⟩
  rw [sweep_apply,AddMonoidHom.finsetSum_apply]
  calc
    _ = f (∑ g : Q, r g (m (r (g.val)⁻¹ x))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ ((duet_fix _ _).mp (hf _ g.2) _).symm
    _ = _ := by rw [hm]

lemma Airy.duet_right (e : s.Airy Q) (ord : Nat.card Q = p) (h : Pale p B) (r : Dance G A) :
    (r.duet s).Airy Q := by
  let _ := Fintype.ofFinite Q
  obtain ⟨m,hm⟩ := e.contract ord h
  intro f hf
  refine ⟨m.comp f,DFunLike.ext _ _ fun x ↦ ?_⟩
  rw [sweep_apply,AddMonoidHom.finsetSum_apply]
  refine Eq.trans ?_ (hm (f x))
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [duet_apply,AddMonoidHom.comp_apply,(duet_fix _ _).mp (hf _ (Q.inv_mem g.2))]

lemma Airy.push (e : r.Airy Q) (u : r.Sync s i) (bij : Bijective i) :
    s.Airy Q := by
  intro b hb
  obtain ⟨a,rfl⟩ := bij.surjective b
  obtain ⟨x,hx⟩ := e ((u.fixed_iff bij.injective Q _).mp hb)
  exact ⟨i x,by rw [← u.map_sweep,hx]⟩

lemma Airy.prod (e : r.Airy Q) (f : s.Airy Q) : (r.prod s).Airy Q := by
  rintro ⟨a,b⟩ h
  have ha : a ∈ r.fixed Q := fun k hk ↦ congrArg Prod.fst (h k hk)
  have hb : b ∈ s.fixed Q := fun k hk ↦ congrArg Prod.snd (h k hk)
  obtain ⟨x,hx⟩ := e ha
  obtain ⟨y,hy⟩ := f hb
  exact ⟨(x,y), by rw [product_sweep]; exact Prod.ext hx hy⟩

lemma airy_row {X : Type} (m : Move G X) (h : ∀ x, m.Free Q x) :
    (m.row A).Airy Q :=
  fun x hx ↦ ⟨_,m.sweep_slice Q x ((m.row_fixed Q x).mp hx) (fun x _ ↦ h x)⟩
