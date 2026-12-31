/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Noeth
import Mathlib.RingTheory.Localization.Defs

/-! # Maps on rings -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}

variable {H L : Type*} [Field H] [Field L]
variable {A B : Type*} [CommRing A] [CommRing B]

/-- Ring homomorphism on a span. -/
structure OnRing (R : Span F) (f : F → A) : Prop where
  box : Box R
  one : f 1 = 1
  add : ∀ ⦃x y⦄, x ∈ R → y ∈ R → f (x+y) = f x + f y
  mul : ∀ ⦃x y⦄, x ∈ R → y ∈ R → f (x*y) = f x * f y

lemma Box.onRing (r : Box R) {Φ : Type*} [FunLike Φ F A] [RingHomClass Φ F A] (f : Φ) :
    OnRing R (f : F → A) :=
  ⟨r,map_one f, fun _ _ _ _ => map_add .., fun _ _ _ _ => map_mul ..⟩

/-- View a subring of `r.ring` as a span in the ambient field. -/
lemma Box.subring_span (r : Box R) (T : Subring r.ring) :
    ∃ S : Span F, Box S ∧ ∀ x, x ∈ S ↔ ∃ hx : x ∈ R, (⟨x, hx⟩ : r.ring) ∈ T := by
  let ι := r.ring.subtype.comp T.subtype
  refine ⟨imageSpan ι, box_imageSpan ι, fun x => ?_⟩
  rw [mem_imageSpan]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val.property, a.property⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨⟨x, hx⟩, h⟩, rfl⟩

namespace OnRing
variable {u : F → A} (a : OnRing R u)
include a

lemma restrict (s : Box S) (le : S ≤ R) : OnRing S u :=
  ⟨s,a.one,fun _ _ x y => a.add (le x) (le y), fun _ _ x y => a.mul (le x) (le y)⟩

lemma zero : u 0 = 0 := by
  have h := a.add (zero_mem _) (zero_mem _)
  simpa [eq_comm] using h

lemma neg (hx : x ∈ R) : u (-x) = -u x := by
  rw [eq_neg_iff_add_eq_zero, ← a.add (neg_mem hx) hx, neg_add_cancel, a.zero]

lemma sub (hx : x ∈ R) (hy : y ∈ R) : u (x-y) = u x - u y := by
  rw [sub_eq_add_neg,a.add hx (neg_mem hy),a.neg hy, sub_eq_add_neg]

def hom : a.box.ring →+* A where
  toFun x := u x
  map_zero' := a.zero
  map_one' := a.one
  map_add' x y := a.add x.prop y.prop
  map_mul' x y := a.mul x.prop y.prop

lemma hom_apply (x : a.box.ring) : a.hom x = u x := rfl

lemma pow (hx : x ∈ R) (k : ℕ) : u (x ^ k) = u x ^ k :=
  map_pow a.hom ⟨x,hx⟩ k

lemma nat (k : ℕ) : u k = k := by
  have h := map_natCast a.hom k
  rw [hom_apply] at h
  simpa using h

lemma post (g : A →+* B) : OnRing R (fun x => g (u x)) where
  box := a.box
  one := by rw [a.one,map_one]
  add _ _ hx hy := by rw [a.add hx hy,map_add]
  mul _ _ hx hy := by rw [a.mul hx hy,map_mul]

lemma congr {v : F → A} (e : ∀ x ∈ R, v x = u x) : OnRing R v where
  box := a.box
  one := (e _ a.box.one_mem).trans a.one
  add _ _ hx hy := by rw [e _ (add_mem hx hy),e _ hx,e _ hy,a.add hx hy]
  mul _ _ hx hy := by rw [e _ (a.box.mul_mem hx hy),e _ hx,e _ hy,a.mul hx hy]

lemma equalizer {v : F → A} (b : OnRing R v) :
    ∃ S, Box S ∧ ∀ x, x ∈ S ↔ x ∈ R ∧ u x = v x := by
  simpa only [RingHom.mem_eqLocus, hom_apply, Subtype.coe_mk, exists_prop] using
    a.box.subring_span (a.hom.eqLocus b.hom)

end OnRing

lemma Box.flatten (r : Box R) (f : r.ring →+* A) :
    ∃ g, OnRing R g ∧ ∀ x (hx : x ∈ R), g x = f ⟨x,hx⟩ := by
  classical
  let g x := if h : x ∈ R then f ⟨x,h⟩ else 0
  have e x (hx : x ∈ R) : g x = f ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨g, ⟨r,(e _ r.one_mem).trans (map_one f),?_,?_⟩,e⟩
  · intro x y hx hy
    rw [e _ (add_mem hx hy), e _ hx, e _ hy, ← map_add]
    rfl
  · intro x y hx hy
    rw [e _ (r.mul_mem hx hy), e _ hx, e _ hy, ← map_mul]
    rfl

lemma OnRing.desc {u : F → A} {v : F → B}
    (a : OnRing R u) (onto : ∀ z, ∃ x ∈ R, u x = z)
    (b : OnRing R v) (h : ∀ x ∈ R, u x = 0 → v x = 0) :
    ∃ g : A →+* B, ∀ x ∈ R, g (u x) = v x := by
  have surj : Function.Surjective a.hom := by
    intro z
    obtain ⟨x, hx, e⟩ := onto z
    exact ⟨⟨x, hx⟩, e⟩
  have ker_le : RingHom.ker a.hom ≤ RingHom.ker b.hom :=
    fun x hx => RingHom.mem_ker.mpr (h x x.property (RingHom.mem_ker.mp hx))
  refine ⟨a.hom.liftOfSurjective surj ⟨b.hom, ker_le⟩, fun x hx => ?_⟩
  exact a.hom.liftOfSurjective_comp_apply surj ⟨b.hom, ker_le⟩ ⟨x, hx⟩

def send (u : F → H) (M : Span F) : Span H := hull (u '' M)
def pull (R : Span F) (u : F → H) (T : Span H) : Span F := hull {x | x ∈ R ∧ u x ∈ T}

variable {u : F → H} {D G : Span H} {b : H}

lemma mem_send (u : F → H) (hx : x ∈ M) : u x ∈ send u M := mem_hull ⟨x,hx,rfl⟩

lemma send_le : send u M ≤ G ↔ ∀ x ∈ M, u x ∈ G := by
  simp [send,hull_le]

lemma send_mono (u : F → H) (h : M ≤ N) : send u M ≤ send u N :=
  send_le.mpr fun _ hx => mem_send u (h hx)

namespace OnRing
variable (a : OnRing R u)
include a

lemma mem_pull : x ∈ pull R u D ↔ x ∈ R ∧ u x ∈ D :=
  ⟨hull_induction (p := fun x => x ∈ R ∧ u x ∈ D)
    ⟨zero_mem _,by rw [a.zero]; exact zero_mem _⟩
    (fun _ _ hx hy => ⟨sub_mem hx.1 hy.1, by rw [a.sub hx.1 hy.1]; exact sub_mem hx.2 hy.2⟩)
    (fun _ => id), fun h => mem_hull h⟩

lemma le_pull : M ≤ pull R u D ↔ M ≤ R ∧ send u M ≤ D :=
  ⟨fun h => ⟨fun _ hx => (a.mem_pull.mp (h hx)).1,
    send_le.mpr fun _ hx => (a.mem_pull.mp (h hx)).2⟩,
   fun ⟨h,g⟩ _ hx => a.mem_pull.mpr ⟨h hx,send_le.mp g _ hx⟩⟩

lemma send_mem (h : M ≤ R) : b ∈ send u M ↔ ∃ x ∈ M, u x = b := by
  refine ⟨hull_induction (p := fun b => ∃ x ∈ M, u x = b)
    ⟨0,zero_mem _,a.zero⟩ ?_ (fun _ => id), fun g => mem_hull g⟩
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ⟨x-y,sub_mem hx hy,a.sub (h hx) (h hy)⟩

lemma pull_send (h : M ≤ R) :
    pull R u (send u M) = M + pull R u 0 := by
  apply SetLike.ext
  intro x
  simp only [a.mem_pull,a.send_mem h,Span.mem_add_iff,Span.mem_zero]
  constructor
  · rintro ⟨hx,y,hy,e⟩
    exact ⟨y,hy,sub_mem hx (h hy), by rw [a.sub hx (h hy),e,sub_self]⟩
  · rintro ⟨y,hy,s,e⟩
    have hx : x ∈ R := by silk (F := F)
    rw [a.sub hx (h hy)] at e
    exact ⟨hx,y,hy,(sub_eq_zero.mp e).symm⟩

lemma send_pull (D : Span H) :
    send u (pull R u D) = send u R ⊓ D := by
  obtain ⟨le,w⟩ := a.le_pull.mp (le_refl (pull R u D))
  refine le_antisymm (le_inf (send_mono u le) w) (fun b hb => ?_)
  obtain ⟨g,t⟩ := Span.mem_inf.mp hb
  obtain ⟨x,hx,rfl⟩ := (a.send_mem le_rfl).mp g
  exact mem_send u (a.mem_pull.mpr ⟨hx,t⟩)

lemma send_hull {s : Set F} (le : s ⊆ R) : send u (hull s) = hull (u '' s) := by
  apply le_antisymm
  · exact (a.le_pull.mp (hull_le.mpr fun _ hx =>
      a.mem_pull.mpr ⟨le hx, mem_hull (s := u '' s) ⟨_,hx,rfl⟩⟩)).2
  · exact hull_mono (Set.image_mono fun _ hx => mem_hull hx)

lemma send_atom (hx : x ∈ R) : send u ⌜x⌝ = ⌜u x⌝ := by
  simpa only [Set.image_singleton,hull_singleton] using
    a.send_hull (Set.singleton_subset_iff.mpr hx)

lemma send_zero : send u 0 = 0 := by
  simpa [a.zero] using a.send_atom (zero_mem _)

lemma send_one : send u 1 = 1 := by
  simpa [a.one] using a.send_atom a.box.one_mem

lemma send_add (h : M ≤ R) (g : N ≤ R) : send u (M+N) = send u M + send u N := by
  apply le_antisymm _ (sup_le (send_mono u le_sup_left) (send_mono u le_sup_right))
  exact (a.le_pull.mp (sup_le (a.le_pull.mpr ⟨h,le_sup_left⟩)
    (a.le_pull.mpr ⟨g,le_sup_right⟩))).2

lemma send_mul (h : M ≤ R) (g : N ≤ R) : send u (M*N) = send u M * send u N := by
  apply le_antisymm
  · refine (a.le_pull.mp (Span.mul_le.mpr ?_)).2
    intro x y hx hy
    refine a.mem_pull.mpr ⟨a.box.mul_mem (h hx) (g hy),?_⟩
    rw [a.mul (h hx) (g hy)]
    exact Span.mul_mem (mem_send u hx) (mem_send u hy)
  · refine hull_mul_hull_le.mpr ?_
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    rw [← a.mul (h hx) (g hy)]
    exact mem_send u (Span.mul_mem hx hy)

lemma box_send : Box (send u R) :=
  ⟨a.send_one ▸ send_mono u a.box.one,
    (a.send_mul le_rfl le_rfl).ge.trans (send_mono u a.box.over)⟩

lemma pocket_send (p : Pocket R I) : Pocket (send u R) (send u I) :=
  ⟨(a.send_mul le_rfl p.le).ge.trans (send_mono u p.over),
   send_mono u p.le⟩

lemma pocket_pull (h : Over (send u R) D) : Pocket R (pull R u D) :=
  ⟨Span.mul_le.mpr fun _ _ hx hy =>
    let ⟨g,v⟩ := a.mem_pull.mp hy
    a.mem_pull.mpr ⟨a.box.mul_mem hx g,by rw [a.mul hx g]; exact h.mul_mem (mem_send u hx) v⟩,
   fun _ hx => (a.mem_pull.mp hx).1⟩

lemma box_pull (h : Box D) : Box (pull R u D) where
  one := Span.one_le.mpr (a.mem_pull.mpr ⟨a.box.one_mem,a.one.symm ▸ h.one_mem⟩)
  over := Span.mul_le.mpr fun _ _ hx hy =>
    let ⟨x,g⟩ := a.mem_pull.mp hx
    let ⟨y,v⟩ := a.mem_pull.mp hy
    a.mem_pull.mpr ⟨a.box.mul_mem x y,by rw [a.mul x y]; exact h.mul_mem g v⟩

lemma prime_pull (p : PrimeAt D G) (le : send u R ≤ D) :
    PrimeAt R (pull R u G) where
  box := a.box
  pocket := a.pocket_pull (by silk only [p,le])
  proper := fun h =>
    let ⟨_,w⟩ := a.mem_pull.mp (Span.one_le.mp h)
    p.proper (Span.one_le.mpr (a.one ▸ w))
  prime _ _ hx hy w := by
    have v := (a.mem_pull.mp w).2
    rw [a.mul hx hy] at v
    exact (p.prime (le (mem_send u hx)) (le (mem_send u hy)) v).imp
      (fun g => a.mem_pull.mpr ⟨hx,g⟩) (fun g => a.mem_pull.mpr ⟨hy,g⟩)

lemma prime_ker : PrimeAt R (pull R u 0) := a.prime_pull a.box_send.zero_prime le_rfl

lemma fg (h : FG M N) (m : 1 ≤ M) (hm : M ≤ R) (hn : N ≤ R) :
    FG (send u M) (send u N) := by
  obtain ⟨s,rfl⟩ := h
  have le : hull (s : Set F) ≤ R := by silk only [m,hn]
  rw [a.send_mul hm le,a.send_hull (fun _ hx => le (mem_hull hx))]
  exact FG.hull _ (s.finite_toSet.image u)

lemma noeth_send (h : Noeth R R) : Noeth (send u R) (send u R) where
  over := a.box_send.over
  small D d le := by
    have p := a.pocket_pull d
    have g := a.fg (h.small p.over p.le) a.box.one le_rfl p.le
    rwa [a.send_pull,inf_eq_right.mpr le] at g

lemma unit_send (h : UnitAt R x) : UnitAt (send u R) (u x) := by
  have e := a.mul h.mem h.inv_mem
  rw [mul_inv_cancel₀ h.ne,a.one] at e
  silk only [mem_send u h.mem,mem_send u h.inv_mem,e]

lemma inv (h : UnitAt R x) : u (x⁻¹) = (u x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← a.mul h.mem h.inv_mem,mul_inv_cancel₀ h.ne,a.one])

lemma safe_send (s : Safe R) : Safe (send u R) := by
  refine ⟨a.box_send,fun b hb => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (a.send_mem le_rfl).mp hb
  by_cases n : x = 0
  · rw [n,a.zero,inv_zero]; exact zero_mem _
  exact (a.unit_send ⟨n,hx,s.inv hx⟩).inv_mem

lemma compose {v : H → A} (b : OnRing D v) (le : send u R ≤ D) :
    OnRing R (v ∘ u) := by
  refine ⟨a.box,?_,?_,?_⟩ <;> simp only [Function.comp_apply]
  · rw [a.one,b.one]
  · intro _ _ x y
    rw [a.add x y,b.add (le (mem_send u x)) (le (mem_send u y))]
  · intro _ _ x y
    rw [a.mul x y,b.mul (le (mem_send u x)) (le (mem_send u y))]

lemma extend_den {s : Set F} (d : Denom R s) (nz : ∀ x ∈ s, u x ≠ 0) :
    ∃ v, OnRing (den R s) v ∧ ∀ x ∈ R, v x = u x := by
  let D : Submonoid a.box.ring := {
    carrier := {x | (x : F) ∈ s}
    one_mem' := d.one
    mul_mem' := fun hx hy => d.mul hx hy
  }
  have le : a.box.ring ≤ d.box_den.ring := d.le_den
  let _ := (Subring.inclusion le).toAlgebra
  -- The inclusion is injective. Each element of den R s has a denominator in D.
  have : IsLocalization D d.box_den.ring := by
    refine (isLocalization_iff D d.box_den.ring).mpr ⟨?_, ?_, ?_⟩
    · intro y
      have hy : y.val.val ∈ s := y.property
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, (d.unit hy).inv_mem⟩, ?_⟩
      exact Subtype.ext (mul_inv_cancel₀ (d.ne hy))
    · intro z
      obtain ⟨t, ht, htz⟩ := (d.mem (x := z.val)).mp z.property
      refine ⟨(⟨t * z.val, htz⟩, ⟨⟨t, d.le ht⟩, ht⟩), ?_⟩
      exact Subtype.ext (mul_comm z.val t)
    · intro x y e
      exact ⟨1, congrArg (1 * ·) (Subring.inclusion_injective le e)⟩
  have units (y : D) : IsUnit (a.hom y) := isUnit_iff_ne_zero.mpr (nz y.val.val y.property)
  obtain ⟨v, hv, agree⟩ := d.box_den.flatten (IsLocalization.lift (S := d.box_den.ring) units)
  refine ⟨v, hv, fun x hx => ?_⟩
  rw [agree x (d.le_den hx)]
  exact IsLocalization.lift_eq (S := d.box_den.ring) units ⟨x, hx⟩

end OnRing
end OAI.NumberTheory.RankCircuits.XL.Silk
