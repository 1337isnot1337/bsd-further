/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Module.SnakeLemma

/-!
# Elementary Čech cohomology: complex API

Nonnegative cochain complexes and their cohomology. We need semilinear maps
between complexes over *different* rings. Keep cohomology representation
irrelevant for clients via an API of cocycle representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open Function

universe u

structure Cx (R : Type) [CommRing R] where
  obj : ℕ → Type u
  [add : ∀ n, AddCommGroup (obj n)]
  [mod : ∀ n, Module R (obj n)]
  d : ∀ n, obj n →ₗ[R] obj (n+1)
  dd : ∀ {n} (x : obj n), d _ (d _ x) = 0

attribute [instance] Cx.add Cx.mod
attribute [simp] Cx.dd

namespace Cx

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (A : Cx.{u} R)

abbrev Z (n : ℕ) := (A.d n).ker

def cob (n : ℕ) : Submodule R (A.Z n) :=
  match n with
  | 0 => ⊥
  | m + 1 => (LinearMap.range (A.d m)).comap (A.Z _).subtype

/-- Cohomology group. -/
def H (n : ℕ) := A.Z n ⧸ A.cob n

instance (n : ℕ) : AddCommGroup (A.H n) := by unfold H; infer_instance
instance (n : ℕ) : Module R (A.H n) := Submodule.Quotient.module _

def cl (n : ℕ) : A.Z n →ₗ[R] A.H n := (A.cob n).mkQ

lemma cl_surj (n : ℕ) : Surjective (A.cl n) :=
  (A.cob n).mkQ_surjective

lemma cl_zero_iff (x : A.Z 0) : A.cl 0 x = 0 ↔ x.1 = 0 :=
  (Submodule.Quotient.mk_eq_zero (A.cob 0)).trans ((Submodule.mem_bot R).trans Subtype.ext_iff)

lemma cl_succ_zero_iff {n : ℕ} (x : A.Z (n+1)) :
    A.cl _ x = 0 ↔ ∃ y, A.d n y = x.1 :=
  Submodule.Quotient.mk_eq_zero (A.cob _)

/-- The differential with codomain restricted to cocycles. -/
def diffZ (n : ℕ) : A.obj n →ₗ[R] A.Z (n + 1) :=
  (A.d n).codRestrict _ (fun x => A.dd x)

lemma exact_diffZ (n : ℕ) : Exact (A.Z n).subtype (A.diffZ n) :=
  (A.Z (n + 1)).subtype_injective.comp_exact_iff_exact.mp
    (LinearMap.exact_subtype_ker_map (A.d n))

lemma exact_cl (n : ℕ) : Exact (A.diffZ n) (A.cl (n + 1)) := by
  intro x
  rw [cl_succ_zero_iff]
  constructor
  · rintro ⟨y, h⟩
    exact ⟨y, Subtype.ext h⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

lemma cl_zero_inj : Injective (A.cl 0) :=
  (injective_iff_map_eq_zero _).2 fun _ h ↦ Subtype.ext ((A.cl_zero_iff _).mp h)

lemma vanish_iff_succ (n : ℕ) :
    Subsingleton (A.H (n+1)) ↔ Function.Exact (A.d n) (A.d (n+1)) := by
  constructor
  · intro h x
    refine ⟨fun hx ↦ (A.cl_succ_zero_iff ⟨x,hx⟩).mp (Subsingleton.elim _ _), ?_⟩
    rintro ⟨y,rfl⟩
    exact A.dd y
  · intro h
    have hz (x : A.H (n+1)) : x = 0 := by
      obtain ⟨y,rfl⟩ := A.cl_surj _ x
      exact (A.cl_succ_zero_iff y).mpr ((h y).mp y.2)
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

@[ext]
structure Map (A : Cx.{u} R) (φ : R →+* S) (B : Cx.{u} S) where
  f : ∀ n, A.obj n →ₛₗ[φ] B.obj n
  commute : ∀ {n} (x : A.obj n), B.d n (f n x) = f _ (A.d n x)

abbrev Hom (A B : Cx.{u} R) := A.Map (RingHom.id R) B

namespace Map

variable {A}
variable {B : Cx.{u} S} {C : Cx.{u} T} {φ : R →+* S} {ψ : S →+* T}

def id (A : Cx.{u} R) : A.Hom A where
  f _ := LinearMap.id
  commute _ := rfl

def seq (a : A.Map φ B) (b : B.Map ψ C) : A.Map (ψ.comp φ) C where
  f n := { toFun := fun x ↦ b.f n (a.f n x), map_add' := by simp, map_smul' := by simp }
  commute x := by
    change C.d _ (b.f _ (a.f _ x)) = _
    rw [b.commute, a.commute]
    rfl

@[simp] lemma id_f (n) (x : A.obj n) : (id A).f n x = x := rfl
@[simp] lemma seq_f (a : A.Map φ B) (b : B.Map ψ C) (n) (x : A.obj n) :
    (a.seq b).f n x = b.f n (a.f n x) := rfl

variable (a : A.Map φ B)

lemma cocycle {n} {x : A.obj n} (h : A.d n x = 0) : B.d n (a.f n x) = 0 := by
  rw [a.commute,h,map_zero]

def z (n : ℕ) : A.Z n →ₛₗ[φ] B.Z n :=
  (((a.f n).comp (A.Z n).subtype)).codRestrict (B.Z n) fun x ↦ a.cocycle x.2

@[simp] lemma z_val {n} (x : A.Z n) : (a.z n x).val = a.f n x := rfl

def h (n : ℕ) : A.H n →ₛₗ[φ] B.H n :=
  (A.cob n).mapQ (B.cob n) (a.z n) (by
    cases n with
    | zero => exact bot_le
    | succ n =>
      intro x hx
      change ∃ y, A.d n y = x.1 at hx
      obtain ⟨y, hy⟩ := hx
      exact show ∃ y', B.d n y' = a.f _ x from ⟨_, (a.commute y).trans (by rw [hy])⟩)

lemma h_cl {n} (x : A.Z n) :
    a.h n (A.cl n x) = B.cl n (a.z n x) := rfl

@[simp] lemma id_h (n) (x : A.H n) : (id A).h n x = x := by
  obtain ⟨y,rfl⟩ := A.cl_surj _ x
  rfl

@[simp] lemma seq_h (b : B.Map ψ C) (n) (x : A.H n) :
    (a.seq b).h n x = b.h n (a.h n x) := by
  obtain ⟨y,rfl⟩ := A.cl_surj _ x
  rfl

variable {a} {b c : A.Map φ B}

lemma h_smul {n} {r : S}
    (he : ∀ x, a.f n x = r • b.f n x) (x : A.H n) :
    a.h n x = r • b.h n x := by
  obtain ⟨y,rfl⟩ := A.cl_surj _ x
  rw [h_cl,h_cl,←map_smul]
  exact congrArg _ (Subtype.ext (he y))

lemma h_zero {n}
    (he : ∀ x, a.f n x = 0) (x : A.H n) : a.h n x = 0 := by
  obtain ⟨y,rfl⟩ := A.cl_surj _ x
  rw [h_cl,show a.z n y = 0 from Subtype.ext (he y),map_zero]

/-- A termwise surjection lifts coboundaries by lifting their primitives. -/
lemma liftCob (a : A.Map φ B) (ha : ∀ n, Surjective (a.f n))
    {n} (y : B.Z n) (hy : B.cl n y = 0) :
    ∃ x : A.Z n, a.z n x = y ∧ A.cl n x = 0 := by
  cases n with
  | zero =>
    have h : y = 0 := B.cl_zero_inj (hy.trans (map_zero _).symm)
    exact ⟨0, (map_zero _).trans h.symm, map_zero _⟩
  | succ n =>
    obtain ⟨z, rfl⟩ := (B.exact_cl n y).mp hy
    obtain ⟨x, rfl⟩ := ha n z
    exact ⟨A.diffZ n x, Subtype.ext (a.commute x).symm, (A.exact_cl n).apply_apply_eq_zero x⟩

/-- For a termwise surjection, choose a representative of a class whose image
is the prescribed representative of its image class. -/
lemma liftClass (a : A.Map φ B) (ha : ∀ n, Surjective (a.f n))
    {n} (x : A.H n) (y : B.Z n) (h : a.h n x = B.cl n y) :
    ∃ z : A.Z n, A.cl n z = x ∧ a.z n z = y := by
  obtain ⟨z, rfl⟩ := A.cl_surj n x
  rw [h_cl, ← sub_eq_zero, ← map_sub] at h
  obtain ⟨s, hs, hs0⟩ := a.liftCob ha _ h
  refine ⟨z - s, ?_, ?_⟩
  · rw [map_sub, hs0, sub_zero]
  · rw [map_sub, hs, sub_sub_cancel]

lemma h_bijective (ha : ∀ n, Bijective (a.f n)) (n) : Bijective (a.h n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨z, rfl, hz⟩ := a.liftClass (fun j => (ha j).2) x 0 (hx.trans (map_zero _).symm)
    have h : z = 0 := Subtype.ext ((ha n).1 ((congrArg Subtype.val hz).trans (map_zero _).symm))
    rw [h, map_zero]
  · intro y
    obtain ⟨z,rfl⟩ := B.cl_surj _ y
    obtain ⟨x,h⟩ := (ha _).2 z.val
    have hz : B.d _ z.val = 0 := z.2
    have hx : A.d _ x = 0 := (ha _).1 (by rw [←a.commute,h,map_zero,hz])
    exact ⟨A.cl _ ⟨x,hx⟩,by rw [h_cl,show a.z _ ⟨x,hx⟩ = z from Subtype.ext h]⟩

end Map

variable {A}
variable {B C : Cx.{u} R} {i : A.Hom B} {p : B.Hom C}

/-- Termwise short exact. -/
structure SES (i : A.Hom B) (p : B.Hom C) : Prop where
  inj : ∀ n, Injective (i.f n)
  ex : ∀ n, Function.Exact (i.f n) (p.f n)
  surj : ∀ n, Surjective (p.f n)

namespace SES

variable (E : SES i p) {n : ℕ}
include E

lemma comp (x : A.obj n) : p.f n (i.f n x) = 0 :=
  (E.ex n _).mpr ⟨_,rfl⟩

lemma liftZ (y : B.Z n) (h : p.f _ y.val = 0) : ∃ x : A.Z n, i.z _ x = y := by
  obtain ⟨x,hx⟩ := (E.ex _ _).mp h
  have : A.d n x = 0 := E.inj _ (by rw [←i.commute,hx,map_zero]; exact y.2)
  exact ⟨⟨x,this⟩,Subtype.ext hx⟩

lemma exStepZ (c : C.Z n) :
    ∃ b : B.obj n, ∃ a : A.Z (n+1), p.f n b = c ∧ i.f _ a = B.d _ b := by
  obtain ⟨b,hb⟩ := E.surj n c
  have hb' : p.f _ (B.d n b) = 0 := by rw [←p.commute,hb]; exact c.2
  obtain ⟨a,ha⟩ := E.liftZ (n:=n+1) ⟨B.d _ b,B.dd _⟩ hb'
  exact ⟨b,a,hb,congrArg Subtype.val ha⟩

lemma exact_z (n : ℕ) : Exact (i.z n) (p.z n) := by
  intro b
  constructor
  · intro h
    exact E.liftZ b (congrArg Subtype.val h)
  · rintro ⟨a, rfl⟩
    exact Subtype.ext (E.comp a.val)

/-- Apply the snake lemma from the row of degree `n` cochains to the row of
degree `n + 1` cocycles. The kernel on the right is `C.Z n` and the cokernel
on the left is `A.H (n + 1)`. -/
def deltaZ (n : ℕ) : C.Z n →ₗ[R] A.H (n + 1) :=
  SnakeLemma.δ' (A.diffZ n) (B.diffZ n) (C.diffZ n)
    (i.f n) (p.f n) (E.ex n)
    (i.z (n + 1)) (p.z (n + 1)) (E.exact_z (n + 1))
    (LinearMap.ext fun x => Subtype.ext (i.commute x).symm)
    (LinearMap.ext fun x => Subtype.ext (p.commute x).symm)
    (C.Z n).subtype (C.exact_diffZ n) (A.cl (n + 1)) (A.exact_cl n)
    (E.surj n) (fun _ _ h => Subtype.ext (E.inj _ (congrArg Subtype.val h)))

lemma exact_deltaZ (n : ℕ) : Exact (p.z n) (E.deltaZ n) := by
  unfold deltaZ
  apply SnakeLemma.exact_δ'_right (ι₂ := (B.Z n).subtype)
  · exact B.exact_diffZ n
  · rfl
  · exact (C.Z n).subtype_injective

/-- The connecting map descends to cohomology since every coboundary lifts. -/
def delta (n : ℕ) : C.H n →ₗ[R] A.H (n + 1) :=
  (C.cob n).liftQ (E.deltaZ n) (by
    intro c hc
    obtain ⟨b, rfl, _⟩ := p.liftCob E.surj c ((Submodule.Quotient.mk_eq_zero _).mpr hc)
    exact (E.exact_deltaZ n).apply_apply_eq_zero b)

lemma delta_cl (c : C.Z n) (b : B.obj n) (a : A.Z (n+1))
    (hb : p.f _ b = c) (ha : i.f _ a = B.d _ b) :
    E.delta n (C.cl _ c) = A.cl _ a := by
  change E.deltaZ n c = _
  unfold deltaZ
  apply SnakeLemma.δ'_eq (y := b) (z := a)
  · exact hb
  · exact Subtype.ext ha

lemma exact_b (n : ℕ) : Function.Exact (i.h n) (p.h n) := by
  intro y
  constructor
  · intro hy
    obtain ⟨b, rfl, hb⟩ := p.liftClass E.surj y 0 (hy.trans (map_zero _).symm)
    obtain ⟨a, rfl⟩ := (E.exact_z n b).mp hb
    exact ⟨A.cl n a, i.h_cl a⟩
  · rintro ⟨x,rfl⟩
    rw [←Map.seq_h]
    exact Map.h_zero (E.comp) x

lemma exact_c (n : ℕ) : Function.Exact (p.h n) (E.delta n) := by
  intro z
  constructor
  · intro hz
    obtain ⟨c, rfl⟩ := C.cl_surj _ z
    obtain ⟨b, rfl⟩ := (E.exact_deltaZ n c).mp hz
    exact ⟨B.cl n b, p.h_cl b⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨b, rfl⟩ := B.cl_surj _ y
    exact (E.exact_deltaZ n).apply_apply_eq_zero b

lemma exact_a (n : ℕ) : Function.Exact (E.delta n) (i.h (n+1)) := by
  apply (C.cl_surj n).comp_exact_iff_exact.mp
  change Exact (E.deltaZ n) (i.h (n + 1))
  unfold deltaZ
  apply SnakeLemma.exact_δ'_left (π₂ := B.cl (n + 1))
  · exact B.exact_cl n
  · exact LinearMap.ext fun a => i.h_cl a
  · exact A.cl_surj _

lemma inj_zero : Injective (i.h 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a,rfl⟩ := A.cl_surj _ x
  rw [Map.h_cl,cl_zero_iff,Map.z_val] at hx
  rw [cl_zero_iff]
  exact E.inj _ (hx.trans (map_zero _).symm)

lemma natural {A' B' C' : Cx.{u} S} {i' : A'.Hom B'} {p' : B'.Hom C'} (E' : SES i' p')
    {φ : R →+* S} (f : A.Map φ A') (g : B.Map φ B') (h : C.Map φ C')
    (hi : ∀ n a, g.f n (i.f _ a) = i'.f _ (f.f _ a))
    (hp : ∀ n b, h.f n (p.f _ b) = p'.f _ (g.f _ b))
    (z : C.H n) :
    E'.delta n (h.h n z) = f.h _ (E.delta n z) := by
  obtain ⟨c,rfl⟩ := C.cl_surj _ z
  obtain ⟨b,a,hb,ha⟩ := E.exStepZ c
  rw [E.delta_cl c b a hb ha,Map.h_cl,Map.h_cl]
  apply E'.delta_cl _ (g.f _ b)
  · rw [Map.z_val,←hb,hp]
  · rw [Map.z_val,g.commute,←ha,hi]

end SES

/-! ## Mayer-Vietoris squares -/

variable {D : Cx.{u} R}

structure MV (f : A.Hom B) (g : A.Hom C) (h : B.Hom D) (k : C.Hom D) : Prop where
  comm : ∀ {n} (a : A.obj n), h.f n (f.f n a) = k.f n (g.f n a)
  uniq : ∀ {n} {a a' : A.obj n}, f.f n a = f.f n a' → g.f n a = g.f n a' → a = a'
  glue : ∀ {n} (b : B.obj n) (c : C.obj n), h.f n b = k.f n c → ∃ a, f.f n a = b ∧ g.f n a = c
  surj : ∀ n, Surjective (k.f n)

namespace MV

variable {f : A.Hom B} {g : A.Hom C} {h : B.Hom D} {k : C.Hom D}
variable (m : MV f g h k)
include m

/-- Choose representatives that agree on the overlap, then glue them as cochains. -/
lemma glue_h {n} (b : B.H n) (c : C.H n) (e : h.h n b = k.h n c) :
    ∃ a, f.h n a = b ∧ g.h n a = c := by
  obtain ⟨b, rfl⟩ := B.cl_surj n b
  obtain ⟨c, rfl, hc⟩ := k.liftClass m.surj c (h.z n b) e.symm
  obtain ⟨a, ha, ha'⟩ := m.glue b.val c.val (congrArg Subtype.val hc.symm)
  have hz : A.d n a = 0 := by
    apply m.uniq
    · rw [← f.commute, ha, map_zero]
      exact b.property
    · rw [← g.commute, ha', map_zero]
      exact c.property
  refine ⟨A.cl n ⟨a, hz⟩, ?_, ?_⟩
  · exact congrArg (B.cl n) (Subtype.ext ha)
  · exact congrArg (C.cl n) (Subtype.ext ha')

lemma comm_h {n} (a : A.H n) : h.h n (f.h n a) = k.h n (g.h n a) := by
  obtain ⟨a,rfl⟩ := A.cl_surj _ a
  simp only [Map.h_cl]
  exact congrArg _ (Subtype.ext (m.comm a.val))

/-- If classes lift along `k` in degree `n`, then two local primitives
in degree `n` can be made to agree by subtracting a cocycle. -/
lemma eq_zero_of_restrictions {n} (hk : Surjective (k.h n)) (x : A.H (n + 1))
    (hb : f.h _ x = 0) (hc : g.h _ x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := A.cl_surj _ x
  rw [Map.h_cl, cl_succ_zero_iff, Map.z_val] at hb hc
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  -- The difference of the two primitives is a cocycle on the overlap.
  have hd : D.d n (k.f n c - h.f n b) = 0 := by
    rw [map_sub, k.commute, h.commute, hb, hc, m.comm, sub_self]
  let d : D.Z n := ⟨_, hd⟩
  obtain ⟨y, hy⟩ := hk (D.cl n d)
  obtain ⟨z, _, hz⟩ := k.liftClass m.surj y d hy
  have he : h.f n b = k.f n (c - z.val) := by
    rw [map_sub, show k.f n z.val = k.f n c - h.f n b from congrArg Subtype.val hz,
      sub_sub_cancel]
  obtain ⟨t, ht, ht'⟩ := m.glue b _ he
  apply (A.cl_succ_zero_iff a).mpr
  refine ⟨t, m.uniq ?_ ?_⟩
  · rw [← f.commute, ht, hb]
  · rw [← g.commute, ht', map_sub, show C.d n z.val = 0 from z.property, sub_zero, hc]

lemma vanish_succ (n) [Subsingleton (D.H n)] [Subsingleton (B.H (n+1))]
    [Subsingleton (C.H (n+1))] : Subsingleton (A.H (n+1)) := by
  have hk : Surjective (k.h n) := fun _ => ⟨0, Subsingleton.elim ..⟩
  have zero (x : A.H (n + 1)) : x = 0 :=
    m.eq_zero_of_restrictions hk x (Subsingleton.elim ..) (Subsingleton.elim ..)
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

lemma bijective_of_right (hk : ∀ n, Bijective (k.h n)) (n) : Bijective (f.h n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hc : g.h _ x = 0 := (hk _).1 (by rw [←m.comm_h,hx,map_zero,map_zero])
    cases n with
    | zero =>
      obtain ⟨a, rfl⟩ := A.cl_surj 0 x
      rw [Map.h_cl, cl_zero_iff, Map.z_val] at hx hc
      rw [cl_zero_iff]
      exact m.uniq (hx.trans (map_zero _).symm) (hc.trans (map_zero _).symm)
    | succ n => exact m.eq_zero_of_restrictions (hk n).2 x hx hc
  · intro y
    obtain ⟨c,hc⟩ := (hk _).2 (h.h n y)
    obtain ⟨a,ha,-⟩ := m.glue_h y c hc.symm
    exact ⟨a,ha⟩

end MV

end Cx

end OAI.NumberTheory.BSD.RADCOM.AG
