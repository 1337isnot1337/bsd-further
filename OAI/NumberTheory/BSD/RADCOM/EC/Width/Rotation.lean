/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.OptI
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Canon
import Mathlib.Algebra.Group.Pi.Units

/-!
# Rotations (minus one and the Gaussian i)

On raw coordinates we fix x and y, rotate z, then normalize.
We also have to identify the theta lines: the iso factor is
the normalizing unit (indeed one at the origin).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space CategoryTheory

/-- Restricted rotation (only fourth roots needed). -/
@[ext]
structure Rot (E : Curve) (A : Type) [CommRing A] where
  val : A
  pow_four : val ^ 4 = 1
  sq_b : (E.b : A) * val ^ 2 = E.b

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B]

namespace Rot

instance : One (Rot E A) := ⟨⟨1, one_pow _, by simp⟩⟩

instance : Neg (Rot E A) :=
  ⟨fun u => ⟨-u.val, by rw [show (-u.val)^4 = u.val^4 by ring, u.pow_four], by simpa using u.sq_b⟩⟩

instance : Mul (Rot E A) where
  mul u v := ⟨u.val * v.val,
    by rw [mul_pow, u.pow_four, v.pow_four, one_mul],
    by rw [mul_pow, ← mul_assoc, u.sq_b, v.sq_b]⟩

def gauss (i : RootI A) : Rot aux A := ⟨i.val, i.pow_four, by simp [aux]⟩

variable (u v : Rot E A)

@[simp] theorem val_one : (1 : Rot E A).val = 1 := rfl

@[simp] theorem val_neg : (-u).val = -u.val := rfl

@[simp] theorem val_mul : (u * v).val = u.val * v.val := rfl

@[simp] theorem val_gauss (i : RootI A) : (gauss i).val = i.val := rfl

theorem isUnit : IsUnit u.val :=
  IsUnit.of_mul_eq_one (u.val ^ 3) (by rw [← pow_succ', u.pow_four])

theorem pow_six : u.val ^ 6 = u.val ^ 2 := by
  rw [show 6 = 4 + 2 from rfl, pow_add, u.pow_four, one_mul]

def map (f : A →+* B) : Rot E B :=
  ⟨f u.val, by rw [← map_pow, u.pow_four, map_one],
    by simpa using congrArg f u.sq_b⟩

@[simp] theorem val_map (f : A →+* B) : (u.map f).val = f u.val := rfl

@[simp] theorem one_map (f : A →+* B) : (1 : Rot E A).map f = 1 := by ext; simp

@[simp] theorem neg_map (f : A →+* B) : (-u).map f = -(u.map f) := by ext; simp

@[simps!]
def raw (p : Raw A) : Raw A := ⟨p.x, p.y, p.z * u.val⟩

theorem raw_eqn (P : E.Proj A) :
    P.y ^ 2 = P.x ^ 3 + E.a * P.x * (P.z * u.val)^4 + E.b * (P.z * u.val)^6 := by
  rw [mul_pow, mul_pow, u.pow_four, mul_one, u.pow_six, mul_comm (P.z ^ 6),
      ← mul_assoc, u.sq_b]
  exact P.eqn

theorem raw_scale (p : Raw A) (a : A) : u.raw (p.scale a) = (u.raw p).scale a :=
  Raw.ext rfl rfl (mul_right_comm _ _ _)

theorem raw_map (p : Raw A) (f : A →+* B) :
    (u.map f).raw (p.map f) = (u.raw p).map f :=
  Raw.ext rfl rfl (_root_.map_mul f p.z u.val).symm

theorem raw_raw (p : Raw A) : v.raw (u.raw p) = (u * v).raw p :=
  Raw.ext rfl rfl (mul_assoc ..)

variable (P : E.Proj A)

open scoped Classical in
def factor : A := if IsUnit P.z then u.val else 1

theorem factor_pow_four : u.factor P ^ 4 = 1 := by
  unfold factor
  split
  · exact u.pow_four
  · exact one_pow _

theorem factor_isUnit : IsUnit (u.factor P) :=
  IsUnit.of_mul_eq_one (u.factor P ^ 3) (by rw [← pow_succ', factor_pow_four])

/-- On the affine chart undo the rotation of z by weighted scaling.
Near the origin x and y already have the required normalization.
In both cases the inverse of the factor is its cube. -/
def proj : E.Proj A where
  toRaw := (u.raw P.toRaw).scale (u.factor P ^ 3)
  eqn := by
    have h : (u.raw P.toRaw).Good E :=
      ⟨u.raw_eqn P, P.good.prim.mul_right (coprime_left u.isUnit).symm⟩
    exact h.eqn_scale _
  normal := by
    by_cases h : IsUnit P.z
    · left
      rw [Raw.scale_z, raw_z, factor, ite_eq_left h, P.z_eq_one h, one_mul, ← pow_succ', u.pow_four]
    · rw [factor, ite_eq_right h, one_pow, Raw.scale_one]
      exact .inr ⟨fun hu => h (isUnit_of_mul_isUnit_left hu), P.near h⟩

theorem spec : u.raw P.toRaw = (u.proj P).scale (u.factor P) := by
  change _ = ((u.raw P.toRaw).scale (u.factor P ^ 3)).scale (u.factor P)
  rw [Raw.scale_scale, ← pow_succ, factor_pow_four, Raw.scale_one]

theorem proj_near (h : ¬ IsUnit P.z) : (u.proj P).toRaw = u.raw P.toRaw := by
  change (u.raw P.toRaw).scale (u.factor P ^ 3) = _
  rw [factor, ite_eq_right h, one_pow, Raw.scale_one]

@[simp] theorem proj_zero [IsLocalRing A] : u.proj 0 = 0 := by
  rw [← Proj.z_eq_zero, proj_near _ _ (by simp)]
  simp

@[simp] theorem factor_zero [IsLocalRing A] : u.factor 0 = 1 := by simp [factor]

@[simp] theorem neg_one_proj : (-1 : Rot E A).proj P = -P := by
  apply Proj.toRaw_injective
  by_cases h : IsUnit P.z
  · rw [P.toRaw_neg_of_isUnit h]
    simp [proj, factor, h, Raw.scale, raw, pow_succ]
  · rw [P.toRaw_neg_of_nonunit h, proj_near _ _ h]
    simp [raw]

theorem proj_proj : v.proj (u.proj P) = (u * v).proj P := by
  refine (Proj.scale_unique (((v.factor_isUnit (u.proj P)).mul (u.factor_isUnit P)))
    ((u * v).factor_isUnit P) ?_).1
  rw [← Raw.scale_scale, ← spec, ← raw_scale, ← spec, raw_raw, spec]

/-- Compare the two normalizations after mapping a raw rotation identity.
A single point and a family of points over a product ring use the same law. -/
private theorem map_normalize (f : A →+* B)
    {p q : Raw A} {a : A} (ha : IsUnit a) (h : u.raw p = q.scale a)
    {P Q : E.Proj B} {b c : Bˣ} (hp : p.map f = P.scale b) (hq : q.map f = Q.scale c) :
    (u.map f).proj P = Q ∧ (u.map f).factor P * (b : B) = (c : B) * f a := by
  refine Proj.scale_unique (((u.map f).factor_isUnit P).mul b.isUnit)
    (c.isUnit.mul (ha.map f)) ?_
  rw [← Raw.scale_scale, ← spec, ← raw_scale, ← hp, raw_map, h, Raw.map_scale, hq,
    Raw.scale_scale]

theorem proj_map [IsLocalRing B] (f : A →+* B) :
    (u.map f).proj (P.map f) = (u.proj P).map f :=
  (u.map_normalize f (u.factor_isUnit P) (u.spec P) (P.map_spec f) ((u.proj P).map_spec f)).1

abbrev over (R : LR A) : Rot E R := u.map (algebraMap A R)

theorem grid {ι : Type} {R : ι → LR A} {S : LR A}
    (g : Grid R S) (x : ∀ i, E.Proj (R i)) :
    let y := fun i => (u.over (R i)).proj (x i)
    (u.over S).proj (Proj.grid g x) = Proj.grid g y ∧
    (u.over S).factor (Proj.grid g x) * (Proj.gridFactor g x : S) =
      (Proj.gridFactor g y : S) * g (fun i => (u.over (R i)).factor (x i)) := by
  intro y
  let b := fun i => (u.over (R i)).factor (x i)
  have hb : IsUnit b := Pi.isUnit_iff.mpr fun i => (u.over (R i)).factor_isUnit (x i)
  let w := u.map (algebraMap A (∀ i, R i))
  have hw : u.over S = w.map g.toRingHom := Rot.ext (g.commutes u.val).symm
  have hx : w.raw (Proj.rawPi x) = (Proj.rawPi y).scale b :=
    Raw.ext (funext fun i => congrArg Raw.x ((u.over (R i)).spec (x i)))
      (funext fun i => congrArg Raw.y ((u.over (R i)).spec (x i)))
      (funext fun i => congrArg Raw.z ((u.over (R i)).spec (x i)))
  rw [hw]
  exact w.map_normalize g.toRingHom hb hx (Proj.grid_spec g x) (Proj.grid_spec g y)

/-- Rotation as morphism. -/
def hom : E.X A ⟶ E.X A where
  app {R} := (u.over R).proj
  natural g x := (u.grid g x).1

@[simp] theorem hom_apply {R} (x : E.X A R) : u.hom x = (u.over R).proj x := rfl

theorem neg_one_hom_apply {R} (x : E.X A R) :
    (-1 : Rot E A).hom x = -x := by
  rw [hom_apply, over, neg_map, one_map, neg_one_proj]

/-- Normalizing factor function. -/
def mult : (E.X A).Fn := fun R x => (u.over R).factor x

theorem rigid_mult :
    (E.theta A - (E.theta A).pull u.hom).Rigid (E.origin A) u.mult := by
  refine ⟨?_, (Fn.isUnit_iff _).mpr fun x => factor_isUnit _ x,
    Fn.ext _ _ fun _ => factor_zero _⟩
  intro S t
  let a := Proj.gridFactor t.grid t.x
  let b := Proj.gridFactor t.grid (fun i => u.hom (t.x i))
  have h : t.tgt u.mult * a = b * t.src u.mult := (u.grid t.grid t.x).2
  rw [Line.sub_act]
  change _ = ((a⁻¹ / b⁻¹ : Sˣ) : S) * _
  rw [div_eq_mul_inv, inv_inv, Units.val_mul, mul_assoc, ← h, mul_left_comm,
      Units.inv_mul, mul_one]

theorem pic_theta : u.hom.pic (E.theta A).pic = (E.theta A).pic :=
  (Line.ready_sub.mp u.rigid_mult.ready).2

end Rot

end OAI.NumberTheory.BSD.RADCOM.Curve

namespace OAI.NumberTheory.BSD.RADCOM.RootI

open Curve AG AG.Space CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B] (i : RootI A)

/-- Action of i on the auxiliary curve, normalized coordinates. -/
def proj : aux.Proj A → aux.Proj A := (Rot.gauss i).proj

@[simp] theorem proj_zero [IsLocalRing A] : i.proj 0 = 0 := Rot.proj_zero _

variable (P : aux.Proj A)

@[simp] theorem proj_proj : i.proj (i.proj P) = -P := by
  unfold proj
  have e : Rot.gauss i * Rot.gauss i = -1 := Rot.ext i.mul_self
  rw [Rot.proj_proj, e, Rot.neg_one_proj]

@[simp] theorem neg_proj : (-i).proj P = -(i.proj P) := by
  unfold proj
  have e : Rot.gauss (-i) = Rot.gauss i * -1 := by ext; simp
  rw [e, ← Rot.proj_proj, Rot.neg_one_proj]

theorem map_proj [IsLocalRing B] (f : A →+* B) :
    (i.proj P).map f = (i.map f).proj (P.map f) :=
  (Rot.proj_map (Rot.gauss i) P f).symm

/-- Action of i on the auxiliary space. -/
def hom : aux.X A ⟶ aux.X A := (Rot.gauss i).hom

@[simp] theorem hom_apply {R} (x : aux.X A R) :
    i.hom x = (i.map (algebraMap A R)).proj x := rfl

theorem base_hom (f : A →+* B) : i.hom.base f = (i.map f).hom := rfl

theorem pic_theta : i.hom.pic (aux.theta A).pic = (aux.theta A).pic :=
  (Rot.gauss i).pic_theta

end OAI.NumberTheory.BSD.RADCOM.RootI
