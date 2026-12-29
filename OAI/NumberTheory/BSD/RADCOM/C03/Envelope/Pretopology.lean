/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.PreaddPlus

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder.Preadd

-- Working in Type 1 as for Sheet.
variable {O : Type 1} {Hom : O → O → Type 1}
  [∀ A B, AddCommGroup (Hom A B)] (P : Preadd O Hom)

/-- Categorical mono via cancellation at zero. -/
def LeftCancel {A B} (f : Hom A B) : Prop :=
  ∀ ⦃C⦄ (g : Hom C A), P.comp f g = 0 → g = 0

/-- The coverage hypotheses for representation. We do not need to assume
covers closed under composition or containing identities. -/
structure Pretopology where
  Cover {A B} : Hom A B → Prop
  has_zero : ∃ z, P.id z = 0
  cancel {A B X} (e : Hom A B) (f : Hom B X) :
    Cover e → P.comp f e = 0 → f = 0
  descend {A B X} (e : Hom A B) (h : Hom A X) :
    Cover e →
    (∀ ⦃C⦄ (g : Hom C A), P.comp e g = 0 → P.comp h g = 0) →
    ∃ k, P.comp k e = h
  base_change {A B C} (e : Hom A B) (f : Hom C B) :
    Cover e → ∃ (D : O) (p : Hom D C) (q : Hom D A),
      Cover p ∧ P.comp f p = P.comp e q
  factor {A B} (f : Hom A B) :
    ∃ (C : O) (e : Hom A C) (m : Hom C B),
      Cover e ∧ P.LeftCancel m ∧ P.comp m e = f
  weak_kernel {A B} (f : Hom A B) :
    ∃ (K : O) (i : Hom K A), P.comp f i = 0 ∧
      ∀ ⦃D⦄ (u : Hom D A), P.comp f u = 0 → ∃ w, P.comp i w = u

namespace Pretopology
variable {P}
variable (T : P.Pretopology)

/-! ## Subobject lattice -/

variable {A B C D X : O}

variable (P) in
/-- Mono divisors of an arrow. -/
def divisors (f : Hom A X) : ∀ B, Hom B X → Prop :=
  fun _ m => P.LeftCancel m ∧ ∃ k, P.comp m k = f

/-- A cut, coded by the mono divisors of its representatives. -/
structure Sieve (T : P.Pretopology) (X : O) where
  test : ∀ B, Hom B X → Prop
  principal : ∃ (A : O) (f : Hom A X), divisors P f = test

instance : PartialOrder (T.Sieve X) :=
  PartialOrder.lift (fun U => OrderDual.toDual U.test) (by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)

def image (f : Hom A X) : T.Sieve X :=
  ⟨divisors P f, _, f, rfl⟩

theorem represent (U : T.Sieve X) : ∃ (A : O) (f : Hom A X), T.image f = U := by
  rcases U with ⟨_, A, f, rfl⟩
  exact ⟨_, f, rfl⟩

/-- Cancel a cover from an equality. -/
theorem cancel_eq (e : Hom A B) (he : T.Cover e)
    {f g : Hom B X} (h : P.comp f e = P.comp g e) : f = g := by
  apply sub_eq_zero.mp
  exact T.cancel e _ he (by rw [P.sub_comp, h, sub_self])

theorem image_le (f : Hom A X) (g : Hom B X) :
    T.image f ≤ T.image g ↔
      ∃ (C : O) (e : Hom C A) (h : Hom C B), T.Cover e ∧ P.comp f e = P.comp g h := by
  constructor
  · intro H
    obtain ⟨D, p, m, hp, hm, mp⟩ := T.factor g
    obtain ⟨_, y, my⟩ := H D m ⟨hm, p, mp⟩
    obtain ⟨C, e, h, he, fe⟩ := T.base_change p y hp
    refine ⟨_, e, h, he, ?_⟩
    rw [← mp, ← my, P.comp_assoc, fe, P.comp_assoc]
  · rintro ⟨C, e, h, he, fe⟩ D m ⟨hm, k, mk⟩
    refine ⟨hm, ?_⟩
    have kills : ∀ ⦃Y⦄ (w : Hom Y C), P.comp e w = 0 → P.comp (P.comp k h) w = 0 := by
      intro Y w ew
      apply hm
      rw [← P.comp_assoc, ← P.comp_assoc m, mk, ← fe, P.comp_assoc, ew, P.comp_zero]
    obtain ⟨y, ye⟩ := T.descend e _ he kills
    refine ⟨y, T.cancel_eq e he ?_⟩
    rw [P.comp_assoc, ye, ← P.comp_assoc, mk, fe]

theorem image_comp_le (f : Hom A X) (g : Hom B A) :
    T.image (P.comp f g) ≤ T.image f := by
  rintro D m ⟨hm, k, mk⟩
  exact ⟨hm, P.comp k g, by rw [← P.comp_assoc, mk]⟩

theorem image_comp_cover (f : Hom A X) (e : Hom B A) (he : T.Cover e) :
    T.image (P.comp f e) = T.image f :=
  le_antisymm (T.image_comp_le f e)
    ((T.image_le ..).mpr ⟨_, e, P.id B, he, by rw [P.comp_id]⟩)

/-- The mono in a cover-mono factorization represents the same cut. -/
theorem represent_mono (U : T.Sieve X) :
    ∃ (B : O) (m : Hom B X), P.LeftCancel m ∧ T.image m = U := by
  obtain ⟨_, f, rfl⟩ := T.represent U
  obtain ⟨_, e, m, he, hm, rfl⟩ := T.factor f
  exact ⟨_, m, hm, (T.image_comp_cover m e he).symm⟩

/-- Inclusion in the image of a mono gives an actual factorization. -/
theorem factor_through {f : Hom A X} {m : Hom B X} (hm : P.LeftCancel m)
    (h : T.image f ≤ T.image m) : ∃ k, P.comp m k = f :=
  (h B m ⟨hm, P.id B, P.comp_id m⟩).2

theorem image_comp_mono (f : Hom A X) {u : Hom B A} {v : Hom C A}
    (H : T.image u ≤ T.image v) :
    T.image (P.comp f u) ≤ T.image (P.comp f v) := by
  obtain ⟨D, e, h, he, eq⟩ := (T.image_le ..).mp H
  exact (T.image_le ..).mpr ⟨_, e, h, he, by rw [P.comp_assoc, eq, P.comp_assoc]⟩

instance : BoundedOrder (T.Sieve X) where
  bot := T.image (0 : Hom X X)
  top := T.image (P.id X)
  bot_le U := by
    obtain ⟨A, f, rfl⟩ := T.represent U
    simpa only [P.comp_zero] using T.image_comp_le f (0 : Hom X A)
  le_top U := by
    obtain ⟨A, f, rfl⟩ := T.represent U
    simpa only [P.id_comp] using T.image_comp_le (P.id X) f

theorem image_id : T.image (P.id X) = ⊤ := rfl

theorem image_zero : T.image (0 : Hom A X) = ⊥ :=
  le_antisymm
    (by
      change _ ≤ T.image (0 : Hom X X)
      simpa only [P.comp_zero] using T.image_comp_le (0 : Hom X X) (0 : Hom A X))
    bot_le

theorem image_bot {f : Hom A X} (hf : T.image f = ⊥) : f = 0 := by
  obtain ⟨_, e, _, he, h⟩ := (T.image_le f (0 : Hom X X)).mp hf.le
  exact T.cancel e f he (h.trans (P.zero_comp ..))

theorem image_top {f : Hom A X} (hf : T.Cover f) : T.image f = ⊤ := by
  rw [← T.image_id]
  simpa only [P.id_comp] using T.image_comp_cover (P.id X) f hf

/-! ### Galois connected image/preimage -/

theorem pushed (f : Hom A B) (U : T.Sieve A) :
    ∃ V, ∀ ⦃D⦄ (u : Hom D A), U = T.image u → V = T.image (P.comp f u) := by
  obtain ⟨X, x, rfl⟩ := T.represent U
  exact ⟨_, fun _ u e =>
    le_antisymm (T.image_comp_mono f e.le) (T.image_comp_mono f e.ge)⟩

def push (f : Hom A B) (U : T.Sieve A) : T.Sieve B :=
  (T.pushed f U).choose

theorem push_image (f : Hom A B) (u : Hom D A) :
    T.push f (T.image u) = T.image (P.comp f u) :=
  (T.pushed ..).choose_spec u rfl

theorem push_top (f : Hom A B) :
    T.push f ⊤ = T.image f := by
  rw [← T.image_id, T.push_image, P.comp_id]

theorem pulled (f : Hom A X) (V : T.Sieve X) :
    ∃ W, ∀ U, T.push f U ≤ V ↔ U ≤ W := by
  obtain ⟨B, m, hm, rfl⟩ := T.represent_mono V
  -- The inverse image consists of first coordinates of solutions to f x = m y.
  obtain ⟨K, i, hi, lift⟩ := T.weak_kernel (P.copair f (-m))
  let p := P.comp (P.fst A B) i
  refine ⟨T.image p, fun U => ?_⟩
  obtain ⟨D, u, rfl⟩ := T.represent U
  rw [T.push_image]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := T.factor_through hm h
    have ker : P.comp (P.copair f (-m)) (P.pair u v) = 0 := by
      rw [P.copair_pair, P.neg_comp, hv, add_neg_cancel]
    obtain ⟨w, hw⟩ := lift _ ker
    simpa only [p, P.comp_assoc, hw, P.fst_pair] using T.image_comp_le p w
  · intro h
    apply (T.image_comp_mono f h).trans
    rw [Preadd.copair, P.add_comp, P.comp_assoc, P.comp_assoc, P.neg_comp,
      ← sub_eq_add_neg, sub_eq_zero] at hi
    unfold p
    rw [hi]
    exact T.image_comp_le _ _

def pull (f : Hom A X) (V : T.Sieve X) : T.Sieve A :=
  (T.pulled f V).choose

theorem adj (f : Hom A X) : GaloisConnection (T.push f) (T.pull f) :=
  fun _ V => (T.pulled f V).choose_spec _

/-! ### Lattice operations -/

theorem meet (U V : T.Sieve X) :
    ∃ W, W ≤ U ∧ W ≤ V ∧ ∀ R, R ≤ U → R ≤ V → R ≤ W := by
  obtain ⟨A, f, hf, rfl⟩ := T.represent_mono U
  refine ⟨T.push f (T.pull f V), ?_, (T.adj f).l_u_le _, fun R hr hrs => ?_⟩
  · rw [← T.push_top]
    exact (T.adj f).monotone_l le_top
  obtain ⟨D, r, rfl⟩ := T.represent R
  obtain ⟨h, rfl⟩ := T.factor_through hf hr
  rw [← T.push_image] at hrs ⊢
  exact (T.adj f).monotone_l ((T.adj f _ _).mp hrs)

theorem join (U V : T.Sieve X) :
    ∃ W, U ≤ W ∧ V ≤ W ∧ ∀ R, U ≤ R → V ≤ R → W ≤ R := by
  obtain ⟨A, f, rfl⟩ := T.represent U
  obtain ⟨B, g, rfl⟩ := T.represent V
  refine ⟨T.image (P.copair f g), ?_, ?_, ?_⟩
  · simpa only [P.copair_inl] using T.image_comp_le (P.copair f g) (P.inl A B)
  · simpa only [P.copair_inr] using T.image_comp_le (P.copair f g) (P.inr A B)
  · intro R hf hg D m hm
    obtain ⟨mm, k, mk⟩ := hf D m hm
    obtain ⟨_, l, ml⟩ := hg D m hm
    refine ⟨mm, P.copair k l, ?_⟩
    rw [P.comp_copair, mk, ml]

instance : Lattice (T.Sieve X) where
  inf U V := (T.meet U V).choose
  sup U V := (T.join U V).choose
  inf_le_left U V := (T.meet U V).choose_spec.1
  inf_le_right U V := (T.meet U V).choose_spec.2.1
  le_inf R U V := (T.meet U V).choose_spec.2.2 R
  le_sup_left U V := (T.join U V).choose_spec.1
  le_sup_right U V := (T.join U V).choose_spec.2.1
  sup_le U V R := (T.join U V).choose_spec.2.2 R

theorem image_sub (f g : Hom A X) :
    T.image (f - g) ≤ T.image f ⊔ T.image g := by
  have hf : T.image f ≤ T.image f ⊔ T.image g := le_sup_left
  have hg : T.image g ≤ T.image f ⊔ T.image g := le_sup_right
  intro D m hm
  obtain ⟨mm, k, mk⟩ := hf D m hm
  obtain ⟨_, l, ml⟩ := hg D m hm
  exact ⟨mm, k - l, by rw [P.comp_sub, mk, ml]⟩

/-! ### Seed -/

def seed : Seed P T.Sieve where
  map := T.push
  comap := T.pull
  gc := T.adj
  map_id U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.id_comp]
  map_comp f g U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, T.push_image, T.push_image, P.comp_assoc]
  map_zero _ _ U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.zero_comp, T.image_zero]
  map_sub f g U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.sub_comp, T.push_image, T.push_image]
    exact T.image_sub _ _

theorem map_top (f : Hom A X) : T.seed.map f ⊤ = T.image f := T.push_top _

/-- An arrow into the direct image of a cut lifts into the cut after a cover. -/
theorem lift_image {f : Hom A X} {g : Hom B X} {V : T.Sieve B}
    (h : T.image f ≤ T.seed.map g V) :
    ∃ (D : O) (e : Hom D A) (q : Hom D B),
      T.Cover e ∧ T.image q ≤ V ∧ P.comp f e = P.comp g q := by
  obtain ⟨_, v, rfl⟩ := T.represent V
  change T.image f ≤ T.push g _ at h
  rw [T.push_image] at h
  obtain ⟨D, e, k, he, eq⟩ := (T.image_le ..).mp h
  exact ⟨D, e, P.comp v k, he, T.image_comp_le v k, eq.trans (P.comp_assoc ..)⟩

theorem seed_weakPB : T.seed.WeakPB := by
  intro A B C f g U V H
  obtain ⟨_, u, rfl⟩ := T.represent U
  change T.push f _ ≤ _ at H
  rw [T.push_image] at H
  obtain ⟨D, e, q, he, hq, eq⟩ := T.lift_image H
  refine ⟨D, P.comp u e, q, ⊤, ?_⟩
  rw [T.map_top, T.map_top, T.map_top, T.image_comp_cover u e he]
  refine ⟨rfl, hq, ?_⟩
  rw [← P.comp_assoc, eq, sub_self, T.image_zero]

end Pretopology

end OAI.NumberTheory.BSD.RADCOM.Builder.Preadd
