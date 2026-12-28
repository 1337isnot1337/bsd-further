/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Expand

/-!
# Transfer of weak window identities

* `Cell.Sim`: simulate points by families, preserving operations. No
  metric here. No filter needed: typical simulations for limits
  express `rel` by convergence or by eventual representation.
* `Cell.Win.of_sim`, `Cell.Win.of_injective`: transfer.
* `Cell.Cover.win`: pass from any small-enough cover.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.Cell
open OAI.NumberTheory.HeckeWeil.G SlotsLA

variable {Pt : Slots → Type*} (c : Cell Pt) [∀ I, Lattice (Pt I)] (lo hi : ∀ I, Pt I)
variable
  {α : Type*} {Q : α → Slots → Type*} (d : ∀ a, Cell (Q a)) [∀ a I, Lattice (Q a I)]
  (bot top : ∀ a I, Q a I)

/--
Simulation by a family of cells. Only requires totality on the
target intervals; the relation need not enforce interval membership
itself (on either side).
-/
structure Sim where
  rel {I} : Pt I → (∀ a, Q a I) → Prop
  total {I} (x : Pt I) : lo I ≤ x → x ≤ hi I → ∃ z, rel x z
  uniq {I} {x y : Pt I} {z} : rel x z → rel y z → x = y
  bot (I) : rel (lo I) (fun a => bot a I)
  top (I) : rel (hi I) (fun a => top a I)
  inf {I} {x y : Pt I} {z w} : rel x z → rel y w → rel (x ⊓ y) (z ⊓ w)
  sup {I} {x y : Pt I} {z w} : rel x z → rel y w → rel (x ⊔ y) (z ⊔ w)
  stack (K I : Slots) {x : K → Pt I} {z : K → ∀ a, Q a I}
    : (∀ i, rel (x i) (z i)) → rel (c.stack K I x) (fun a => (d a).stack K I fun i => z i a)
  perm (I J : Slots) (e : I ≃ J) {x z}
    : rel x z → rel (c.perm I J e x) (fun a => (d a).perm I J e (z a))
  mix (I : Slots) (g : I.GLQ) {x z} : rel x z → rel (c.mix I g x) (fun a => (d a).mix I g (z a))

end OAI.NumberTheory.BSD.RADCOM.C02.Cell
end -- noncomputable
end -- public
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Cell
open OAI.NumberTheory.HeckeWeil.G SlotsLA

variable {α : Type*} {V : α → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module ℚ (V a)]

-- Subspaces that are products across the family index. The linear equiv
-- allows shrinking the ambient vector type.
section Product
variable {W : Type*} [AddCommGroup W] [Module ℚ W] (e : W ≃ₗ[ℚ] ∀ a, V a) {ι κ : Type*}

-- Read each slot through e and group the resulting vectors by component.
private def proj : (ι → W) ≃ₗ[ℚ] (∀ a, ι → V a) :=
  (LinearEquiv.piCongrRight fun _ : ι => e).trans {
    toEquiv := Equiv.piComm fun _ : ι => V
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

variable (B D : ∀ a, Submodule ℚ (ι → V a))

private def product : Submodule ℚ (ι → W) :=
  (Submodule.orderIsoMapComap (proj e)).symm (Submodule.pi Set.univ B)

@[simp]
private theorem mem_product (x : ι → W) : x ∈ product e B ↔ ∀ a, proj e x a ∈ B a := by
  change proj e x ∈ Submodule.pi Set.univ B ↔ _
  simp [Submodule.mem_pi]

private theorem product_order_reflect (h : product e B ≤ product e D) : B ≤ D := by
  classical
  have h' : Submodule.pi Set.univ B ≤ Submodule.pi Set.univ D :=
    (Submodule.orderIsoMapComap (proj e (ι := ι))).symm.le_iff_le.mp h
  intro a v hv
  have hB : Pi.single a v ∈ Submodule.pi Set.univ B :=
    Submodule.le_comap_single_pi (i := a) (I := Set.univ) B hv
  simpa using Submodule.mem_pi.mp (h' hB) a (Set.mem_univ a)

private theorem product_bot : product e (fun a => (⊥ : Submodule ℚ (ι → V a))) = ⊥ := by
  unfold product
  rw [Submodule.pi_univ_bot, map_bot]

private theorem product_top : product e (fun a => (⊤ : Submodule ℚ (ι → V a))) = ⊤ := by
  unfold product
  rw [Submodule.pi_top, map_top]

private theorem product_inf : product e (fun a => B a ⊓ D a) = product e B ⊓ product e D := by
  ext x
  simp only [Submodule.mem_inf, mem_product, forall_and]

private theorem product_sup : product e (fun a => B a ⊔ D a) = product e B ⊔ product e D := by
  unfold product
  rw [← map_sup]
  congr 1
  ext z
  simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Submodule.mem_sup]
  constructor
  · intro h
    choose x hx y hy eq using h
    exact ⟨x, hx, y, hy, funext eq⟩
  · rintro ⟨x, hx, y, hy, rfl⟩ a
    exact ⟨_, hx a, _, hy a, rfl⟩

private theorem product_striped (b : κ → ∀ a, Submodule ℚ (ι → V a))
    : product e (fun a => striped _ fun i => b i a) = striped _ (fun i => product e (b i)) := by
  ext z
  simp only [mem_product, mem_striped]
  exact forall_comm

private theorem product_map_expand [Fintype ι] (g : (ι → ℚ) →ₗ[ℚ] κ → ℚ)
    : product e (fun a => (B a).map (expand _ g)) = (product e B).map (expand _ g) := by
  have eq (x : ι → W) (a) : proj e (expand W g x) a = expand (V a) g (proj e x a) :=
    funext fun j => map_expand ((LinearMap.proj a).comp e.toLinearMap) g x j
  ext y
  simp only [mem_product, Submodule.mem_map]
  constructor
  · intro h
    choose b hb eqb using h
    obtain ⟨x, rfl⟩ := (proj e).surjective b
    refine ⟨x, hb, (proj e).injective (funext fun a => ?_)⟩
    rw [eq, eqb]
  · rintro ⟨x, hx, rfl⟩ a
    exact ⟨_, hx a, (eq ..).symm⟩

private theorem product_map_relabel [Fintype ι] (p : ι ≃ κ)
    : product e (fun a => (B a).map (relabel _ p).toLinearMap)
      = (product e B).map (relabel _ p).toLinearMap := by
  simpa only [expand_relabel] using product_map_expand e B (relabel ℚ p).toLinearMap

end Product

variable {Pt : Slots → Type*} {c : Cell Pt} [∀ I, Lattice (Pt I)] {lo hi : ∀ I, Pt I}
variable
  {Q : α → Slots → Type*} {d : ∀ a, Cell (Q a)} [∀ a I, Lattice (Q a I)] {bot top : ∀ a I, Q a I}

private theorem win_of_sim_covers
    [Small.{1} (∀ a, V a)] (s : Sim c lo hi d bot top) (C : ∀ a, (d a).Cover (bot a) (top a) (V a))
    : c.Win lo hi := by
  let W := Shrink.{1} (∀ a, V a)
  let k : W ≃ ∀ a, V a := (equivShrink _).symm
  let : AddCommGroup W := k.addCommGroup
  let : Module ℚ W := k.addEquiv.module ℚ
  let e : W ≃ₗ[ℚ] ∀ a, V a := k.addEquiv.linearEquiv ℚ
  apply win_of_cover _ _ _ W
  refine {
    rel := fun x U => ∃ z B, s.rel x z ∧ (∀ a, (C a).rel (z a) (B a)) ∧ U = product e B
    total := ?_
    uniq := ?_
    bot := fun I => ⟨_, _, s.bot _, fun a => (C a).bot I, (product_bot e).symm⟩
    top := fun I => ⟨_, _, s.top _, fun a => (C a).top I, (product_top e).symm⟩
    inf := ?_
    sup := ?_
    stack := ?_
    perm := ?_
    mix := ?_
  }
  · intro I x loX xHi
    obtain ⟨z, hx⟩ := s.total x loX xHi
    let w : ∀ a, Q a I := fun a => bot a I ⊔ z a ⊓ top a I
    have hw : s.rel x w := by
      have := s.sup (s.bot I) (s.inf hx (s.top I))
      rwa [inf_eq_left.mpr xHi, sup_eq_right.mpr loX] at this
    have cover (a) :=
      (C a).total (w a) le_sup_left (sup_le ((C a).bounds ((C a).top _)).1 inf_le_right)
    choose B h using cover
    exact ⟨_, _, _, hw, h, rfl⟩
  · rintro I x y _ ⟨z, B, hx, hz, rfl⟩ ⟨w, D, hy, hw, eq⟩
    obtain rfl : B = D :=
      le_antisymm (product_order_reflect _ _ _ eq.le) (product_order_reflect _ _ _ eq.ge)
    obtain rfl : z = w := funext fun a => (C a).uniq (hz a) (hw a)
    exact s.uniq hx hy
  · rintro I x y _ _ ⟨z, B, hx, hz, rfl⟩ ⟨w, D, hy, hw, rfl⟩
    exact ⟨_, _, s.inf hx hy, fun a => (C a).inf (hz a) (hw a), (product_inf e B D).symm⟩
  · rintro I x y _ _ ⟨z, B, hx, hz, rfl⟩ ⟨w, D, hy, hw, rfl⟩
    exact ⟨_, _, s.sup hx hy, fun a => (C a).sup (hz a) (hw a), (product_sup e B D).symm⟩
  · intro K I x U h
    choose z B hx hz eq using h
    rw [funext eq]
    exact
      ⟨_, _, s.stack K I hx, fun a => (C a).stack K I fun i => hz i a, (product_striped e B).symm⟩
  · rintro I J p x _ ⟨z, B, hx, hz, rfl⟩
    exact
      ⟨_, _, s.perm I J p hx, fun a => (C a).perm I J p (hz a), (product_map_relabel e B p).symm⟩
  · rintro I g x _ ⟨z, B, hx, hz, rfl⟩
    exact ⟨
      _,
      _,
      s.mix I g hx,
      fun a => (C a).mix I g (hz a),
      (product_map_expand e B g.toLinearMap).symm
    ⟩

/-- Transfer weak windows by simulation. -/
public theorem Win.of_sim
    [Small.{1} α] (hu : ∀ a, (d a).Win (bot a) (top a)) (s : Sim c lo hi d bot top)
    : c.Win lo hi := by
  choose V add mod cov using hu
  exact win_of_sim_covers s fun a => (cov a).some

/-- Obtain Win from any small cover (vectors do not have to be exactly Type 1). -/
public theorem Cover.win
    {W : Type*} [AddCommGroup W] [Module ℚ W] [Small.{1} W] (C : c.Cover lo hi W)
    : c.Win lo hi := by
  refine win_of_sim_covers (α := Unit) ?_ (fun _ => C)
  exact {
    rel := fun x z => x = z ()
    total := fun x _ _ => ⟨fun _ => x, rfl⟩
    uniq := fun h g => h.trans g.symm
    bot := fun _ => rfl
    top := fun _ => rfl
    inf := fun h g => congrArg₂ _ h g
    sup := fun h g => congrArg₂ _ h g
    stack := fun _ _ {_ _} h => congrArg _ (funext h)
    perm := fun _ _ _ {_ _} h => congrArg _ h
    mix := fun _ _ {_ _} h => congrArg _ h
  }

/-- Pull back weak windows by an injective homomorphism. -/
public theorem Win.of_injective
    {Q : Slots → Type*} {e : Cell Q} [∀ I, Lattice (Q I)]
    (f : ∀ I, Pt I → Q I)
    (win : e.Win (fun I => f I (lo I)) (fun I => f I (hi I))) (inj : ∀ I, Function.Injective (f I))
    (inf : ∀ I x y, f I (x ⊓ y) = f I x ⊓ f I y) (sup : ∀ I x y, f I (x ⊔ y) = f I x ⊔ f I y)
    (stack : ∀ K I x, f _ (c.stack K I x) = e.stack K I fun i => f I (x i))
    (perm : ∀ I J p x, f J (c.perm I J p x) = e.perm I J p (f I x))
    (mix : ∀ I g x, f I (c.mix I g x) = e.mix I g (f I x))
    : c.Win lo hi :=
  Win.of_sim (fun _ : Unit => win) {
    rel := fun x z => f _ x = z ()
    total := fun x _ _ => ⟨fun _ => f _ x, rfl⟩
    uniq := fun h g => inj _ (h.trans g.symm)
    bot := fun _ => rfl
    top := fun _ => rfl
    inf := fun h g => (inf ..).trans (congrArg₂ _ h g)
    sup := fun h g => (sup ..).trans (congrArg₂ _ h g)
    stack := fun _ _ {_ _} h => (stack ..).trans (congrArg _ (funext h))
    perm := fun _ _ _ {_ _} h => (perm ..).trans (congrArg _ h)
    mix := fun _ _ {_ _} h => (mix ..).trans (congrArg _ h)
  }

end OAI.NumberTheory.BSD.RADCOM.C02.Cell
