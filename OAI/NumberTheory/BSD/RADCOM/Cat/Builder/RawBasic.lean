/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Raw

/-!
# Admitted arrows at raw level

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

def inl (A B) : E A →+ E (r.plus A B) := (r.pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _)

def inr (A B) : E B →+ E (r.plus A B) := (r.pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _)

def fst (A B) : E (r.plus A B) →+ E A :=
  (AddMonoidHom.fst _ _).comp (r.pair A B).symm.toAddMonoidHom

def snd (A B) : E (r.plus A B) →+ E B :=
  (AddMonoidHom.snd _ _).comp (r.pair A B).symm.toAddMonoidHom

def both (f : E C →+ E A) (g : E C →+ E B) : E C →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (f.prod g)

theorem inl_apply (A B) (x) : r.inl A B x = r.pair A B (x, 0) := rfl
theorem inr_apply (A B) (y) : r.inr A B y = r.pair A B (0, y) := rfl
theorem both_apply (f : E C →+ E A) (g : E C →+ E B) (z) : r.both f g z = r.pair A B (f z, g z) :=
  rfl

@[simp]
theorem fst_pair (A B) (z) : r.fst A B (r.pair A B z) = z.1 :=
  congrArg Prod.fst ((r.pair A B).symm_apply_apply z)

@[simp]
theorem snd_pair (A B) (z) : r.snd A B (r.pair A B z) = z.2 :=
  congrArg Prod.snd ((r.pair A B).symm_apply_apply z)

@[simp]
theorem pair_fst_snd (A B) (x) : r.pair A B (r.fst A B x, r.snd A B x) = x :=
  (r.pair A B).apply_symm_apply x

theorem inl_add_inr (A B) (x y) : r.inl A B x + r.inr A B y = r.pair A B (x, y) := by
  rw [inl_apply, inr_apply, ← map_add]
  simp

theorem inl_wire (A B) : r.inl A B ∈ r.wire _ _ := r.wire_inl A B
theorem inr_wire (A B) : r.inr A B ∈ r.wire _ _ := r.wire_inr A B
theorem fst_wire (A B) : r.fst A B ∈ r.wire _ _ := r.wire_fst A B
theorem snd_wire (A B) : r.snd A B ∈ r.wire _ _ := r.wire_snd A B

theorem both_wire {f : E C →+ E A} {g : E C →+ E B} (hf : f ∈ r.wire C A) (hg : g ∈ r.wire C B)
    : r.both f g ∈ r.wire _ _ := by
  have h : r.both f g = (r.inl A B).comp f + (r.inr A B).comp g := by
    ext
    simp [both_apply, inl_add_inr]
  rw [h]
  exact (r.wire _ _).add_mem (r.wire_comp (r.inl_wire ..) hf) (r.wire_comp (r.inr_wire ..) hg)

/-- To identify the image of a good subgroup under a wire, test the wire on pairs. -/
theorem good_map_pair {p : E (r.plus A B) →+ E C} {U : AddSubgroup (E (r.plus A B))}
    {V : AddSubgroup (E C)} (hp : p ∈ r.wire _ _) (hu : r.good U)
    (h : ∀ z, (∃ x y, r.pair A B (x, y) ∈ U ∧ p (r.pair A B (x, y)) = z) ↔ z ∈ V) :
    r.good V := by
  have e : U.map p = V := by
    ext z
    rw [AddSubgroup.mem_map, (r.pair A B).surjective.exists, Prod.exists]
    exact h z
  rw [← e]
  exact r.good_map hp hu

theorem good_sup {U V : AddSubgroup (E A)} (hu : r.good U) (hv : r.good V) : r.good (U ⊔ V) := by
  -- The addition wire sends the product of U and V onto their join.
  have fst := r.fst_wire A A
  have snd := r.snd_wire A A
  refine r.good_map_pair ((r.wire _ _).add_mem fst snd)
    (r.good_inf (r.good_comap fst hu) (r.good_comap snd hv)) ?_
  intro z
  simp [AddSubgroup.mem_sup, and_assoc, exists_and_left]

def graph (f : E A →+ E B) : AddSubgroup (E (r.plus A B)) :=
  (⊥ : AddSubgroup (E B)).comap (f.comp (r.fst A B) - r.snd A B)

theorem mem_graph (f : E A →+ E B) (z) : z ∈ r.graph f ↔ f (r.fst A B z) = r.snd A B z :=
  sub_eq_zero

@[simp]
theorem pair_mem_graph (f : E A →+ E B) (x y) : r.pair A B (x, y) ∈ r.graph f ↔ f x = y := by
  simp [mem_graph]

theorem graph_eq_map (f : E A →+ E B)
    : r.graph f = (⊤ : AddSubgroup (E A)).map (r.both (AddMonoidHom.id _) f) := by
  ext z
  constructor
  · intro hz
    refine ⟨r.fst A B z, trivial, ?_⟩
    simp [both_apply, (r.mem_graph f z).mp hz]
  · rintro ⟨x, _, rfl⟩
    simp [both_apply]

/-- Additive map with good graph. -/
def Admits (f : E A →+ E B) : Prop := r.good (r.graph f)

theorem admits_wire {f} (hf : f ∈ r.wire A B) : r.Admits f :=
  r.good_comap ((r.wire _ _).sub_mem (r.wire_comp hf (r.fst_wire A B)) (r.snd_wire A B))
    (r.good_bot _)

theorem admits_id (A) : r.Admits (AddMonoidHom.id (E A)) := r.admits_wire (r.wire_id A)

theorem admits_zero (A B) : r.Admits (0 : E A →+ E B) := r.admits_wire (r.wire A B).zero_mem

variable {r}
namespace Admits
variable {f : E A →+ E B}

/-- The equation `f (p x) = q x` cuts out the preimage of the graph along the wire pair. -/
theorem relation (hf : r.Admits f) {p q} (hp : p ∈ r.wire C A) (hq : q ∈ r.wire C B) :
    r.good ((r.graph f).comap (r.both p q)) :=
  r.good_comap (r.both_wire hp hq) hf

theorem map (hf : r.Admits f) {U} (hu : r.good U) : r.good (U.map f) := by
  refine r.good_map_pair (r.snd_wire A B) (r.good_inf (r.good_comap (r.fst_wire A B) hu) hf) ?_
  intro z
  simp [AddSubgroup.mem_map]

theorem comap (hf : r.Admits f) {V} (hv : r.good V) : r.good (V.comap f) := by
  refine r.good_map_pair (r.fst_wire A B) (r.good_inf hf (r.good_comap (r.snd_wire A B) hv)) ?_
  intro z
  simp

theorem neg (hf : r.Admits f) : r.Admits (-f) := by
  have e : r.graph (-f) = (r.graph f).comap (r.both (r.fst A B) (-r.snd A B)) := by
    ext z
    simp [both_apply, mem_graph, neg_eq_iff_eq_neg]
  rw [Admits, e]
  exact hf.relation (r.fst_wire ..) ((r.wire _ _).neg_mem (r.snd_wire ..))

theorem add (hf : r.Admits f) {g : E A →+ E B} (hg : r.Admits g) : r.Admits (f + g) := by
  -- Project away y from f(x) = y and g(x) = z - y.
  have x := r.wire_comp (r.fst_wire A B) (r.fst_wire _ B)
  have z := r.wire_comp (r.snd_wire A B) (r.fst_wire _ B)
  have y := r.snd_wire (r.plus A B) B
  refine r.good_map_pair (r.fst_wire _ B)
    (r.good_inf (hf.relation x y) (hg.relation x ((r.wire _ _).sub_mem z y))) ?_
  intro u
  simp [both_apply, mem_graph, eq_sub_iff_add_eq, add_comm]

theorem comp (hf : r.Admits f) {g : E C →+ E A} (hg : r.Admits g) : r.Admits (f.comp g) := by
  -- Project away the common coordinate of the two graphs.
  have x := r.wire_comp (r.fst_wire C B) (r.fst_wire _ A)
  have z := r.wire_comp (r.snd_wire C B) (r.fst_wire _ A)
  have y := r.snd_wire (r.plus C B) A
  refine r.good_map_pair (r.fst_wire _ A) (r.good_inf (hg.relation x y) (hf.relation y z)) ?_
  intro u
  simp [both_apply, mem_graph]

end Admits
end Raw

end OAI.NumberTheory.BSD.RADCOM.Builder
