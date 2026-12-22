/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Bridge

/-! # Noetherian modules -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

namespace Noeth

lemma fg (h : Noeth R M) : FG R M := h.small h.over le_rfl

lemma sub (h : Noeth R M) (n : Over R N) (le : N ≤ M) : Noeth R N :=
  ⟨n, fun _ o w => h.small o (w.trans le)⟩

lemma directed (h : Noeth R M) (r : Box R) {ι : Sort*} [Nonempty ι] {f : ι → Span F}
    (d : Directed (· ≤ ·) f) (o : ∀ i, Over R (f i)) (le : ∀ i, f i ≤ M) :
    ∃ i, ∀ j, f j ≤ f i := by
  obtain ⟨i,g⟩ := (h.small (Over.iSup o) (iSup_le le)).compact r d o le_rfl
  exact ⟨i, iSup_le_iff.mp g⟩

/-- Maximum condition: `N ↦ N ∩ M` maps into the submodules of `M`, a well-founded order. -/
lemma maximal (h : Noeth R M) (r : Box R) {p : Span F → Prop}
    (sub : ∀ ⦃N⦄, p N → Over R N ∧ N ≤ M) (ne : ∃ N, p N) :
    ∃ N, p N ∧ ∀ ⦃L⦄, p L → N ≤ L → L ≤ N := by
  have := (r.noetherian_module h.over).mpr h
  let f (N : Subtype p) := ((sub N.2).1.module r).comap (h.over.module r).subtype
  obtain ⟨N₀,h₀⟩ := ne
  obtain ⟨N,-,max⟩ := (InvImage.wf f wellFounded_gt).has_min Set.univ ⟨⟨N₀,h₀⟩,trivial⟩
  refine ⟨N,N.2,fun L l le => by_contra fun n => max ⟨L,l⟩ trivial (lt_of_le_not_ge
    (fun _ hx => le hx) fun w => n fun x hx => ?_)⟩
  exact w (show (⟨x,(sub l).2 hx⟩ : h.over.module r) ∈ f ⟨L,l⟩ from hx)

lemma zero (R : Span F) : Noeth R 0 :=
  ⟨by silk, fun _ _ le => by rw [le_bot_iff.mp le]; exact FG.zero R⟩

lemma add (h : Noeth R M) (g : Noeth R N) (r : Box R) : Noeth R (M + N) := by
  have := (r.noetherian_module h.over).mpr h
  have := (r.noetherian_module g.over).mpr g
  rw [← r.unpack_module h.over, ← r.unpack_module g.over, ← r.unpack_sup, r.noeth_unpack]
  infer_instance

lemma enlarge (h : Noeth R M) (r : Box R) (s : Box S) (le : R ≤ S)
    (e : Over S M) : Noeth S M :=
  ⟨e, fun _ o v => (h.small (by silk) v).enlarge r s le o⟩

lemma mul_atom (h : Noeth R M) (x : F) : Noeth R (M * ⌜x⌝) := by
  by_cases nx : x = 0
  · rw [nx,atom_zero,mul_zero]
    exact zero R
  refine ⟨by silk, fun N _ _ => ?_⟩
  have g : FG R (N * ⌜x⁻¹⌝) := h.small (by silk) (by silk)
  rw [show N = N * ⌜x⁻¹⌝ * ⌜x⌝ by silk]
  exact g.mul_atom x

lemma mul_via (h : Noeth R (M * S)) (g : FG S N) (r : Box R) : Noeth R (M * N) := by
  refine FG.induction (p := fun N => Noeth R (M * N)) ?_ ?_ g
  · rw [mul_zero]; exact zero _
  · intro L _ k x
    rw [mul_add, ← mul_assoc]
    exact add (h.mul_atom _) k r

lemma trans (h : Noeth R S) (g : FG S M) (r : Box R) : Noeth R M := by
  rw [← one_mul M]
  exact mul_via (by simpa) g r

lemma mul (h : Noeth R M) (g : FG R N) (r : Box R) : Noeth R (M * N) :=
  mul_via (by rwa [show M * R = M by silk]) g r

lemma ring_of_nonzero (h : Noeth R M) (r : Box R) (ne : M ≠ 0) : Noeth R R := by
  obtain ⟨x,hx,nx⟩ := SetLike.not_le_iff_exists.mp (by silk : ¬M ≤ 0)
  exact (h.mul_atom x⁻¹).sub r.over (by silk)

lemma den {s : Set F} (h : Noeth R M) (d : Denom R s) :
    Noeth (den R s) (den M s) := by
  refine ⟨d.over h.over, fun N n le => ?_⟩
  rw [← d.contract h.over n le]
  exact (h.small (by silk [d.le_den (M := R)]) inf_le_left).den d

lemma loc_self (h : Noeth R R) (p : PrimeAt R P) :
    Noeth (Silk.loc R P) (Silk.loc R P) :=
  h.den p.surround

lemma of_fg (h : Noeth R R) (r : Box R) (g : FG R M) : Noeth R M := h.trans g r

end Noeth

end OAI.NumberTheory.RankCircuits.XL.Silk
