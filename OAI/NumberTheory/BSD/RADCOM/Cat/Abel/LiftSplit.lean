/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Compare

/-! # Constructing the split by presentations -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr Slice

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

private def Lift (P Q : Presentation j) (u : E.Arr) : Prop :=
  Over (H.slice (P.toSlice * Q.toSlice)) (H.slice P.toSlice * H.slice Q.toSlice)
    (cmp h P.X Q.X) u

omit [H.Total] in
private lemma Lift.on {h : H.ExtendsAlong j F} {P Q u} (l : Lift h P Q u) :
    u :ₒ H.ob (P.obj * Q.obj) ⟶ H.ob P.obj * H.ob Q.obj := Over.obj l

private lemma lift_gen {X Y} (dx : j.Dom X) (dy : j.Dom Y) :
    Lift h (.gen dx) (.gen dy) (cmp h X Y) := by
  change Over (H.slice ((j.ob X).whole * (j.ob Y).whole))
    (H.slice (j.ob X).whole * H.slice (j.ob Y).whole) (cmp h X Y) _
  rwₒ [← whole_mul, H.slice_whole, H.slice_whole, H.slice_whole, ← whole_mul]
  exact over_whole (cmp_spec h dx dy).1

private lemma lift_eq_of_id {P Q R S : Presentation j} {u v}
    (e : (P.obj, Q.obj) = (R.obj, S.obj)) (pu : Lift h P Q u) (pv : Lift h R S v)
    (eq : H.arr R.obj.id * H.arr S.obj.id ⊚ u = v ⊚ H.arr (R.obj.id * S.obj.id)) :
    u = v := by
  obtain ⟨left, right⟩ := Prod.mk.inj e
  have on := pu.on
  rw [left, right] at on
  rw [H.arr_idT, H.arr_idT, ← Ob.id_mul, ← Ob.id_mul, H.arr_idT,
    id_comp on.tgt, comp_id pv.on.src] at eq
  exact eq

variable [D.RightExact] [j.FlatImage]

private lemma natural_induced_pair {P Q R S : Presentation j} {f g : D.Arr}
    (hf : P.Induced R f) (hg : Q.Induced S g)
    {u v} (pu : Lift h P Q u) (pv : Lift h R S v) :
    H.arr f * H.arr g ⊚ u = v ⊚ H.arr (f*g) := by
  obtain ⟨a,ha,t⟩ := hf
  obtain ⟨b,hb,w⟩ := hg
  have e := cmp_nat h (ha.src ▸ P.dom) (ha.tgt ▸ R.dom)
    (hb.src ▸ Q.dom) (hb.tgt ▸ S.dom)
  rw [ha.src, ha.tgt, hb.src, hb.tgt] at e
  unfold Lift at pu pv
  have l := ((t.map H).mul_of_valid (w.map H) pu.tgt pv.tgt).comp pu
  have r := pv.comp ((t.mul_of_valid w (P.mul_valid Q) (R.mul_valid S)).map H)
  rw [e] at l
  exact l.unique r

variable [C.Rectangle] [D.Rectangle] [E.Rectangle]
variable [D.Reg] [E.Reg] [E.RightExact]
variable [j.CutSurj] [j.Rect] [F.Rect] [F.FlatImage]

private lemma has_lift (P Q : Presentation j) :
    ∃ u, Lift h P Q u ∧ u.Iso := by
  have f := cmp_spec h P.dom Q.dom
  have phi : P.hi ≤ (j.ob P.X).full := P.host_eq ▸ P.valid.hi_le
  have qhi : Q.hi ≤ (j.ob Q.X).full := Q.host_eq ▸ Q.valid.hi_le
  have plo : P.lo ≤ (j.ob P.X).full := P.host_eq ▸ P.valid.lo_le
  have qlo : Q.lo ≤ (j.ob Q.X).full := Q.host_eq ▸ Q.valid.lo_le
  have v := P.mul_valid Q
  refine over_iso (v.map H) (image_mul_valid h P Q) ?_ f.2.1 ?_ ?_
  · rw [host_mul, H.host_slice, H.host_slice, H.host_slice, host_mul, P.host_eq, Q.host_eq]
    exact f.1
  · rw [v.lo_map H, P.valid.lo_mul Q.valid, H.cut_sup, map_sup,
      cmp_cut h P.dom Q.dom plo qhi, cmp_cut h P.dom Q.dom phi qlo,
      (P.valid.map H).lo_mul (Q.valid.map H), P.valid.lo_map H, Q.valid.lo_map H,
      P.valid.hi_map H, Q.valid.hi_map H]
  · rw [v.hi_map H, hi_mul, cmp_cut h P.dom Q.dom phi qhi, hi_mul,
      P.valid.hi_map H, Q.valid.hi_map H]

include h in
lemma build_split [j.Spans] :
    ∃ σ, Split H σ ∧ ∀ X Y, j.Dom X → j.Dom Y →
      σ (j.ob X) (j.ob Y) ⊚ H.arr (j.split X Y) = F.split X Y := by
  -- Take the two forks independently. The lift belongs to the pair as a whole.
  obtain ⟨s, agree, natural, -⟩ := descendLift
    (fun p : Presentation j × Presentation j => (p.1.obj, p.2.obj))
    (fun x => (x.1.id, x.2.id))
    (fun x y f => (f.1 :ₒ x.1 ⟶ y.1) ∧ (f.2 :ₒ x.2 ⟶ y.2))
    (fun p q f => p.1.Induced q.1 f.1 ∧ p.2.Induced q.2 f.2)
    (fun p u => Lift h p.1 p.2 u)
    (fun f u v => H.arr f.1 * H.arr f.2 ⊚ u = v ⊚ H.arr (f.1 * f.2))
    (by
      rintro ⟨A, B⟩
      obtain ⟨P, rfl⟩ := Presentation.exists_obj j A
      obtain ⟨Q, rfl⟩ := Presentation.exists_obj j B
      exact ⟨(P, Q), rfl⟩)
    (fun _ => ⟨on_self _, on_self _⟩)
    (by
      intro p q f hf
      obtain ⟨T, et, lt, rt⟩ := Presentation.fork hf.1
      obtain ⟨U, eu, lu, ru⟩ := Presentation.fork hf.2
      exact ⟨(T, U), Prod.ext et eu, ⟨lt, lu⟩, ⟨rt, ru⟩⟩)
    (fun p => (has_lift h p.1 p.2).imp fun _ hu => hu.1)
    (fun _ _ _ _ _ hf hu hv => natural_induced_pair h hf.1 hf.2 hu hv)
    (fun _ _ _ _ => lift_eq_of_id h)
  let σ (A B : D.Ob) := s (A, B)
  -- Agreement with the isomorphism from has_lift also gives its endpoints.
  have spec (A B) : (σ A B :ₒ H.ob (A*B) ⟶ H.ob A * H.ob B) ∧ (σ A B).Iso := by
    obtain ⟨P, rfl⟩ := Presentation.exists_obj j A
    obtain ⟨Q, rfl⟩ := Presentation.exists_obj j B
    obtain ⟨u, hu, iso⟩ := has_lift h P Q
    have eq : u = σ P.obj Q.obj := (agree (P, Q) u).mp hu
    rw [← eq]
    exact ⟨hu.on, iso⟩
  refine ⟨σ, ⟨fun A B => (spec A B).1, fun A B => (spec A B).2, ?_⟩, ?_⟩
  · intro A B C₀ D₀ f g hf hg
    exact natural (A, B) (C₀, D₀) (f, g) ⟨hf, hg⟩
  · intro X Y dx dy
    have eq : cmp h X Y = σ (j.ob X) (j.ob Y) :=
      (agree (.gen dx, .gen dy) _).mp (lift_gen h dx dy)
    rw [← eq]
    exact (cmp_spec h dx dy).2.2

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
