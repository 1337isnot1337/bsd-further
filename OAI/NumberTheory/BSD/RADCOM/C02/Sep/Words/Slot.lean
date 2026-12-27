module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Clip
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Transport

/-! Reindexing the active and background registers of a Hall point. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real WalshCost SlotsLA

variable {a d b c k j : Slots} {H : Hall}

def split (e : a ≃ d.prod b) (x : H.Pt (a.prod j)) : H.Pt (d.prod (b.prod j)) :=
  H.perm ((e.prodCongr (.refl j)).trans (.prodAssoc ..)) x

def embed (e : a ≃ d.prod b) (g : d.GLQ) : a.GLQ :=
  ((relabel ℚ e).trans (extendGL d b g)).trans (relabel ℚ e).symm

lemma split_cost (e : a ≃ d.prod b) (x : H.Pt (a.prod j)) (g : d.GLQ) :
    cost (split e x) g = cost x (embed e g) := by
  let f := (e.prodCongr (.refl j)).trans (.prodAssoc ..)
  have he : H.act d g (split e x) = H.perm f (H.act a (embed e g) x) := by
    refine (((H.faces x).perm _).mix _).ext (((H.faces x).mix _).perm _) fun n u => ?_
    have w : (fun p : a.prod j =>
        expand _ (extendGL d (b.prod j) g).symm.toLinearMap u (f p)) =
        expand _ (extendGL a j (embed e g)).symm.toLinearMap (u ∘ f) := by
      funext p
      refine dual_ext fun φ => ?_
      rw [eval_expand, eval_expand]
      have h (v) : (relabel ℚ e).symm v p.1 = v (e p.1) := by
        simpa [relabel_apply] using congrFun ((relabel ℚ e).apply_symm_apply v) (e p.1)
      change _ = (relabel ℚ e).symm (extendGL d b g.symm
          (relabel ℚ e (fun i => φ (u (f (i, p.2)))))) p.1
      rw [h]
      change g.symm (fun i => φ (u (i, (e p.1).2, p.2))) (e p.1).1 =
        g.symm (fun i => φ (u (f (e.symm (i, (e p.1).2), p.2)))) (e p.1).1
      simp [f]
    exact Iff.of_eq (congrArg (· ∈ H.shape x n) w)
  unfold WalshCost.cost
  rw [he]
  exact (H.permRow _).dist_eq ..

lemma split_passive (e : a ≃ d.prod b) {x : H.Pt (a.prod j)} (p : H.Passive x) :
    H.Passive (split e x) := by
  obtain ⟨B, h⟩ := p
  let f := (e.prodCongr (.refl j)).trans (.prodAssoc ..)
  refine ⟨fun n => rack b (B n), ?_⟩
  have t := h.perm (j := d.prod (b.prod j)) f
  convert t using 1 <;> try rfl
  funext n
  refine Submodule.ext fun u => ?_
  exact (Prod.forall (p := fun p : d × b => (fun i => u (p.1, p.2, i)) ∈ B n)).symm.trans
    e.forall_congr_right.symm

lemma split_turn (e : a ≃ d.prod b) (x : H.Pt (a.prod j)) :
    turn (inside (split e x)) = turn x := by
  let f := e.trans (Equiv.prodComm d b)
  let r := f.prodCongr (f.prodCongr (.refl j))
  have g := ((((H.faces x).perm (j := d.prod (b.prod j))
    ((e.prodCongr (.refl j)).trans (.prodAssoc ..))).perm (j := (b.prod d).prod j)
      (pull d b j)).rep (b.prod d))
  have q := (H.faces x).rep a
  have l : H.rep (b.prod d) (inside (split e x)) = H.perm
      (j := (b.prod d).prod ((b.prod d).prod j)) r (H.rep a x) := by
    refine g.ext (q.perm _) fun n u => ?_
    exact f.forall_congr_right.symm
  have t : H.flip (H.rep (b.prod d) (inside (split e x))) = H.perm
      (j := (b.prod d).prod ((b.prod d).prod j)) r (H.flip (H.rep a x)) := by
    refine (g.perm _).ext ((q.perm _).perm _) fun n u => ?_
    exact f.forall_congr_right.symm
  unfold WalshCost.turn
  rw [t, l, (H.permRow _).dist_eq]

lemma cost_relabel (e : b ≃ c) (x : H.Pt (d.prod b)) (y : H.Pt (d.prod c))
    (h : y = H.perm ((Equiv.refl d).prodCongr e) x) (g : d.GLQ) :
    cost y g = cost x g := by
  let r := (Equiv.refl d).prodCongr e
  have t : H.act d g y = H.perm r (H.act d g x) := by
    rw [h]
    refine (((H.faces x).perm _).mix _).ext (((H.faces x).mix _).perm _) fun n u => ?_
    have v : (fun p : d.prod b =>
        expand _ (extendGL d c g).symm.toLinearMap u (r p)) =
        expand _ (extendGL d b g).symm.toLinearMap (u ∘ r) := by
      funext p; refine dual_ext fun φ => ?_; rw [eval_expand, eval_expand]; rfl
    exact Iff.of_eq (congrArg (· ∈ H.shape x n) v)
  unfold WalshCost.cost
  rw [t, h]
  exact (H.permRow _).dist_eq ..

lemma dp_relabel (e : b ≃ c) (x : H.Pt (d.prod b)) (y : H.Pt (d.prod c))
    (h : y = H.perm ((Equiv.refl d).prodCongr e) x) (g : (k.prod d).GLQ) :
    H.dp k d _ g y = H.dp k d _ g x := by
  apply cost_relabel e _ _ _ g
  rw [h]
  exact ((((H.faces x).perm _).rep _).perm _).ext
    ((((H.faces x).rep _).perm _).perm _) fun _ _ => Iff.rfl

end OAI.NumberTheory.BSD.RADCOM.WordPanel
