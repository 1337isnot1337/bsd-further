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

def embed (e : a ≃ d.prod b) (g : d.GLQ) : a.GLQ :=
  ((relabel ℚ e).trans (extendGL d b g)).trans (relabel ℚ e).symm

lemma split_cost (e : a ≃ d.prod b) (x : H.Pt a) (g : d.GLQ) :
    cost (H.perm e x) g = dist x (H.mix (embed e g) x) := by
  rw [cost, ← (H.permRow e).dist_eq x]
  congr 1
  refine (((H.faces x).perm_map _).mix_map _).eq (((H.faces x).mix_map _).perm_map _) fun n => ?_
  rw [← Submodule.map_comp, ← Submodule.map_comp, ← expand_relabel, ← expand_comp, ← expand_comp]
  congr 2
  exact LinearMap.ext fun v => ((relabel ℚ e).apply_symm_apply _).symm

/-- Transpose the two factors in succession. -/
theorem turn_le (x : H.Pt (d.prod k)) :
    dist (H.rep (d.prod k) x) (H.cross (d.prod k) x) ≤
      turn (H.perm (j := k.prod d) (Equiv.prodComm ..) x) + turn x := by
  let f : d.prod (k.prod (k.prod d)) ≃ (d.prod k).prod (d.prod k) :=
    (Equiv.prodAssoc ..).symm.trans ((Equiv.refl _).prodCongr (Equiv.prodComm ..))
  let r : k.prod (d.prod (d.prod k)) ≃ (d.prod k).prod (d.prod k) :=
    ⟨fun p => ((p.2.1, p.2.2.2), p.2.2.1, p.1),
      fun p => (p.2.2, p.1.1, p.2.1, p.1.2), fun _ => rfl, fun _ => rfl⟩
  let y := H.rep k (H.perm (j := k.prod d) (Equiv.prodComm ..) x)
  let z := H.rep d x
  have p := (H.faces x).rep (d.prod k)
  have g := ((H.faces x).perm (j := k.prod d) (Equiv.prodComm ..)).rep k
  have h := (H.faces x).rep d
  have l : H.rep (d.prod k) x = H.perm f (H.rep d y) := by
    refine p.ext ((g.rep d).perm _) fun n u => ?_
    exact Prod.forall
  have m : H.perm f (H.rep d (H.flip y)) = H.perm r (H.rep k z) := by
    refine (((g.perm _).rep d).perm _).ext ((h.rep k).perm _) fun n u => ?_
    exact forall_comm
  have b : H.cross (d.prod k) x = H.perm r (H.rep k (H.flip z)) := by
    refine (p.perm _).ext (((h.perm _).rep k).perm _) fun n u => ?_
    exact Prod.forall.trans forall_comm
  unfold turn
  rw [l, b]
  refine (dist_triangle _ (H.perm f (H.rep d (H.flip y))) _).trans ?_
  rw [(H.permRow _).dist_eq, (H.repRow _).dist_eq, m, (H.permRow _).dist_eq, (H.repRow _).dist_eq]

lemma dp_relabel (e : b ≃ c) (x : H.Pt (d.prod b)) (g : (k.prod d).GLQ) :
    H.dp k d _ g (H.perm (j := d.prod c) ((Equiv.refl d).prodCongr e) x) =
      H.dp k d _ g x := by
  let r : (k.prod d).prod b ≃ (k.prod d).prod c := (Equiv.refl (k.prod d)).prodCongr e
  have h : H.ap k (H.perm (j := d.prod c) ((Equiv.refl d).prodCongr e) x) =
      H.perm (j := (k.prod d).prod c) r (H.ap k x) :=
    ((((H.faces x).perm _).rep _).perm _).ext
      ((((H.faces x).rep _).perm _).perm _) fun _ _ => Iff.rfl
  have w : embed r g = extendGL (k.prod d) b g := by
    refine LinearEquiv.ext fun v => (relabel ℚ r).injective ?_
    rw [embed, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  rw [dp_eq, h]
  exact (split_cost r (H.ap k x) g).trans (by rw [w, dp_eq])

end OAI.NumberTheory.BSD.RADCOM.WordPanel
