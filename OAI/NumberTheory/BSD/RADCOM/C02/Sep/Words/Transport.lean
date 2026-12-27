module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Walsh

/-! Exchange a background register with a fresh copy. The triangle inequality
charges the exchange twice, once on either side of the given gate. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WalshCost
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real SlotsLA

variable {H : Hall} {d k j : Slots} {K D : ℕ} [NeZero K] [NeZero D]

def pull (d k j : Slots) : d.prod (k.prod j) ≃ (k.prod d).prod j :=
  (swapOut ..).trans (Equiv.prodAssoc ..).symm

def inside (x : H.Pt (d.prod (k.prod j))) := H.perm (pull d k j) x

lemma cost_bp (k : Slots) (x : H.Pt (d.prod j)) (g : d.GLQ) :
    cost (H.bp k (fun _ => x)) g = cost x g := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [act_bp, bp, bp, (H.permRow _).dist_eq, pack, H.dist_stack]
  simp

def repack (k d j : Slots) :
    k.prod (k.prod (d.prod j)) ≃ (k.prod d).prod (k.prod j) where
  toFun p := ((p.1, p.2.2.1), p.2.1, p.2.2.2)
  invFun p := (p.1.1, p.2.1, p.1.2, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma swap_cost (x : H.Pt (d.prod ((fins K).prod j))) :
    dist (H.ap (fins K) x) (H.bp (fins K) (fun _ => inside x)) =
      H.dp (fins K) (fins K) _ (transpose K)
        (H.perm (j := (fins K).prod (d.prod j)) (swapOut ..) x) := by
  let k := fins K
  let y := H.perm (j := (fins K).prod (d.prod j)) (swapOut ..) x
  have f := ((H.faces x).perm (j := (fins K).prod (d.prod j)) (swapOut ..)).rep k
  have l : H.ap k x = H.perm (repack k d j) (H.rep k y) := by
    refine (((H.faces x).rep k).perm _).ext (f.perm _) fun n u => ?_
    rfl
  have r : H.bp k (fun _ => inside x) = H.perm (repack k d j) (H.flip (H.rep k y)) := by
    refine ((Face.pack k _ (fun _ => (H.faces x).perm _)).perm _).ext
      ((f.perm _).perm _) fun n u => ?_
    rfl
  rw [l, r, (H.permRow _).dist_eq, dp_swap]

theorem fresh (x : H.Pt (d.prod ((fins K).prod j))) (g : ((fins K).prod d).GLQ) :
    H.dp (fins K) d _ g x ≤ cost (inside x) g +
      2 * H.dp (fins K) (fins K) _ (transpose K)
        (H.perm (j := (fins K).prod (d.prod j)) (swapOut ..) x) := by
  let y := H.bp (fins K) (fun _ => inside x)
  rw [← swap_cost, ← cost_bp (fins K), dp_eq]
  refine (dist_triangle4 _ y (H.act _ g y) _).trans ?_
  rw [(H.actRow _ g).dist_eq, dist_comm y (H.ap _ x)]
  unfold cost y
  linear_combination

abbrev turn (x : H.Pt (d.prod j)) := dist (H.rep d x) (H.flip (H.rep d x))

def joinK (k d j : Slots) :
    d.prod (k.prod (k.prod (d.prod j))) ≃ (k.prod d).prod ((k.prod d).prod j) where
  toFun p := ((p.2.1, p.1), (p.2.2.1, p.2.2.2.1), p.2.2.2.2)
  invFun p := (p.1.2, p.1.1, p.2.1.1, p.2.1.2, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def joinD (k d j : Slots) :
    k.prod (d.prod (d.prod (k.prod j))) ≃ (k.prod d).prod ((k.prod d).prod j) where
  toFun p := ((p.2.2.2.1, p.2.1), (p.1, p.2.2.1), p.2.2.2.2)
  invFun p := (p.2.1.1, p.1.2, p.2.1.2, p.1.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem turn_le (x : H.Pt (d.prod (k.prod j))) :
    turn (inside x) ≤ turn (H.flip x) + turn x := by
  let a := k.prod d
  let y := H.rep k (H.flip x)
  let z := H.rep d x
  have f := ((H.faces x).perm (j := a.prod j) (pull d k j)).rep a
  have g := ((H.faces x).perm (j := k.prod (d.prod j)) (swapOut ..)).rep k
  have h := (H.faces x).rep d
  have l : H.rep a (inside x) = H.perm (joinK k d j) (H.rep d y) := by
    refine f.ext ((g.rep d).perm _) fun _ _ => ?_
    exact Prod.forall.trans forall_comm
  have m : H.perm (joinK k d j) (H.rep d (H.flip y)) = H.perm (joinD k d j) (H.rep k z) := by
    refine (((g.perm _).rep d).perm _).ext ((h.rep k).perm _) fun _ _ => ?_
    exact forall_comm
  have r : H.flip (H.rep a (inside x)) = H.perm (joinD k d j) (H.rep k (H.flip z)) := by
    refine (f.perm _).ext (((h.perm _).rep k).perm _) fun _ _ => ?_
    exact Prod.forall
  unfold turn
  rw [r, l]
  refine (dist_triangle _ (H.perm (joinK k d j) (H.rep d (H.flip y))) _).trans ?_
  rw [(H.permRow _).dist_eq, (H.repRow _).dist_eq, m, (H.permRow _).dist_eq, (H.repRow _).dist_eq]
end OAI.NumberTheory.BSD.RADCOM.WalshCost
