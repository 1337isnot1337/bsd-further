module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Clip
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Walsh

/-! Expose a background register of a Hall point. Transposing this register
with a fresh copy transports the action from the copy to the register. -/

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

def front (d : Slots) (f : b ≃ k.prod c) : d.prod b ≃ k.prod (d.prod c) :=
  ((Equiv.refl d).prodCongr f).trans (swapOut ..)

def pair (d : Slots) (f : b ≃ k.prod c) : d.prod b ≃ (k.prod d).prod c :=
  (front d f).trans (Equiv.prodAssoc ..).symm

/-- Exchange a fresh register for one already present in the background.
The triangle inequality charges the exchange twice, once on either side
of the given gate. -/
lemma fresh {K : ℕ} [NeZero K] (f : b ≃ (fins K).prod c)
    (x : H.Pt (d.prod b)) (g : ((fins K).prod d).GLQ) :
    H.dp (fins K) d _ g x ≤ cost (H.perm (pair d f) x) g +
      2 * H.dp (fins K) (fins K) _ (transpose K) (H.perm (front d f) x) := by
  let k := fins K
  let r : (k.prod d).prod b ≃ (k.prod d).prod (k.prod c) :=
    (Equiv.refl (k.prod d)).prodCongr f
  let y := H.perm r (H.ap k x)
  let z := H.bp k (fun _ => H.perm (pair d f) x)
  have e : cost y g = H.dp k d _ g x := by
    have h : embed r g = extendGL (k.prod d) b g := by
      refine LinearEquiv.ext fun a => (relabel ℚ r).injective ?_
      rw [embed, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      rfl
    rw [split_cost, h]
  have swap : dist y z = H.dp k k _ (transpose K) (H.perm (front d f) x) := by
    let w := H.rep k (H.perm (front d f) x)
    have h := ((H.faces x).perm (front d f)).rep k
    have l : y = H.perm (repack k d c) w :=
      ((((H.faces x).rep k).perm _).perm _).ext (h.perm _) fun _ _ => Iff.rfl
    have r' : z = H.perm (repack k d c) (H.flip w) :=
      ((Face.pack k _ (fun _ => (H.faces x).perm _)).perm _).ext
        ((h.perm _).perm _) fun _ _ => Iff.rfl
    rw [l, r', (H.permRow _).dist_eq, dp_swap]
  rw [← e, ← swap, ← cost_bp k (H.perm (pair d f) x)]
  refine (dist_triangle4 _ z (H.act _ g z) _).trans ?_
  rw [(H.actRow _ g).dist_eq, dist_comm z y]
  unfold cost z
  linear_combination

end OAI.NumberTheory.BSD.RADCOM.WordPanel
