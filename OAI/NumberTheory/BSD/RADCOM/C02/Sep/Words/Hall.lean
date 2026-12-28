module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Binary
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Matrix
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Passive

/-! Row costs in the abstract Hall. A diagonal family of row operators
on repeated copies acts block by block. The repeated point is fixed by
all copy mixers. These statements use the Hall subspace windows. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WalshCost
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real
open SlotsLA
variable {D : ℕ} [NeZero D] {H : Hall} {i d : Slots}
local notation "F" => fins D

abbrev cost (x : H.Pt (d.prod i)) (g : d.GLQ) := dist x (H.act d g x)

lemma cost_tri (x : H.Pt (d.prod i)) (g t : d.GLQ) :
    cost x (g.trans t) ≤ cost x g + cost x t := by
  unfold cost
  rw [act_trans]
  have h := dist_triangle x (H.act d t x) (H.act d t (H.act d g x))
  rw [(H.actRow d t).dist_eq, add_comm] at h
  exact h

lemma conj (x : H.Pt (d.prod i)) (g f t : d.GLQ) (e : g.trans f = f.trans t) :
    |cost x g - cost x t| ≤ 2 * cost x f := by
  unfold cost
  have he : H.act d f (H.act d g x) = H.act d t (H.act d f x) := by
    rw [← act_trans, e, act_trans]
  rw [← (H.actRow d f).dist_eq x (H.act d g x), he]
  exact (abs_sub_le_iff.mpr ⟨by
    linarith only [dist_triangle4 (H.act d f x) x (H.act d t x) (H.act d t (H.act d f x)),
      (H.actRow d t).dist_eq x (H.act d f x), dist_comm x (H.act d f x)], by
    linarith only [dist_triangle4 x (H.act d f x) (H.act d t (H.act d f x)) (H.act d t x),
      (H.actRow d t).dist_eq (H.act d f x) x, dist_comm x (H.act d f x)]⟩)

lemma phase_add (a b : ZMod 2) : phase (a + b) = phase a * phase b := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl|rfl <;>
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl | rfl <;>
      simp [phase, show (1 : ZMod 2) + 1 = 0 by decide]

abbrev z (a : Fin D → ZMod 2) (x : H.Pt ((F).prod i)) := H.act F (signGate a) x

lemma zzero (x : H.Pt ((F).prod i)) : z 0 x = x := by
  have e : signGate (0 : Fin D → ZMod 2) = LinearEquiv.refl .. :=
    LinearEquiv.ext (fun v => funext fun j => by
      change phase 0 * v j = v j
      simp [phase])
  rw [z, e, act_refl]

lemma zadd (a b : Fin D → ZMod 2) (x : H.Pt ((F).prod i)) :
    z (a + b) x = z a (z b x) := by
  have e : signGate (a + b) = (signGate b).trans (signGate a) := by
    refine LinearEquiv.ext fun v => funext fun j => ?_
    change phase (a j + b j) * v j = phase (a j) * (phase (b j) * v j)
    rw [phase_add, mul_assoc]
  rw [z, e, act_trans]

/-- CAT(0) quadrilateral inequality on the orbit of commuting signs. -/
lemma zsub (x : H.Pt ((F).prod i)) (a b : Fin D → ZMod 2) :
    dist x (z (a + b) x) ^ 2 ≤ dist x (z a x) ^ 2 + dist x (z b x) ^ 2 := by
  have du : dist (z a x) (z (a + b) x) = dist x (z b x) := by
    rw [zadd, (H.actRow _ _).dist_eq]
  have dv : dist (z b x) (z (a + b) x) = dist x (z a x) := by
    rw [add_comm, zadd, (H.actRow _ _).dist_eq]
  have uv : dist (z a x) (z b x) = dist x (z (a + b) x) := by
    rw [zadd, ← (H.actRow F (signGate a)).dist_eq x]
    have e : z a (z a (z b x)) = z b x := by
      have ha : a + a = 0 := by
        ext j
        exact (by decide : ∀ b : ZMod 2, b + b = 0) _
      rw [← zadd, ha, zzero]
    exact (congrArg (dist (z a x)) e).symm
  have p := half_cn x (z (a + b) x) (z a x)
  have q := half_cn x (z (a + b) x) (z b x)
  have r := half_cn (z a x) (z b x) (halfChord x (z (a + b) x))
  rw [du, dist_comm _ x] at p
  rw [dv, dist_comm _ x] at q
  rw [uv, dist_comm _ (z a x), dist_comm _ (z b x)] at r
  linarith only [p, q, r, sq_nonneg (dist (halfChord x (z (a + b) x)) (halfChord (z a x) (z b x)))]

lemma local_act (x : H.Pt ((F).prod i)) (b : Fin D → Gate D) :
    H.act ((F).prod F) (localGates b) (H.ap F x) =
      H.perm (Equiv.prodAssoc ..).symm (H.pack F _ (fun j => H.act F (b j) x)) := by
  apply ((((H.faces x).rep F).perm _).mix _).ext
    ((Face.pack _ _ (fun j => (H.faces x).mix _)).perm _)
  intro n u
  refine forall_congr' fun j => ?_
  have e : (fun p : (F).prod i =>
    expand _ (extendGL ((F).prod F) i (localGates b)).symm.toLinearMap u ((j, p.1), p.2)) =
    expand _ (extendGL F i (b j)).symm.toLinearMap (fun p => u ((j, p.1), p.2)) := by
    funext p; apply dual_ext; intro φ
    rw [eval_expand, eval_expand]
    rfl
  exact iff_of_eq (congrArg (· ∈ H.shape x n) e)

lemma cost_local (x : H.Pt ((F).prod i)) (b : Fin D → Gate D)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ j, cost x (b j) ≤ r) :
    cost (H.ap F x) (localGates b) ≤ r := by
  unfold cost
  rw [local_act]
  refine le_of_sq_le_sq ?_ hr
  rw [ap, (H.permRow _).dist_eq, Hall.rep, pack, H.dist_stack,
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => pow_le_pow_left₀ dist_nonneg (hb j) 2)

lemma copy_fix (x : H.Pt ((F).prod i)) (b : Gate D) : cost (H.ap F x) (copyGate b) = 0 := by
  have e : H.act ((F).prod F) (copyGate b) (H.ap F x) =
      H.perm (Equiv.prodAssoc ..).symm (H.act F b (H.rep F x)) := by
    apply ((((H.faces x).rep F).perm _).mix _).ext
      ((((H.faces x).rep F).mix _).perm _)
    intro n u
    have e : (fun j : (F).prod ((F).prod i) =>
      expand _ (extendGL ((F).prod F) i (copyGate b)).symm.toLinearMap u ((j.1, j.2.1), j.2.2)) =
      expand _ (extendGL F ((F).prod i) b).symm.toLinearMap (fun j => u ((j.1, j.2.1), j.2.2)) := by
      funext j; apply dual_ext; intro φ
      rw [eval_expand, eval_expand]; rfl
    exact iff_of_eq (congrArg (· ∈ rack F (H.shape x n)) e)
  unfold cost
  rw [e, (H.passive_rep F x).act, dist_self]

end OAI.NumberTheory.BSD.RADCOM.WalshCost
