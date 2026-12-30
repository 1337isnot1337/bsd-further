/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Sprint

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Amp

variable
  {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H]
  {K : Subgroup G} {J : Subgroup H} {A : Amp G} {B : Amp H} {X : Type*}
  [Mul X] [TopologicalSpace X] [ContinuousMul X]

lemma Avg.push_common (a : A.Avg K) (b : B.Avg J)
    {p : G → X} (cp : Continuous p) (mp : ∀ x ∈ K, ∀ y ∈ K, p (x*y) = p x * p y)
    {q : H → X} (cq : Continuous q) (mq : ∀ x ∈ J, ∀ y ∈ J, q (x*y) = q x * q y)
    (e : p '' K = q '' J) :
    A.push p = B.push q := by
  ext f hf
  rw [push_apply _ cp hf, push_apply _ cq hf]
  trans B (fun y => A fun x => f (p x * q y))
  · symm
    refine Eq.trans (b.within (by fun_prop) (continuous_const
      (y := A (fun x => f (p x)))) (fun y hy => ?_)) (by rw [eval_const, b.mass, one_mul])
    obtain ⟨z,hz,h⟩ := e.symm.subset ⟨y,hy,rfl⟩
    refine Eq.trans (a.within (by fun_prop)
      (show Continuous (fun x => f (p (x*z))) by fun_prop)
      (fun x hx => by rw [mp x hx z hz, h])) ?_
    rw [← mul_point_apply (f := fun x => f (p x)) _ _ (by fun_prop), a.right z hz]
  rw [B.swap A (by fun_prop)]
  refine Eq.trans (a.within (by fun_prop) (continuous_const
    (y := B (fun y => f (q y)))) (fun x hx => ?_)) (by rw [eval_const, a.mass, one_mul])
  obtain ⟨z,hz,h⟩ := e.subset ⟨x,hx,rfl⟩
  refine Eq.trans (b.within (by fun_prop)
    (show Continuous (fun y => f (q (z*y))) by fun_prop)
    (fun y hy => by rw [mq z hz y hy, h])) ?_
  rw [← point_mul_apply (f := fun y => f (q y)) _ _ (by fun_prop), b.left z hz]

end Amp

open GL2

private lemma fold_lower {R : Type*} [CommRing R] (s : R →+* R) (n : ℕ) (x : GL2 R)
    (xb : x.b = 0) :
    (bfold (GL2.map s) n x).a = bfold s n x.a ∧ (bfold (GL2.map s) n x).b = 0 ∧
    (bfold (GL2.map s) n x).d = bfold s n x.d := by
  induction n generalizing x with
  | zero => simp [bfold_zero]
  | succ n ih =>
    obtain ⟨ha,hb,hd⟩ := ih (GL2.map s x) (by simp [xb])
    simp [bfold_succ', xb, ha, hb, hd]

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (v : Spot K (some p))

private def skins (x : GL2 v.F) : v.F := det x

private lemma skins_cont : Continuous v.skins := by unfold skins; fun_prop

private lemma toskins :
    (Amp.sub (v.flap 0)).push (fun x => (x.a,x.d)) =
      ((Amp.sub v.ballG).prod (Amp.sub v.ballG)).push (Prod.map v.skins v.skins) := by
  have ball := avg_sub v.ballG_compact
  refine (avg_sub (v.flap_compact 0)).push_common (ball.prod ball) (by fun_prop) ?_
    (v.skins_cont.prodMap v.skins_cont) ?_ ?_
  · intro x hx y hy
    simp [(v.flap_zero.mp hx).2, (v.flap_zero.mp hy).2]
  · rintro ⟨x,y⟩ _ ⟨a,b⟩ _; simp [skins]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ha,hd⟩ := v.iw_diagonal hx.1
    refine ⟨(diagA (Units.mk0 x.a (norm_pos_iff.mp (ha.symm ▸ one_pos))),
      diagA (Units.mk0 x.d (norm_pos_iff.mp (hd.symm ▸ one_pos)))),
      ⟨diagA_mem_ballG.mpr ha, diagA_mem_ballG.mpr hd⟩, ?_⟩
    simp [skins]
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨diagA (det x) * diagD (det y), v.flap_zero.mpr
      ⟨v.iw.mul_mem (v.diagA_mem_iw.mpr (mem_ballG.mp hx).2.2.2.2)
        (v.diagD_mem_iw.mpr (mem_ballG.mp hy).2.2.2.2), by simp⟩, by simp [skins]⟩

/--
Characteristic polynomial with the given two roots delayed by the
positive exponents.
-/
def brass (m k : ℕ) (z : v.F × v.F) : v.F × v.F :=
  let a := (p.val : v.F) ^ k * (p.val : v.F) ^ m * z.1
  let b := (p.val : v.F) ^ k * z.2
  (a + b, a * b)

@[fun_prop] lemma brass_cont (m k : ℕ) : Continuous (v.brass m k) := by unfold brass; fun_prop

def dye (s : v.F →+* v.F) (d : ℕ) : Amp v.F := (Amp.sub v.ballG).push (fun x => (stamp s d x).2)

private lemma fdet (s : v.F →+* v.F) (d : ℕ) (x : GL2 v.F) :
    bfold s d (v.skins x) = (stamp s d x).2 :=
  (map_bfold ((Units.coeHom _).comp det)
    (σ := GL2.map s) (τ := s) (by simp) _ _).symm

lemma lower_stamp (s : v.F →+* v.F) (d m k : ℕ)
    {x : GL2 v.F} (xb : x.b = 0) :
    stamp s d (v.leadD m k * x) =
      v.brass (d*m) (d*k) (bfold s d x.a, bfold s d x.d) := by
  obtain ⟨ha,hb,hd⟩ := fold_lower s d (v.leadD m k * x) (by simp [leadD,xb,-map_pow])
  have mul (a b) : bfold s d (a*b) = bfold s d a * bfold s d b :=
    bfold_mul s a b (fun _ _ => Commute.all _ _) d
  have fixed (n : ℕ) : bfold s d ((p.val : v.F)^n) = (p.val : v.F)^(d*n) := by
    rw [bfold_fixed (by simp), ← pow_mul, mul_comm n]
  rw [stamp, traceDet, val_det, ha, hd, hb]
  simp [leadD,brass,-map_pow,mul,fixed]

lemma ratchet_id : v.Ratchet (RingHom.id v.F) 1 := ⟨one_pos,fun _ => rfl, fun _ => rfl⟩

namespace Ratchet
variable {v} {s : v.F →+* v.F} {d : ℕ} (h : v.Ratchet s d)
include h

/-- For a positive diagonal exponent, every twisted trace and determinant on
the Iwahori double coset already occurs with a lower triangular right factor. -/
lemma exists_lower_same_stamp (m k : ℕ) (hm : 0 < m)
    {a b : GL2 v.F} (ha : a ∈ v.iw) (hb : b ∈ v.iw) :
    ∃ x ∈ v.flap 0, stamp s d (a * v.leadD m k * b) = stamp s d (v.leadD m k * x) := by
  let f (x : GL2 v.F) := stamp s d (v.leadD m k * x)
  have rotate (y z) : stamp s d (y * v.leadD m k * z) = f (z * GL2.map s y) := by
    unfold f stamp
    rw [mul_assoc, bfold_traceDet_mul s h.per, mul_assoc]
  rw [rotate]
  have hi : GL2.map s a ∈ v.iw := by
    rw [← v.flap_one, h.map_mem_flap, v.flap_one]
    exact ha
  let u := b * GL2.map s a
  have cf : Continuous f := by
    unfold f
    exact (continuous_stamp s d h.cont).comp (continuous_const.mul continuous_id)
  -- Minimize the norm of the upper-right entry in the compact fiber of f.
  obtain ⟨x, ⟨hx, he⟩, hmin⟩ :=
    (v.iw_compact.inter_right (isClosed_eq cf (continuous_const (y := f u)))).exists_isMinOn
      ⟨u, v.iw.mul_mem hb hi, rfl⟩ continuous_b.norm.continuousOn
  change f x = f u at he
  refine ⟨x, v.flap_zero.mpr ⟨hx, ?_⟩, he.symm⟩
  by_contra ne
  let q := ‖(v.pi : v.F)‖ ^ m
  have hq : q < 1 := pow_lt_one₀ (norm_nonneg _) (by simpa using v.norm_p_lt_one) hm.ne'
  have pos := norm_pos_iff.mpr ne
  have nonneg : 0 ≤ q * ‖x.b‖ := mul_nonneg (pow_nonneg (norm_nonneg _) _) pos.le
  -- Moving the left factor to the right preserves f and contracts the entry.
  obtain ⟨y, hy, z, hz, e⟩ := v.leadD_front (m := m) (k := k) pos.le
    (mem_ballG.mp hx.1).2.1 (show x ∈ v.flap ‖x.b‖ from ⟨hx, le_max_left ..⟩)
  have hsmall := (v.flap (q * ‖x.b‖)).mul_mem (v.flap_mono nonneg hz)
    ((h.map_mem_flap _ _).mpr hy)
  have eq : f (z * GL2.map s y) = f u := by
    rw [← rotate, ← e]
    exact he
  have bound : ‖(z * GL2.map s y).b‖ ≤ q * ‖x.b‖ := by
    simpa only [max_eq_left nonneg] using hsmall.2
  exact (mul_lt_of_lt_one_left pos hq).not_ge ((hmin ⟨hsmall.1, eq⟩).trans bound)

lemma sprint_stamp (m k : ℕ) (hm : 0 < m) :
    (v.sprint m k).push (stamp s d) =
      ((v.dye s d).prod (v.dye s d)).push (v.brass (d*m) (d*k)) := by
  have c := h.cont
  have stamp_det : Continuous fun x => (stamp s d x).2 := by fun_prop
  have pair : ((Amp.sub (v.flap 0)).push (fun x => (x.a,x.d))).push
        (Prod.map (bfold s d) (bfold s d)) = (v.dye s d).prod (v.dye s d) := by
    rw [dye, prod_push _ _ stamp_det stamp_det, v.toskins,
      push_push _ (v.skins_cont.prodMap v.skins_cont)
        ((continuous_bfold c d).prodMap (continuous_bfold c d))]
    refine congrArg (fun p => ((Amp.sub v.ballG).prod (Amp.sub v.ballG)).push p) ?_
    ext z <;> exact v.fdet ..
  rw [h.sprint_reduce _ _ hm, point_mul_push,
    push_push _ (by fun_prop) (by fun_prop),
    ← pair, push_push _ ((continuous_bfold c d).prodMap (continuous_bfold c d)) (by fun_prop),
    push_push _ (by fun_prop) (by fun_prop)]
  exact (sub_within _).push_eq (by fun_prop) (by fun_prop)
    (fun x hx => v.lower_stamp _ _ _ _ (v.flap_zero.mp hx).2)

end Ratchet

lemma sprint_plain (m k : ℕ) (hm : 0 < m) :
    (v.sprint m k).push traceDet =
      ((v.dye (RingHom.id _) 1).prod (v.dye (RingHom.id _) 1)).push (v.brass m k) := by
  simpa only [funext (stamp_one _), one_mul] using v.ratchet_id.sprint_stamp m k hm

end Spot

end OAI.NumberTheory.RankCircuits.LT
