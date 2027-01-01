/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Average
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Marker action at a finite window

Exact except for marker composition and marker cover.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PairData.Packet

open Sheet

variable {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB]
variable {a : PairData} {T : Tower} {Y : TensorWalls C} (b : a.Packet T Y)
variable {s : Finset ℕ} {A H K I : HMat ℕ} {x y : T.A}

theorem mark_on :
    b.avg.mark s H A x :ₒ b.avg.X s A ⟶ b.avg.X s (A+H) := by
  simp only [avg, TensorWalls.X]
  exact Rack.shift_on ..

variable [T.Laws]

theorem mark (i : I ∈ b.w.F)
    (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A) (g : a.grade H) (u : x ∈ T.H H) :
    (b.rack s A).Moves (b.rack s (A+H)) I (I+H) (b.avg.mark s H A x)
      (b.W.mark s (H.pull a.P) (a.loc I A) (T.pull a.P x)) := by
  simp only [avg]
  refine Rack.moves_shift _ _ (w := (· + H))
    (u := fun i => b.W.mark s (H.pull a.P) (a.loc i A) (T.pull a.P x)) (fun _ h => ?_) i
  simp only [rack, Rack.sample, shift]
  exact (b.folded.laws.markLaws hs).on (a.vloc (b.w.valid _ h) hs v)
    (a.shifted _ g) (T.pull_mem a.substitute u)

theorem one (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A) :
    b.avg.mark s 0 A 1 = (b.avg.X s A).id :=
  (b.rack s A).test b.w.ne fun _ h =>
    (b.mark h hs v (a.frame.markClosed s).zero Tower.one_mem).compare (.id ..)
      (by
        rw [HMat.zero_pull, map_one]
        exact (b.folded.laws.markLaws hs).one (a.vloc (b.w.valid _ h) hs v))
      (by rw [add_zero]) (add_zero _)

theorem linear (hs : s ⊆ a.pad) :
    (b.avg.wall s).MarkLinear (a.finalDom s) (b.avg.mark s) :=
  fun A v x => (b.rack s A).test b.w.ne fun _ h =>
    (b.mark h hs v (a.frame.markClosed s).zero
      (show algebraMap KB T.A x ∈ T.H 0 from (Algebra.smul_def x (1:T.A)).trans (mul_one _) ▸
        (T.H 0).smul_mem x Tower.one_mem)).compare (.sca ..)
      (by
        rw [HMat.zero_pull, AlgHom.commutes]
        exact b.folded.laws.linear hs (a.vloc (b.w.valid _ h) hs v) x)
      (by rw [add_zero]) (add_zero _)

theorem add (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A)
    (g : a.grade H) (u : x ∈ T.H H) (u' : y ∈ T.H H) :
    b.avg.mark s H A (x+y) = b.avg.mark s H A x + b.avg.mark s H A y :=
  (b.rack s A).test b.w.ne fun _ h =>
    (b.mark h hs v g ((T.H _).add_mem u u')).matchOf
      ((b.mark h hs v g u).add (b.mark h hs v g u'))
      (by
        rw [map_add]
        exact (b.folded.laws.markLaws hs).add (a.vloc (b.w.valid _ h) hs v)
          (a.shifted _ g) (T.pull_mem a.substitute u) (T.pull_mem a.substitute u'))

theorem comm (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A)
    (g : a.grade H) (u : x ∈ T.H H)
    {p : Wall ℤ} (hp : (a.finalDom s).Step p) :
    b.avg.mark s H (A + p.wt) x ⊚ b.avg.d s p A =
      b.avg.d s p (A + H) ⊚ b.avg.mark s H A x := by
  refine (b.rack s A).test b.w.ne (fun I h => ?_)
  have i := b.w.valid I h
  exact ((b.mark h hs (a.frame.base.step v hp) g u).comp (b.d i hs v hp)).compare
    ((b.d (i.add g) hs (a.frame.mark v g) hp).comp (b.mark h hs v g u))
    (by
      rw [shift, move]
      exact (b.folded.laws.markLaws hs).comm (a.vloc i hs v) (a.shifted _ g)
        (T.pull_mem a.substitute u) ((a.dom hs).step hp)) (by rw [add_right_comm]) rfl

theorem compat : b.avg.MarkCompat a.pad a.finalDom WallDom.rat (fun _ => a.grade) Y := by
  intro s t A B H x hs ht e v w g u
  refine ((b.rack s A).tensor (Y.X t B)).test b.w.ne (fun I h => ?_)
  have i := b.w.valid I h
  exact ((b.mul (i.add g) hs ht e (a.frame.mark v g) w).comp
    ((b.mark h hs v g u).tensor_id _)).compare
    ((b.mark h (Finset.union_subset hs ht) (a.frame.add_union v w) g u).comp
     (b.mul i hs ht e v w))
    (by
      rw [shift, move]
      exact b.folded.laws.compat hs ht e (a.vloc i hs v) ((a.padDom ht).valid w)
        (a.shifted _ g) (T.pull_mem a.substitute u)) (by rw [add_right_comm]) rfl

open scoped Classical

theorem mul_error (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A)
    (g : a.grade H) (j : a.grade K) (u : x ∈ T.H H) (u' : y ∈ T.H K) :
    OAI.NumberTheory.HeckeWeil.AR.len (b.avg.mark s (H+K) A (y*x) -
      (b.avg.mark s K (A+H) y ⊚ b.avg.mark s H A x)) ≤ b.w.loss H * a.volume s A := by
  rw [Window.loss, mul_assoc]
  refine (b.rack s A).diff (b.piece_len hs v) b.mark_on.src _ ?_
  intro I h h'
  have i := b.w.valid I h
  have xy : y*x ∈ T.H (H+K) := by rw [mul_comm]; exact T.mul_mem u u'
  exact (b.mark h hs v (g.add j) xy).compare
    ((b.mark (not_not.mp h') hs (a.frame.mark v g) j u').comp (b.mark h hs v g u))
    (by
      rw [HMat.add_pull, map_mul, shift]
      exact (b.folded.laws.markLaws hs).mul (a.vloc i hs v) (a.shifted _ g)
        (a.shifted _ j) (T.pull_mem a.substitute u) (T.pull_mem a.substitute u'))
    (by rw [add_assoc]) (by rw [add_assoc])

theorem pencil_error [C.Ranked] (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A)
    (g : a.grade H) (j : H.Step) (p : T.Pencil H x y)
    (n : a.volume s A ≠ 0) :
    OAI.NumberTheory.HeckeWeil.AR.gap (b.avg.X s (A+H+H)).full
      ((b.avg.mark s H (A+H) y).im ⊔ (b.avg.mark s H (A+H) x).im) ≤
      b.w.loss (-H) * a.volume s (A+H+H) := by
  rw [Window.loss, mul_assoc]
  have v' := a.frame.mark v g
  refine (b.rack s _).bound (b.piece_len hs (a.frame.mark v' g)) _ ?_
  intro I h h'
  have hj : I - H ∈ b.w.F := by rw [sub_eq_add_neg]; exact not_not.mp h'
  -- Only the immediate predecessor has to be in the window. For the pullback we
  -- can read the folded system at the preceding grade even outside that window.
  have i := (b.w.valid I h).sub g
  have t := a.vloc (i.sub g) hs v
  have e := b.folded.laws.markLex hs t (a.shifted _ g) (j.pull a.substitute)
    (p.pull a.substitute)
  rw [← shift, sub_add_cancel] at e
  have on {u} (hu : u ∈ T.H H) :=
    (b.folded.laws.markLaws hs).on t (a.shifted _ g) (T.pull_mem a.substitute hu)
  rw [← shift, sub_add_cancel] at on
  refine (show I - H + H = I by simp) ▸
    (b.mark hj hs v' g p.right).cover (b.mark hj hs v' g p.left)
      (full e (on p.left) (on p.right)
        (b.mark hj hs v' g p.right).piece ?_)
  change (b.W.X s _).rk + (b.W.X s _).rk = (b.W.X s _).rk + _
  rw [b.folded.rk hs (a.vloc i hs v'), a.floc i hs v', sub_add_cancel,
    b.piece_len hs (a.frame.mark v' g) I h,
    b.folded.rk hs t, a.floc (i.sub g) hs v]
  obtain ⟨_, u, q, _, hp, rfl⟩ := j
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  have pos : 0 ≤ (q : ℝ) := by positivity
  exact a.para _ pos pos n b.w.scale

end OAI.NumberTheory.BSD.RADCOM.C05.PairData.Packet
