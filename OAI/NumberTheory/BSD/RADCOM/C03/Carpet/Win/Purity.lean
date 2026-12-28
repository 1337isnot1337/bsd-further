/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Potential

/-!
# Purity and stability of the winner

Induct on the ticket whose score we want to protect. If no step lowers
an earlier score, the current ticket has nonpositive error on every cut.
We prove that its error vanishes on all votes by induction on requests
and their references. Each vote is a marker after linearizing its bonus.

Density extends vanishing to every cut. This gives the step score bound
for the current ticket and, after induction, purity of the winning carpet.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {σ : Setup P}
variable (Q : Carpet S) {A B C : S.Obj}

lemma error_supermod (x y : Q.Cut A) (z : Q.Cut B) :
    Q.error x z + Q.error y z ≤ Q.error (x ⊓ y) z + Q.error (x ⊔ y) z := by
  unfold error box
  rw [sub_add_sub_comm, sub_add_sub_comm (len (_ ⊓ _)) (_ * _) (len (_ ⊓ _)),
    ← add_mul, ← add_mul, len_val x y, Q.right_inf, Q.right_sup]
  exact sub_le_sub (Tint.inf_pair ..) le_rfl

lemma error_left (A) (y : Q.Cut B) (z : Q.Cut C) :
    Q.error (Q.left A y) z = Q.rk A * Q.error y z := by
  have h := Q.box_assoc (⊤ : Q.Cut A) y z
  rw [Q.top_box, Q.top_box] at h
  rw [error, error, ← Q.len_map_transport (mul_assoc A B C), h, Q.len_left, Q.len_left]
  ring

lemma error_right (x : Q.Cut A) (B) (z : Q.Cut C) :
    Q.error (Q.right x B) z = Q.rk B * Q.error x z := by
  rw [← Q.error_iso (S.braid_iso A B), Q.braid_right, Q.error_left]

lemma continuous_error (A B) :
    Continuous (fun p : Q.Cut A × Q.Cut B => Q.error p.1 p.2) :=
  ((((Q.scales_right A B).lipschitz.continuous.comp continuous_fst).inf
    ((Q.scales_left A B).lipschitz.continuous.comp continuous_snd)).len).sub
    (continuous_fst.len.mul continuous_snd.len)

lemma Trial.error_comap (T : Trial σ) (f : S.Hom A B) (y) (z : T.Q.Cut C) :
    T.Q.error (T.Q.comap f y) z =
      T.Q.error (T.e.cut (P.map f ⊤) ⊓ y) z := by
  rw [T.Q.error_comm, T.Q.error_comm (_ ⊓ _)]
  have image : T.Q.map (S.whisker C f) (T.Q.right z A) =
      T.Q.box z (T.e.cut (P.map f ⊤)) := by
    rw [← T.map_box, T.e.top, T.Q.box_top]
  have h := T.Q.rank_nullity (S.whisker C f) (T.Q.right z A) (T.Q.left C y)
  rw [← T.Q.left_comap, image, T.Q.box_inf_left, T.orth, T.Q.len_right, ← box] at h
  have k := T.Q.rank_nullity f ⊤ y
  rw [top_inf_eq, ← T.e.top, ← T.e.map, T.e.top] at k
  unfold error
  linear_combination len z * k - h

namespace Ballot

variable {W : Ballot σ}

lemma err_cut (W : Ballot σ) (i : Ticket P) (x : P.Cut A) : W.err i (W.e.cut x) = 0 := by
  rw [err, W.Q.error_comm, W.Q.error_eq_zero]
  exact W.orth ..

/-- For nonpositive error, a preimage of a zero-error cut has zero error.
Intersecting with the image of the whole source cannot decrease the error. -/
lemma err_comap {i : Ticket P} (nonpos : ∀ x : W.Q.Cut B, W.err i x ≤ 0)
    (f : S.Hom A B) {y} (hy : W.err i y = 0) : W.err i (W.Q.comap f y) = 0 := by
  let x := W.e.cut (P.map f ⊤)
  have h : W.err i x + W.err i y ≤ W.err i (x ⊓ y) + W.err i (x ⊔ y) :=
    W.Q.error_supermod ..
  have hx : W.err i x = 0 := W.err_cut i _
  rw [hx, hy, zero_add] at h
  rw [err, W.error_comap]
  exact le_antisymm (nonpos (x ⊓ y)) (h.trans (add_le_of_nonpos_right (nonpos (x ⊔ y))))

namespace Winner

variable (hw : W.Winner)
include hw

lemma vote_opt (r : Request P A) :
    (W.Q.dyed (W.tint r)).Opt (r.strike - 2 * r.beta * len (W.vote r)) (W.vote r) := by
  refine (W.Q.full_dyed _).opt_iff.mpr ⟨W.reg_vote _, fun x hx => ?_⟩
  have h := hw.toSharp.optimal r hx
  rw [objective_eq, objective_eq, Deg.score, Deg.score] at h
  rw [Deg.score, Deg.score]
  linarith only [h, mul_nonneg r.pos.le (sq_nonneg (len x - len (W.vote r)))]

lemma F_top_zero {i : Ticket P} {s : Tint (W.Q.Cut A)}
    (hu : W.err i s.u = 0) (hv : W.err i s.v = 0) : W.F i s ⊤ = 0 := by
  rw [hw.F_top, hu, hv, add_zero, mul_zero]

/-- Fix the ticket and follow the construction of the vote, including its references. -/
lemma err_vote_of_earlier {i : Ticket P}
    (prior : ∀ {B} (t : Tint (W.Q.Cut B)), Earlier hw i t)
    (r : Request P A) : W.err i (W.vote r) = 0 := by
  induction r using Request.rec (motive_2 := fun _ u => W.err i (W.read u) = 0) with
  | mk u v w hw' t β hβ hu hv =>
    let r : Request P _ := .mk u v w hw' t β hβ
    have top := hw.F_top_zero (i := i) (s := W.tint r) hu hv
    let p : W.Mark (W.tint r) := ⟨_, _, hw.vote_opt r⟩
    exact (vanish (prior (W.tint r)) (fun q => stable_sign prior q.x) top p).1
  | old x _ => exact W.err_cut i x
  | gen _ h => exact h
  | cyl r B h =>
    rw [read, err, W.Q.error_right]
    unfold err at h
    rw [h, mul_zero]
  | pre f _ h => exact err_comap (stable_sign prior) f h

/-- At each ticket we obtain orthogonality against every cut and the score
bound needed by later tickets. -/
lemma stable (i : Ticket P) :
    (∀ {A} (x : W.Q.Cut A), W.err i x = 0) ∧
    (∀ {A} {s : Tint (W.Q.Cut A)} (m : W.Step s), W.score i ≤ (m.ballot hw).score i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have prior {A} (s : Tint (W.Q.Cut A)) : Earlier hw i s :=
      fun m j hj => (ih j hj).2 m
    have zero {A} (x : W.Q.Cut A) : W.err i x = 0 := by
      have cont : Continuous (fun y : W.Q.Cut A => W.err i y) :=
        (W.Q.continuous_error A i.A).comp (continuous_id.prodMk continuous_const)
      exact (hw.dense A).induction_on (p := fun y => W.err i y = 0) x
        (isClosed_eq cont continuous_const) (hw.err_vote_of_earlier prior)
    refine ⟨zero, ?_⟩
    intro A s m
    exact step_good (prior s) (fun p => (zero p.x).le)
      (hw.F_top_zero (s := s) (zero s.u) (zero s.v)) m

lemma err_zero (i : Ticket P) (x : W.Q.Cut A) : W.err i x = 0 :=
  (hw.stable i).1 x

lemma pure : W.Q.Pure where
  len_box {A B} x y := by
    apply (W.Q.error_eq_zero ..).mp
    have cont : Continuous (fun z : W.Q.Cut B => W.Q.error x z) :=
      (W.Q.continuous_error A B).comp (continuous_const.prodMk continuous_id)
    exact (hw.dense B).induction_on (p := fun z => W.Q.error x z = 0) y
      (isClosed_eq cont continuous_const) (fun r => hw.err_zero r.ticket x)

lemma step_score {s : Tint (W.Q.Cut A)} (m : W.Step s) (i) :
    W.score i ≤ (m.ballot hw).score i :=
  (hw.stable i).2 m

/-- Dot transform estimate on small steps. -/
lemma step_uniform (t : Tint (W.Q.Cut B)) {K : Set ℝ} (hc : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ {s : Tint (W.Q.Cut A)} (m : W.Step s), m.mesh ≤ δ →
      ∀ u ∈ K,
        ((m.lens hw).Q.dyed (t.map (m.lens hw).dot)).H u ≤
          (W.Q.dyed t).H u + ε := by
  obtain ⟨δ, hδ, h⟩ := hw.sharp_uniform t hc hε
  refine ⟨δ, hδ, fun m hm => h (m.ballot hw) hm (hw.step_score m)
    (m.lens hw).dot ?_ (fun _ => rfl)⟩
  have sc := (m.lens hw).scales_dot (A := B)
    (fun _ => hw.pure.len_box ..) (fun _ => hw.pure.len_box ..)
  exact Isometry.of_dist_eq fun x y => (sc.dist_eq x y).trans (mul_one _)

end Winner
end Ballot
end OAI.NumberTheory.BSD.RADCOM.Carpet
