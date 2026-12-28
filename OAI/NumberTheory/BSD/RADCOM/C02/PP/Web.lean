/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Extension
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Auxiliary

/-! # Final web, splits and point map -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

namespace Target
open OAI.NumberTheory.HeckeWeil.AR Layout Obj

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]
open OAI.NumberTheory.HeckeWeil.G

/-- The final web. -/
@[instance_reducible]
def web (E : Env X) [E.Laws] : Web (realm ι τ) where
  Pt a := Space E a.1 a.2
  act g := act g.1 g.2
  ten := tensor
  act_id := act_id
  act_seq _ _ x := act_trans _ _ _ _ x
  act_par _ _ x y := tensor_act _ _ _ _ x y
  act_swap := tensor_swap
  act_assoc := tensor_assoc
  act_unitor := tensor_unit
  act_zero _ := motion_zero ..
  dist_act _ := motion_dist _ _
  ten_zero _ _ := tensor_zero
  dist_ten_r := tensor_dist

instance : Lat (web E) where
  comparison a :=
    inferInstanceAs (OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (Space E a.1 a.2))
  complete a := inferInstanceAs (CompleteSpace (Space E a.1 a.2))
  kit a := LatKit.of (Space E a.1 a.2)
  rate_one _ := (reach_final E).rate_one
  act_inf _ := act_inf _ _
  act_shift _ := motion_shift _ _
  inf_ten := inf_tensor
  shift_ten := tensor_shift

instance : AllTight (web E) where
  tight {a} x := BT.tight (X := Space E a.1 a.2) x

def point (E : Env X) [E.Laws] : Realizer X (web E) := fun _ _ x => put (letter E x)

lemma point_gen {x : X A L} (hx : E.Gen x) : point E x = put (atom hx) := by
  rw [point, letter_eq hx]

open Filter Topology Optics

/-! ## Testing the tensor probe on presentations

We work before completion for all operations on the right. The only continuity step
in direct-sum additivity is in the left input of the probe. -/
private lemma size_sum (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) :
    mass (A.sum B) * size (put (sum b P Q)) ^ 2 =
      mass A * size (put P) ^ 2 + mass B * size (put Q) ^ 2 := by
  simp only [size, ← put_zero, ← sum_zero b, dist_put, Reach.d_sum]

variable (v : web E (row Z N))

/-- Probe residue weighted by row mass, additive under direct sum. -/
private def weighted (P : Obj E A L) := mass A * Moment.residue v (put P : web E (row A L))

private lemma weighted_sum (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) :
    weighted v (sum b P Q) = weighted v P + weighted v Q := by
  have mixed :
      mass (A.sum B) * size (tensor v (put (sum b P Q))) ^ 2 =
        mass A * size (tensor v (put P)) ^ 2 + mass B * size (tensor v (put Q)) ^ 2 := by
    revert v
    refine extend₁ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro U
    have d := size_sum (Bal.rfl.prod b) (ten U P) (ten U Q)
    rw [← ten_sum b, ← move_refl_right, ← motion_put, size, ← motion_zero (.prodAdd Z A B) (.refl _),
      motion_dist] at d
    rw [tensor_put, tensor_put, tensor_put]
    apply mul_left_cancel₀ (mass_ne Z)
    simpa only [size, mass_sum, mass_prod, mul_add, add_mul, mul_assoc] using d
  have ell : mass (A.sum B) * len (put (sum b P Q)) =
      mass A * len (put P) + mass B * len (put Q) := by
    rw [put_len, put_len, put_len, (regular_final E).sum_eq]
  simp only [weighted, Moment.residue, probe, coupling, Web.ten_zero, dist_origin_left]
  linear_combination mixed / 2 - size_sum b P Q / 2 - len v * ell -
    (size v ^ 2 / 2) * mass_sum A B

private lemma weighted_lift (t : ℝ) : weighted v ((0 : Obj E A L).lift t) = 0 := by
  rw [weighted, Moment.residue, put_lift, put_zero, probe_shift, probe_zero, len_shift,
    Lat.rate_one, len_zero, len_zero]
  ring

private def crop (P : Obj E A L) (t : ℝ) :=
  P ⊓ (0 : Obj E A L).lift t ⊔ (0 : Obj E A L).lift (-t)

private lemma put_crop (P : Obj E A L) (t : ℝ) :
    put (crop P t) = clip (put P) (-t) t := by
  rw [crop, put_sup, put_inf, put_lift, put_lift, put_zero]
  rfl

private def levels (b : Bal A B) (t : ℝ) : Obj E (A.sum B) L :=
  sum b ((0 : Obj E A L).lift (-t)) ((0 : Obj E B L).lift t)

private lemma crop_split (b : Bal A B) (P : Obj E (A.sum B) L) {t : ℝ} (ht : 0 < t) :
    crop P t ⊔ levels b t = sum b (proj (.std b) (crop P t)) ((0 : Obj E B L).lift t) ∧
    crop P t ⊓ levels b t = sum b ((0 : Obj E A L).lift (-t)) (ker (.std b) (crop P t)) := by
  apply splitting
  · rw [sum_lift, sum_zero]
    exact le_sup_right
  · rw [sum_lift, sum_zero]
    exact sup_le inf_le_right (lift_mono _ (neg_le_self ht.le))

private lemma continuous_residue : Continuous (Moment.residue (B := row A L) v) := by
  unfold Moment.residue probe coupling
  fun_prop

/-- Scaled contractions on presentations carry a clipping sequence to the same limit
as the original presentation. No extension of the operator is needed. -/
private lemma weighted_limit (f : Obj E A L → Obj E B L)
    (h : ∀ P Q, mass B * (reach_final E).d (f P) (f Q) ^ 2 ≤
      mass A * (reach_final E).d P Q ^ 2) (P : Obj E A L) :
    Tendsto (fun t => weighted v (f (crop P t))) atTop (𝓝 (weighted v (f P))) := by
  suffices a : Tendsto (fun t => put (f (crop P t))) atTop (𝓝 (put (f P))) from
    (((continuous_residue v).tendsto _).comp a).const_mul _
  have g := tendsto_iff_dist_tendsto_zero.mp (bt_tight (put P)).tendsto_clip
  have k := (((g.pow 2).const_mul (mass A)).div_const (mass B)).sqrt
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, Real.sqrt_zero] at k
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) k)
  apply Real.le_sqrt_of_sq_le
  rw [← put_crop, le_div_iff₀' (mass_pos B)]
  exact h _ _

/-- Joining the clipped presentation to the two levels retains its projected
component. The remaining block is an anchor and contributes zero. -/
private lemma weighted_proj_limit (b : Bal A B) (P : Obj E (A.sum B) L) :
    Tendsto (fun t => weighted v (crop P t ⊔ levels b t)) atTop (𝓝 (weighted v (proj (.std b) P))) := by
  refine (weighted_limit v (proj (.std b)) ((reach_final E).d_proj _) P).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [(crop_split b P ht).1, weighted_sum, weighted_lift, add_zero]

/-- The meet similarly retains the kernel. Use modularity before taking the limit. -/
private lemma weighted_grade (b : Bal A B) (P : Obj E (A.sum B) L) :
    weighted v (ker (.std b) P) + weighted v (proj (.std b) P) = weighted v P := by
  have lim := weighted_limit v (ker (.std b)) ((reach_final E).d_ker _) P
  have lim' := ((continuous_residue v).tendsto (put P)).comp (bt_tight _).tendsto_clip
  refine tendsto_nhds_unique_of_eventuallyEq
    (lim.add (weighted_proj_limit v b P)) (lim'.const_mul (mass (A.sum B))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have j := congrArg (weighted v) (crop_split b P ht).2
  rw [weighted_sum, weighted_lift, zero_add] at j
  have k : weighted v (levels b t : Obj E _ L) = 0 := by
    rw [levels, weighted_sum, weighted_lift, weighted_lift, zero_add]
  rw [← j, ← add_zero (mass _ * _), ← k]
  simp only [weighted, Moment.residue, Function.comp_apply, put_inf, put_sup, ← mul_add]
  rw [← put_crop P t, ← add_sub_add_comm, ← add_sub_add_comm, probe_modular, ← mul_add,
    len_val, mul_add]

private lemma axis_align (b : Bal A B) {t : ℝ} (ht : 0 < t) :
    shift (0 ⊓ put (levels b t : Obj E _ L)) t = 0 ⊔ put (levels b t : Obj E _ L) := by
  have a : crop (0 : Obj E (A.sum B) L) t = 0 := by
    have l := lift_mono (0 : Obj E (A.sum B) L) (neg_nonpos.mpr ht.le)
    have h := lift_mono (0 : Obj E (A.sum B) L) ht.le
    rw [lift_zero] at l h
    rw [crop, inf_eq_left.mpr h, sup_eq_left.mpr l]
  obtain ⟨j,m⟩ := crop_split b (0 : Obj E _ L) ht
  rw [a, ker_zero] at m
  rw [a, proj_zero] at j
  rw [← put_zero, ← put_inf, ← put_sup, m, j, ← put_lift, ← sum_lift, lift_lift,
    neg_add_cancel, lift_zero]

lemma graded (E : Env X) [E.Laws] : Graded E (point E) := by
  rintro ⟨Z,N⟩ v tests A L
  -- Every spot is a projection of a generator.
  have spot {A} (P : Obj E A L) (s : Spot P) : weighted v P = 0 := by
    obtain ⟨B,b,x,hx,rfl⟩ := s.std
    have T := tests b hx
    have ax (t : ℝ) :
        shift (point E (X.sum (X.lift (X A L).o (-2*t)) (X B L).o)) t = put (levels b t) := by
      have g := (Env.Laws.gen_o (E := E) A L).lift (-2*t)
      rw [point_gen (g.sum (Env.Laws.gen_o ..) b), ← sum_atom _ g (Env.Laws.gen_o ..),
        ← put_lift, ← sum_lift]
      change put (sum b (((0 : Obj E A L).lift (-2*t)).lift t) _) = _
      rw [lift_lift, show -2*t+t = -t by ring]
      rfl
    simp only [Moment.Test, ax, point_gen hx] at T
    have h := (T (fun _ ht => axis_align b ht)).const_mul (mass (A.sum B))
    rw [mul_zero] at h
    refine tendsto_nhds_unique (weighted_proj_limit v b (atom hx)) (h.congr fun t => ?_)
    rw [weighted, put_sup, put_crop]
  -- Every presentation is a kernel of a spot whose projection is again a spot.
  refine extend₁ (isClosed_eq (continuous_residue v) continuous_const) ?_
  intro P
  obtain ⟨_,b,Q,s,rfl⟩ := P.restrict
  have h := weighted_grade v b Q
  rw [spot _ (s.project _), spot Q s, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (mass_ne _)

lemma actsThrough (E : Env X) [E.Laws] : ActsThrough X (web E) := by
  intro u L hu A B M g h e r
  change ∀ x : Space E A L, act g r x = act h r x
  refine extend₁ (isClosed_eq (by fun_prop) (by fun_prop)) fun P => ?_
  rw [act_put, act_put, gate, gate, move, move, germ u hu P g h e]

lemma controlled (E : Env X) [E.Laws] : Controlled E (point E) := by
  intro A B Z L M N y z hy hz f g k w
  rw [point_gen hy]
  let d (a : (A.prod B).Gate (A.prod B)) (x : Space E A L) :=
    dist (tensor x (put (atom hy))) (act a (.refl _) (tensor x (put (atom hy))))
  have c a : Continuous (d a) := by unfold d; fun_prop
  change ∀ x, d g x ≤ (k : ℝ) * d f x
  refine extend₁ (isClosed_le (by fun_prop) (by fun_prop)) fun P => ?_
  simp only [d, tensor_put, act_put, dist_put]
  exact (reach_final E).d_sim P hy hz w

open Mark

lemma works (E : Env X) [E.Laws] [LooseData (web E)]
    (hw : LooseWindow (web E)) (hf : FuseMix (web E))
    (hs : ∀ (I : Slots) {A L} (x : I → X A L), (∀ j, E.Gen (x j)) →
      E.Gen (X.stack I x) ∧ point E (X.stack I x) = lstk I (fun j => point E (x j)))
    (hm : ∀ (I : Slots) {A L} (g : I.GLQ) {x : X (arrayRows I A) L}, E.Gen x →
      E.Gen (X.mix I g x) ∧ point E (X.mix I g x) = lmix I (A := row A L) g (point E x)) :
    Works E (point E) where
  window := hw
  fuseMix := hf
  actsThrough := actsThrough E
  origin A L := by rw [point_gen (Env.Laws.gen_o ..), origin, put_zero]
  mono hx hy h := by
    rw [point_gen hx, point_gen hy]
    exact put_mono (atom_mono hx hy h)
  lift hx t := by rw [point_gen (hx.lift t), point_gen hx, ← lift_atom, put_lift]
  ten hx hy := by
    rw [point_gen (hx.ten hy), point_gen hx, point_gen hy, ← ten_atom hx hy]
    exact (tensor_put ..).symm
  gate g r _ hx := by
    rw [point_gen ((hx.gate g).rel r), point_gen hx]
    exact ((act_put g r _).trans (congrArg put (move_atom (.gate g) r hx))).symm
  gen_stack I _ _ x hx := (hs I x hx).1
  stack I _ _ x hx := (hs I x hx).2
  gen_mix I _ _ g _ hx := (hm I g hx).1
  mix I _ _ g _ hx := (hm I g hx).2
  length hx := by
    rw [point_gen hx]
    exact (put_len _).trans ((regular_final E).atom_eq hx)
  gap hx hy t := by
    rw [point_gen hx, point_gen hy, ← first_δ hx hy]
    refine ((reach_final E).call_map (atom hx) (atom hy) t).trans_le ?_
    rw [lift_atom]
    exact (reach_final E).δ_atom ..
  approx hx hy _ hr := by
    rw [point_gen hx, point_gen hy] at hr
    exact (reach_final E).approx hx hy hr
  graded := graded E
  controlled := controlled E

end Target
end OAI.NumberTheory.BSD.RADCOM.PP
