/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.DenseLipschitz
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Metric
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.OnForms

/-! # Extension to final spaces -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP



/-! ## Lipschitz extension helpers -/

section
variable {α β γ : Type*} [MetricSpace β] [MetricSpace γ]

structure Fill (i : α → β) (f : α → γ) where
  val : β → γ
  continuous : Continuous val
  map (x) : val (i x) = f x

variable [CompleteSpace γ] {i : α → β}

def fill (hi : DenseRange i) (f : α → γ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist (i x) (i y)) : Fill i f := by
  let extension := (denseLipschitzDist hi f ⟨K, hK⟩ h).exists
  exact ⟨extension.choose, extension.choose.continuous, extension.choose_spec.2⟩

def fillSq (hi : DenseRange i) (f : α → γ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ x y, a * dist (f x) (f y) ^ 2 ≤ b * dist (i x) (i y) ^ 2) : Fill i f :=
  fill hi f (Real.sqrt (b/a)) (Real.sqrt_nonneg _) fun x y => by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    rw [mul_pow, Real.sq_sqrt (div_nonneg hb ha.le), div_mul_eq_mul_div, le_div_iff₀' ha]
    exact h x y

end

section
variable {α β γ δ A B C D : Type*}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
variable {f : α → A} {g : β → B} {h : γ → C} {k : δ → D}

lemma extend₂ (hf : DenseRange f) (hg : DenseRange g)
    {P : A → B → Prop} (hc : IsClosed {x : A × B | P x.1 x.2})
    (hp : ∀ a b, P (f a) (g b)) (x y) : P x y :=
  (hf.prodMap hg).induction_on
    (p := fun x => P x.1 x.2) (x,y) hc (fun _ => hp ..)

lemma extend₃ (hf : DenseRange f) (hg : DenseRange g) (hh : DenseRange h)
    {P : A → B → C → Prop} (hc : IsClosed {x : A × B × C | P x.1 x.2.1 x.2.2})
    (hp : ∀ a b c, P (f a) (g b) (h c)) (x y z) : P x y z :=
  (hf.prodMap (hg.prodMap hh)).induction_on
    (p := fun x => P x.1 x.2.1 x.2.2) (x,y,z) hc (fun _ => hp ..)

end


namespace Target
open OAI.NumberTheory.HeckeWeil.AR Layout Obj

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]

lemma densePut : DenseRange (put (E := E) (A := A) (L := L)) :=
  (reach_final E).denseRange

lemma extend₁ {p : Space E A L → Prop} (h : IsClosed {x | p x})
    (k : ∀ P, p (put P)) (x) : p x :=
  densePut.induction_on x h k

lemma dist_put (P Q : Obj E A L) :
    dist (put P) (put Q) = (reach_final E).d P Q := rfl
lemma put_zero : put (0 : Obj E A L) = 0 := (reach_final E).map_zero
lemma put_inf (P Q : Obj E A L) : put (P ⊓ Q) = put P ⊓ put Q :=
  (reach_final E).map_inf ..
lemma put_sup (P Q : Obj E A L) : put (P ⊔ Q) = put P ⊔ put Q :=
  (reach_final E).map_sup ..
lemma put_lift (P : Obj E A L) (t) : put (P.lift t) = shift (put P) t :=
  (reach_final E).map_lift ..
lemma put_len (P : Obj E A L) : len (put P) = finalVal E P := (reach_final E).len_map _
lemma put_mono {P Q : Obj E A L} (h : P ≤ Q) : put P ≤ put Q := (reach_final E).map_mono h

/-! ## Operations -/

def motionFill (e : Iso A B) (r : L.Hom M) :
    Fill put (fun P : Obj E A L => put (P.move e r)) :=
  fill densePut _ 1 zero_le_one (fun _ _ => by
    rw [one_mul, dist_put, dist_put, Reach.d_move])

def motion (e : Iso A B) (r : L.Hom M) : Space E A L → Space E B M :=
  (motionFill e r).val

abbrev act (g : A.Gate B) (r : L.Hom M) : Space E A L → Space E B M :=
  motion (.gate g) r

lemma motion_put (e : Iso A B) (r : L.Hom M) (P : Obj E A L) :
    motion e r (put P) = put (P.move e r) :=
  (motionFill e r).map _

lemma act_put (g : A.Gate B) (r : L.Hom M) (P : Obj E A L) :
    act g r (put P) = put (P.gate g r) :=
  motion_put ..

/-- Select the extension together with both distance identities. -/
theorem existsTensorFill :
    ∃ F : Fill (Prod.map put put) (fun x : Obj E A L × Obj E B M => put (x.1.ten x.2)),
      LipschitzWith 2 F.val ∧
      (∀ x x' y, dist (F.val (x, y)) (F.val (x', y)) = dist x x') ∧
      (∀ x y y', dist (F.val (x, y)) (F.val (x, y')) = dist y y') := by
  obtain ⟨g, lip, map, left, right⟩ := (denseTensor densePut densePut
    (fun (P : Obj E A L) (Q : Obj E B M) => put (P.ten Q)) ten_d d_ten).exists
  exact ⟨⟨g, g.continuous, fun p => map p.1 p.2⟩, lip, left, right⟩

def tensorFill :
    Fill (Prod.map put put) (fun x : Obj E A L × Obj E B M => put (x.1.ten x.2)) :=
  existsTensorFill.choose

def tensor (x : Space E A L) (y : Space E B M) : Space E (A.prod B) (L ++ₗ M) :=
  tensorFill.val (x, y)

lemma tensor_put (P : Obj E A L) (Q : Obj E B M) :
    tensor (put P) (put Q) = put (P.ten Q) :=
  tensorFill.map (P,Q)

variable {α : Type*} [TopologicalSpace α]

@[fun_prop] lemma continuous_motion (e : Iso A B) (r : L.Hom M) {x : α → Space E A L}
    (hx : Continuous x) : Continuous (fun a => motion e r (x a)) :=
  (motionFill e r).continuous.comp hx

@[fun_prop] lemma continuous_tensor {x : α → Space E A L} {y : α → Space E B M}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => tensor (x a) (y a)) :=
  tensorFill.continuous.comp (hx.prodMk hy)

/-! ## Motion -/

lemma motion_dist (e : Iso A B) (r : L.Hom M) :
    ∀ x y : Space E A L, dist (motion e r x) (motion e r y) = dist x y := by
  refine extend₂ densePut densePut (isClosed_eq (by fun_prop) (by fun_prop)) fun P Q => ?_
  rw [motion_put, motion_put, dist_put, dist_put, Reach.d_move]

lemma motion_inf (e : Iso A B) (r : L.Hom M) :
    ∀ x y : Space E A L, motion e r (x ⊓ y) = motion e r x ⊓ motion e r y := by
  refine extend₂ densePut densePut (isClosed_eq (by fun_prop) (by fun_prop)) fun P Q => ?_
  rw [← put_inf, motion_put, motion_put, motion_put, move_inf, put_inf]

lemma motion_shift (e : Iso A B) (r : L.Hom M) (x : Space E A L) (t) :
    motion e r (shift x t) = shift (motion e r x) t := by
  revert x
  refine extend₁ (isClosed_eq (by fun_prop) (by fun_prop)) fun P => ?_
  rw [← put_lift, motion_put, motion_put, move_lift, put_lift]

lemma motion_zero (e : Iso A B) (r : L.Hom M) :
    motion e r (0 : Space E A L) = 0 := by
  rw [← put_zero, motion_put, move_zero, put_zero]

lemma act_id : ∀ x : Space E A L, act (.refl A) (.refl L) x = x := by
  refine extend₁ (isClosed_eq (by fun_prop) (by fun_prop)) fun P => ?_
  rw [act_put, gate_id]

lemma act_trans (g : A.Gate B) (h : B.Gate C) (r : L.Hom M) (s : M.Hom N) :
    ∀ x : Space E A L, act (g.trans h) (r.trans s) x = act h s (act g r x) := by
  refine extend₁ (isClosed_eq (by fun_prop) (by fun_prop)) fun P => ?_
  rw [act_put, act_put, act_put, gate_trans]

lemma tensor_zero : tensor (0 : Space E A L) (0 : Space E B M) = 0 := by
  rw [← put_zero, ← put_zero (A := B), tensor_put, ten_zero, put_zero]

lemma tensor_unit :
    ∀ x : Space E A L, act (.runit A) (.right L) (tensor x 0) = x := by
  refine extend₁ (isClosed_eq (by fun_prop) (by fun_prop)) fun P => ?_
  rw [← put_zero, tensor_put, act_put, ten_unit]

lemma tensor_swap :
    ∀ (x : Space E A L) (y : Space E B M),
      act (.swap A B) (.swap L M) (tensor x y) = tensor y x := by
  refine extend₂ densePut densePut (isClosed_eq (by fun_prop) (by fun_prop)) fun P Q => ?_
  rw [tensor_put, tensor_put, act_put, swap]

lemma tensor_act (g : A.Gate C) (h : B.Gate D)
    {L' M' : Layout τ} (r : L.Hom L') (s : M.Hom M') :
    ∀ (x : Space E A L) (y : Space E B M),
      act (g.prod h) (r.append s) (tensor x y) = tensor (act g r x) (act h s y) := by
  refine extend₂ densePut densePut (isClosed_eq (by fun_prop) (by fun_prop)) fun P Q => ?_
  rw [tensor_put, act_put, act_put, act_put, tensor_put, gate_prod]

lemma tensor_assoc :
    ∀ (x : Space E A L) (y : Space E B M) (z : Space E C N),
      act (.assoc A B C) (.assoc L M N) (tensor (tensor x y) z) = tensor x (tensor y z) := by
  refine extend₃ densePut densePut densePut
    (isClosed_eq (by fun_prop) (by fun_prop)) fun P Q R => ?_
  rw [tensor_put, tensor_put, tensor_put, tensor_put, act_put, ten_assoc]

lemma tensor_dist :
    ∀ (x x' : Space E A L) (y : Space E B M),
      dist (tensor x y) (tensor x' y) = dist x x' :=
  (existsTensorFill (E := E) (A := A) (B := B) (L := L) (M := M)).choose_spec.2.1

lemma tensor_shift (x : Space E A L) (t) (y : Space E B M) :
    tensor (shift x t) y = shift (tensor x y) t := by
  revert x y
  refine extend₂ densePut densePut (isClosed_eq (by fun_prop) (by fun_prop)) fun P Q => ?_
  rw [← put_lift, tensor_put, tensor_put, lift_ten, put_lift]

lemma tensor_inf :
    ∀ (x : Space E A L) (y y' : Space E B M),
      tensor x (y ⊓ y') = tensor x y ⊓ tensor x y' := by
  refine extend₃ densePut densePut densePut
    (isClosed_eq (by fun_prop) (by fun_prop)) fun P Q Q' => ?_
  rw [← put_inf, tensor_put, tensor_put, tensor_put, ten_inf, put_inf]

lemma act_inf (g : A.Gate B) (r : L.Hom M) (x y : Space E A L) :
    act g r (x ⊓ y) = act g r x ⊓ act g r y := motion_inf ..

lemma inf_tensor (x x' : Space E A L) (y : Space E B M) :
    tensor (x ⊓ x') y = tensor x y ⊓ tensor x' y := by
  rw [← tensor_swap y, tensor_inf, act_inf, tensor_swap, tensor_swap]

end Target
end OAI.NumberTheory.BSD.RADCOM.PP
