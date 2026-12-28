/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Tilt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

variable {P : Type*} [Lattice P] [Zero P] [Kit P] {Q : Type*} [Lattice Q] [Zero Q] [Kit Q]
variable {f g : Label} {x y : P}

/-- Order-preserving contraction. -/
structure Shrinks (T : P → Q) : Prop where
  mono : Monotone T
  bound (x y : P) : D (T x) (T y) ≤ D x y

namespace Shrinks
variable {T : P → Q} (h : Shrinks T)
include h

/-- If the distance is preserved, sorting commutes with the contraction. -/
lemma map_sort (e : D (T x) (T y) = D x y) :
    T (x ⊓ y) = T x ⊓ T y ∧ T (x ⊔ y) = T x ⊔ T y := by
  -- The sorted images form a subinterval of the image interval.
  -- They already use its full squared distance.
  have lo : T (x ⊓ y) ≤ T x ⊓ T y := le_inf (h.mono inf_le_left) (h.mono inf_le_right)
  have mid : T x ⊓ T y ≤ T x ⊔ T y := inf_le_left.trans le_sup_left
  have hi : T x ⊔ T y ≤ T (x ⊔ y) := sup_le (h.mono le_sup_left) (h.mono le_sup_right)
  have outer := (D_chain lo (mid.trans hi)).trans (h.bound ..)
  have inner := D_chain mid hi
  rw [D_sort] at outer
  rw [D_sort, e] at inner
  have zero : D (T (x ⊓ y)) (T x ⊓ T y) + D (T x ⊔ T y) (T (x ⊔ y)) ≤ 0 := by
    linear_combination outer + inner
  exact ⟨eq_of_D ((le_add_of_nonneg_right (D_nn ..)).trans zero),
    (eq_of_D ((le_add_of_nonneg_left (D_nn ..)).trans zero)).symm⟩

lemma map_sup (e : D (T x) (T y) = D x y) : T (x ⊔ y) = T x ⊔ T y :=
  (h.map_sort e).2

lemma map_inf (e : D (T x) (T y) = D x y) : T (x ⊓ y) = T x ⊓ T y :=
  (h.map_sort e).1

end Shrinks

/-- Pushes tangent points with fixed displacement governed by a tilt. -/
structure Push (b : P → ℝ) (T : P → P) (K : ℝ) : Prop extends Shrinks T where
  fixed (x : P) : D (T x) x = K
  upper (x y : P) : D (T x) y ≤ D x y + K + 2 * (b x - b y)

namespace Push
variable {A : Plane P} {b : P → ℝ} {T : P → P} {K : ℝ} (h : Push b T K) (k : A.Active b)
include h k

omit k in
lemma exact_of_mid {y z : P} (x : P) (e : seg y z (1/2) = x)
    (lin : b y + b z = 2*b x) :
    D (T x) y = D x y + K + 2*(b x - b y) := by
  refine le_antisymm (h.upper ..) ?_
  have l := D_seg_left y z half
  have r := D_seg_right y z half
  rw [e] at l r
  have a := cat y z (T x) half
  rw [e, D_sym _ (T x), h.fixed, D_sym y (T x), D_sym z (T x)] at a
  linear_combination l+r+2*a+h.upper x z-2*lin

lemma D_render (p : PL f) (q : PL g) :
    D (T (A.render f)) (A.render g) =
      D (A.render f) (A.render g) + K + 2*(b (A.render f) - b (A.render g)) := by
  refine h.exact_of_mid (z := A.render (fun z => 2*f z-g z)) _ ?_ ?_
  · rw [← A.render_seg q ((p.scale 2).sub q) half]
    congr 1
    funext z; ring
  · linear_combination k.sub (p.scale 2) q + k.scale p 2

lemma sharp (p : PL f) (q : PL g) :
    D (T (A.render f)) (T (A.render g)) = D (A.render f) (A.render g) := by
  refine le_antisymm (h.bound ..) ?_
  have r := D_quad (T (A.render f)) (A.render g) (T (A.render g)) (A.render f)
  rw [h.D_render k p q,h.D_render k q p,D_sym (A.render g) (T _),
    D_sym (A.render g) (A.render f),h.fixed,h.fixed] at r
  linear_combination r

lemma sup (p : PL f) (q : PL g) :
    T (A.render (fun z => max (f z) (g z))) = T (A.render f) ⊔ T (A.render g) := by
  rw [A.render_sup p q,h.toShrinks.map_sup (h.sharp k p q)]
lemma inf (p : PL f) (q : PL g) :
    T (A.render (fun z => min (f z) (g z))) = T (A.render f) ⊓ T (A.render g) := by
  rw [A.render_inf p q,h.toShrinks.map_inf (h.sharp k p q)]

end Push
end OAI.NumberTheory.RankCircuits.Velo
