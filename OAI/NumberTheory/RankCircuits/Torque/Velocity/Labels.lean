/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Branch

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Velo

abbrev Phase := ℝ × ℝ
abbrev Label := Phase → ℝ

/-- Piecewise affine label via lattice operations. -/
inductive PL : Label → Prop
  | aff (a b c : ℝ) : PL (fun z => a * z.1 + b * z.2 + c)
  | sup {f g} : PL f → PL g → PL (fun z => max (f z) (g z))
  | inf {f g} : PL f → PL g → PL (fun z => min (f z) (g z))

variable {f g : Label}

theorem PL.const (c : ℝ) : PL (fun _ => c) := by simpa using PL.aff 0 0 c
theorem PL.first : PL (fun z => z.1) := by simpa using PL.aff 1 0 0
theorem PL.second : PL (fun z => z.2) := by simpa using PL.aff 0 1 0

theorem PL.add (h : PL f) (k : PL g) : PL (fun z => f z + g z) := by
  induction h with
  | sup _ _ i j => simpa only [max_add_add_right] using i.sup j
  | inf _ _ i j => simpa only [min_add_add_right] using i.inf j
  | aff a b c =>
    induction k with
    | sup _ _ i j => simpa only [max_add_add_left] using i.sup j
    | inf _ _ i j => simpa only [min_add_add_left] using i.inf j
    | aff a' b' c' =>
      convert PL.aff (a+a') (b+b') (c+c') using 1
      funext z
      ring
theorem PL.neg (h : PL f) : PL (fun z => - f z) := by
  induction h with
  | sup _ _ i j => simpa only [min_neg_neg] using i.inf j
  | inf _ _ i j => simpa only [max_neg_neg] using i.sup j
  | aff a b c =>
    convert PL.aff (-a) (-b) (-c) using 1
    funext z
    ring

theorem PL.sub (h : PL f) (k : PL g) : PL (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem PL.scale (h : PL f) (t : ℝ) : PL (fun z => t * f z) := by
  have k s (hs : 0 ≤ s) : PL (fun z => s * f z) := by
    induction h with
    | sup _ _ i j => simpa only [mul_max_of_nonneg _ _ hs] using i.sup j
    | inf _ _ i j => simpa only [mul_min_of_nonneg _ _ hs] using i.inf j
    | aff a b c =>
      convert PL.aff (s*a) (s*b) (s*c) using 1
      funext z
      ring
  rcases le_total 0 t with ht | ht
  · exact k t ht
  · simpa only [neg_mul, neg_neg] using (k (-t) (neg_nonneg.mpr ht)).neg

theorem PL.absolute (h : PL f) : PL (fun z => |f z|) := h.sup h.neg

/-- Linearity on PL labels. -/
structure LL (L : Label → ℝ) : Prop where
  add {f g : Label} : PL f → PL g → L (fun z => f z + g z) = L f + L g
  scale {f : Label} : PL f → ∀ a : ℝ, L (fun z => a * f z) = a * L f

/-- Concavity on PL segments gives linearity when opposite labels have
nonnegative total value and the zero label has value zero. -/
lemma LL.of_concave {L : Label → ℝ} (zero : L (fun _ => 0) = 0)
    (lower : ∀ {f g}, PL f → PL g → ∀ {t}, UnitSeg t →
      (1 - t) * L f + t * L g ≤ L (fun z => (1 - t) * f z + t * g z))
    (odd : ∀ {f}, PL f → 0 ≤ L f + L (fun z => -f z)) : LL L := by
  -- Apply the one-dimensional result on each line through zero.
  have scale {f} (p : PL f) (a : ℝ) : L (fun z => a * f z) = a * L f := by
    simpa only [one_mul] using ray_linear (f := fun t => L (fun z => t * f z))
      (by simp [zero])
      (fun x y t ht => by
        simpa only [add_mul, mul_assoc] using lower (p.scale x) (p.scale y) ht)
      (fun x => by simpa only [neg_mul] using odd (p.scale x)) a
  -- Doubling the midpoint gives superadditivity. Negating both inputs reverses it.
  have super {f g} (p : PL f) (q : PL g) : L f + L g ≤ L (fun z => f z + g z) := by
    have mid := lower p q half
    simp only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← mul_add, scale (p.add q)] at mid
    exact le_of_mul_le_mul_left mid (by norm_num)
  refine ⟨?_, scale⟩
  intro f g p q
  have neg {f} (r : PL f) : L (fun z => -f z) = -L f := by
    simpa using scale r (-1)
  have rev := super p.neg q.neg
  simp only [← neg_add, neg p, neg q, neg (p.add q), neg_le_neg_iff] at rev
  exact le_antisymm rev (super p q)

lemma LL.linear {L : Label → ℝ} (h : LL L) (p : PL f) (q : PL g) (a b : ℝ) :
    L (fun z => a * f z + b * g z) = a * L f + b * L g := by
  rw [h.add (p.scale a) (q.scale b), h.scale p, h.scale q]

/-- A velocity plane through the chosen origin. -/
structure Plane (P : Type*) [Lattice P] [Zero P] [Kit P] where
  base : Phase → P
  flat : Flat base

namespace Plane

variable {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P) {x y : P}

def frm : Frame P := ⟨_, A.base, A.flat⟩

def atom (x : P) : Phase := (pair (A.base (1, 0)) x / tr x, pair (A.base (0, 1)) x / tr x)

structure Reads (f : Label) (x : P) : Prop where
  core : A.frm.Core x
  sample : A.frm.Dense (fun u => pair x u = tr u * f (A.atom u))

variable {A}

lemma tr_pos (h : 0 < x) : 0 < tr x := by simpa using tr_strict h

lemma Reads.mono (r : A.Reads f x) (s : A.Reads g y) (h : f ≤ g) : x ≤ y := by
  refine r.core.le_of_dense s.core ((r.sample.and s.sample).imp ?_)
  rintro z _ p ⟨a,b⟩
  rw [a,b]
  exact mul_le_mul_of_nonneg_left (h _) (tr_pos p).le

lemma Reads.unique (r : A.Reads f x) (s : A.Reads f y) : x = y :=
  le_antisymm (r.mono s le_rfl) (s.mono r le_rfl)

lemma Reads.sup (r : A.Reads f x) (s : A.Reads g y) :
    A.Reads (fun z => max (f z) (g z)) (x ⊔ y) where
  core := r.core.sup s.core
  sample := ((r.sample.and s.sample).and (r.core.dense_sup s.core)).imp (by
    rintro z _ p ⟨⟨a,b⟩,e⟩
    rw [e,a,b,mul_max_of_nonneg _ _ (tr_pos p).le])

lemma Reads.inf (r : A.Reads f x) (s : A.Reads g y) :
    A.Reads (fun z => min (f z) (g z)) (x ⊓ y) where
  core := r.core.inf s.core
  sample := ((r.sample.and s.sample).and (r.core.dense_sup s.core)).imp (by
    rintro z hz p ⟨⟨a,b⟩,e⟩
    rw [mul_min_of_nonneg _ _ (tr_pos p).le, ← a, ← b]
    apply add_right_cancel (b := pair (x ⊔ y) z)
    rw [r.core.pair_sort s.core hz,e,min_add_max])

/-- A core point that pairs as a linear combination reads the same combination of labels. -/
lemma Reads.linear (r : A.Reads f x) (s : A.Reads g y) (a b : ℝ) {w : P}
    (hw : A.frm.Core w)
    (lin : ∀ z, A.frm.Core z → pair w z = a * pair x z + b * pair y z) :
    A.Reads (fun z => a * f z + b * g z) w where
  core := hw
  sample := (r.sample.and s.sample).imp (by
    rintro z hz _ ⟨left, right⟩
    rw [lin z hz, left, right]
    ring)

lemma Reads.segment (r : A.Reads f x) (s : A.Reads g y) {t} (ht : UnitSeg t) :
    A.Reads (fun z => (1-t)*f z + t*g z) (seg x y t) :=
  r.linear s (1 - t) t (r.core.segment s.core ht) fun _ hz => r.core.pair_seg s.core hz ht

lemma Reads.shifted (r : A.Reads f x) (c : ℝ) :
    A.Reads (fun z => f z + c) (shift x c) where
  core := r.core.shifted c
  sample := r.sample.imp (by
    intro z _ _ h
    rw [pair_shift,h]
    ring)

variable (A)
lemma core_base (v : Phase) : A.frm.Core (A.base v) := A.frm.core v

lemma reads_dir (a b : ℝ) :
    A.Reads (fun z => a*z.1+b*z.2) (A.base (a,b)) where
  core := A.core_base _
  sample := Frame.dense_of (by
    intro z hz p
    have lin := ((A.frm.good (1, 0)).midpoint (A.frm.good (0, 1)) (2 * a) (2 * b)).2 z hz
    have coords : (1 - 1 / 2 : ℝ) • (2 * a) • ((1, 0) : Phase) +
        (1 / 2 : ℝ) • (2 * b) • (0, 1) = (a, b) := by
      ext <;> simp
      ring
    simp only [Frame.ray, one_smul, frm, A.flat.seg_eq _ _ half, coords] at lin
    have := tr_pos p
    simp only [atom]
    field_simp
    linear_combination lin / 2)

theorem reads_pl (h : PL f) : ∃ x, A.Reads f x := by
  induction h with
  | aff a b c => exact ⟨_, (A.reads_dir a b).shifted c⟩
  | sup _ _ i j => exact ⟨_, i.choose_spec.sup j.choose_spec⟩
  | inf _ _ i j => exact ⟨_, i.choose_spec.inf j.choose_spec⟩

open Classical in
/-- Render a label, with a dummy value for non-reading labels. -/
def render (f : Label) : P := if h : ∃ x, A.Reads f x then h.choose else 0

lemma Reads.eval {A : Plane P} (h : A.Reads f x) : A.render f = x := by
  unfold render
  split
  next e => exact e.choose_spec.unique h
  next e => exact (e ⟨_,h⟩).elim

lemma reads (h : PL f) : A.Reads f (A.render f) := by
  obtain ⟨x,k⟩ := A.reads_pl h
  rwa [k.eval]

lemma mono (h : PL f) (k : PL g) (le : f ≤ g) : A.render f ≤ A.render g :=
  (A.reads h).mono (A.reads k) le

lemma render_dir (a b : ℝ) :
    A.render (fun z => a*z.1+b*z.2) = A.base (a,b) :=
  (A.reads_dir ..).eval

@[simp] lemma render_zero : A.render (fun _ => 0) = 0 := by
  simpa [show A.base (0,0) = 0 from A.flat.base] using A.render_dir 0 0

lemma render_shift (h : PL f) (c : ℝ) :
    A.render (fun z => f z + c) = shift (A.render f) c :=
  ((A.reads h).shifted c).eval

lemma render_aff (a b c : ℝ) :
    A.render (fun z => a*z.1+b*z.2+c) = shift (A.base (a,b)) c :=
  ((A.reads_dir ..).shifted c).eval

lemma render_const (c : ℝ) :
    A.render (fun _ => c) = shift 0 c := by
  simpa using A.render_shift (PL.const 0) c

lemma render_sup (h : PL f) (k : PL g) :
    A.render (fun z => max (f z) (g z)) = A.render f ⊔ A.render g :=
  ((A.reads h).sup (A.reads k)).eval

lemma render_inf (h : PL f) (k : PL g) :
    A.render (fun z => min (f z) (g z)) = A.render f ⊓ A.render g :=
  ((A.reads h).inf (A.reads k)).eval

lemma render_seg (h : PL f) (k : PL g) {t} (ht : UnitSeg t) :
    A.render (fun z => (1-t)*f z + t*g z) = seg (A.render f) (A.render g) t :=
  ((A.reads h).segment (A.reads k) ht).eval

lemma render_opposite (p : PL f) :
    seg (A.render f) (A.render (fun z => -f z)) (1 / 2) = 0 := by
  rw [← A.render_seg p p.neg half, ← A.render_zero]
  congr 1
  funext z
  ring

/-- Pairings are linear on the image. -/
lemma pair_linear (h : PL f) (k : PL g) (hx : A.frm.Core x) (a b : ℝ) :
    pair (A.render (fun z => a*f z + b*g z)) x =
      a*pair (A.render f) x + b*pair (A.render g) x := by
  have r := A.reads h
  have s := A.reads k
  obtain ⟨w, hw, lin⟩ := r.core.combine s.core a b
  rw [(r.linear s a b hw lin).eval]
  exact lin x hx

lemma tr_linear (h : PL f) (k : PL g) (a b : ℝ) :
    tr (A.render (fun z => a*f z + b*g z)) =
      a*tr (A.render f) + b*tr (A.render g) := by
  simpa only [Frame.pair_unit] using A.pair_linear h k (Frame.Core.zero.shifted 1) a b

lemma tr_scale (h : PL f) (a : ℝ) :
    tr (A.render (fun z => a*f z)) = a*tr (A.render f) := by
  simpa using A.tr_linear h h a 0

lemma tr_add (h : PL f) (k : PL g) :
    tr (A.render (fun z => f z + g z)) = tr (A.render f) + tr (A.render g) := by
  simpa using A.tr_linear h k 1 1

lemma tr_sub (h : PL f) (k : PL g) :
    tr (A.render (fun z => f z - g z)) = tr (A.render f) - tr (A.render g) := by
  simpa [sub_eq_add_neg] using A.tr_linear h k 1 (-1)

end Plane

lemma PL.dir (a b : ℝ) : PL (fun z => a*z.1+b*z.2) := by
  simpa using PL.aff a b 0

end OAI.NumberTheory.RankCircuits.Velo
