/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Form

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Line

/-- Choice of orientation. -/
def turn (l : Line) : Bool → Line
  | false => l
  | true => -l

@[simp] lemma turn_true (l) : turn l true = -l := rfl

@[simp] lemma axis_turn (l k) : (turn l k).axis = l.axis := by cases k <;> rfl

/-- Line through other two rays than the first; oriented by a boolean. -/
def other (l : Line) : Line :=
  ⟨l.axis, l.fst+1, l.fst+2, (by
    have : ∀ r : Fin 3, r+1 ≠ r+2 := by decide
    exact this _)⟩

def away (l : Line) := l.other.turn

lemma away_ne (l : Line) (k) : l.fst ≠ (l.away k).fst := by
  have : ∀ r : Fin 3, r ≠ r+1 ∧ r ≠ r+2 := by decide
  cases k
  · exact (this l.fst).1
  · exact (this l.fst).2

def meet (l : Line) (k : Bool) : Line :=
  ⟨l.axis, l.fst, (l.away k).fst, l.away_ne k⟩

@[simp] lemma axis_other (l) : (other l).axis = l.axis := rfl
@[simp] lemma axis_away (l k) : (away l k).axis = l.axis := by simp [away]
@[simp] lemma axis_meet (l k) : (meet l k).axis = l.axis := rfl

lemma fork_meet (l : Line) (k) : l.Fork (l.meet k) := ⟨rfl,rfl⟩

lemma fork_away (l k) : (away l k).Fork (-meet l k) := ⟨axis_away l k,rfl⟩

end Line

namespace Stage

variable {K : Type} [Field K] {R : Stage K} {x y : R.A} {i : R.I}
         {a b c r s t : ℝ} {l m : Line} {P : R.Port}

/-- A lower bound on slope, at positive rates. -/
def Slope (R : Stage K) (l : Line) (a : ℝ) (x : R.A) :=
  ∀ p : R.Point, R.Mark l (a*p.r) (p.e x)

/-- No nonzero marker at zero rate. -/
def Rooted (R : Stage K) (x : R.A) :=
  ∀ i, R.At i 0 → ∀ l, R.Mark l 0 (R.slice i x)

lemma Slope.slice (h : R.Slope l a x) (hx : R.Rooted x)
    (hi : R.At i r) (hr : 0 ≤ r) : R.Mark l (a*r) (R.slice i x) := by
  rcases hr.eq_or_lt with e|e
  · subst r; rw [mul_zero]; exact hx i hi l
  · exact h ⟨i,r,e,hi⟩

namespace Slope

lemma lower (h : R.Slope l b x) (e : a ≤ b) : R.Slope l a x :=
  fun p => (h p).lower (mul_le_mul_of_nonneg_right e p.pos.le)

lemma fork (h : R.Slope l a x) (e : l.Fork m) : R.Slope m a x :=
  fun p => (h p).fork e

lemma high_eq (h : R.Slope l a x) (e : t < a) (p : R.Point) :
    R.high l t (p.e x) = p.e x :=
  (p.loc x).high_eq (h p) (by cash [p.pos])

lemma high_zero (h : R.Slope (-l) a x) (e : -a < t) (p : R.Point) :
    R.high l t (p.e x) = 0 :=
  (p.loc x).high_zero (h p) (by cash [p.pos])

end Slope

/-- Cut to a box of slopes. -/
def box (R : Stage K) (l : Line) (a b : ℝ) :=
  (R.high l a - R.high l b : R.A →ₗ[K] R.A)

lemma blade_box (hl : l.axis = spindle) (a b) : R.Blade (R.box l a b) :=
  (Blade.high hl a).minus (Blade.high hl b)

lemma lin_box (l a b) : R.Lin (R.box l a b) :=
  (Lin.high l a).minus (Lin.high l b)

lemma box_def : R.box l a b x = R.high l a x - R.high l b x := rfl

lemma box_flip (R : Stage K) (l a b x) :
    R.box l a b x = R.box (-l) (-b) (-a) x := by
  rw [box_def,box_def,sub_eq_sub_iff_add_eq_add]
  rw [R.high_split, add_comm, R.high_split]

lemma Port.ok.box (h : P x) (hs : P.Safe l) (a b) : P (R.box l a b x) :=
  (h.high hs a).sub (h.high hs b)

lemma Rate.box_lo (h : R.Rate r x) (hr : 0 ≤ r) (e : a ≤ b) (l) :
    R.Mark l (a*r) (R.box l a b x) :=
  (h.mark_high l a).sub ((h.mark_high l b).lower (by cash))

lemma Rate.box_hi (h : R.Rate r x) (hr : 0 ≤ r) (e : a ≤ b) (l) :
    R.Mark (-l) (-b*r) (R.box l a b x) := by
  rw [box_flip]
  exact h.box_lo hr (neg_le_neg e) _

/-- At positive rate, a nonzero box must reach every lower slope bound
of its input. The box preserves the bound and imposes its own upper bound. -/
lemma Rate.le_right_of_box (h : R.Rate r x) (hr : 0 < r) (e : a ≤ b)
    (ne : R.box l a b x ≠ 0) (lo : R.Mark l (s * r) x) : s ≤ b := by
  by_contra! gap
  have lower := lo.box (mark_safe (.refl l)) a b
  exact ne (lower.clash (h.box_hi hr.le e l) (by cash))

/-- Apply the same bound with the line reversed. -/
lemma Rate.left_le_of_box (h : R.Rate r x) (hr : 0 < r) (e : a ≤ b)
    (ne : R.box l a b x ≠ 0) (hi : R.Mark (-l) (s * r) x) : a ≤ -s := by
  rw [box_flip] at ne
  simpa only [neg_neg] using neg_le_neg (h.le_right_of_box hr (neg_le_neg e) ne hi)

/-- Output y calculated slice-wise from x at positive rates. -/
def Matches (R : Stage K) (f : R.A → R.A) (x y : R.A) :=
  ∀ p : R.Point, p.e y = f (p.e x)

namespace Matches

variable {f g : R.A → R.A} {z : R.A}

lemma trans (h : R.Matches f x y) (g' : R.Matches g y z) :
    R.Matches (fun x => g (f x)) x z :=
  fun p => (g' p).trans (congrArg _ (h p))

lemma low (h : R.Matches (R.box l a b) x y) (e : a ≤ b) : R.Slope l a y :=
  fun p => (h p).symm ▸ (p.loc x).box_lo p.pos.le e l

lemma upper (h : R.Matches (R.box l a b) x y) (e : a ≤ b) : R.Slope (-l) (-b) y :=
  fun p => (h p).symm ▸ (p.loc x).box_hi p.pos.le e l

lemma diff (h : R.Matches (R.high l a) x y) (h' : R.Matches (R.high l b) x z) :
    R.Matches (R.box l a b) x (y-z) := by
  intro p; rw [map_sub,h p,h' p,box_def]

end Matches

lemma Slope.all (h : R.Slope l a x) (e : t < a) :
    R.Matches (R.high l t) x x :=
  fun p => (h.high_eq e p).symm

lemma Slope.none (h : R.Slope (-l) a x) (e : -a < t) :
    R.Matches (R.high l t) x 0 := by
  intro p; rw [map_zero,h.high_zero e p]

/-- A cut gives a lower bound at its own threshold. -/
lemma Matches.slope (h : R.Matches (R.high l t) x y) : R.Slope l t y := by
  intro p
  rw [h p]
  exact (p.loc x).mark_high l t

lemma matches_high (l : Line) (t : ℝ) (x : R.A) :
    R.Matches (R.high l t) x (R.high l t x) :=
  fun p => (R.high_slice l t p.i x).symm

/-- Recover the endpoint bound by testing each strict ceiling on a positive slice. -/
lemma slope_of_open (e : b < a) (h : ∀ t ∈ Set.Ioo b a, R.Slope l t x) :
    R.Slope l a x := by
  intro p c hc hne
  have lower : -c / p.r < a := (div_lt_iff₀ p.pos).mpr (by cash)
  obtain ⟨t, ht, ta⟩ := exists_between (max_lt e lower)
  obtain ⟨bt, ct⟩ := max_lt_iff.mp ht
  have strict := (div_lt_iff₀ p.pos).mp ct
  exact h t ⟨bt, ta⟩ p (show -(t * p.r) < c by cash) hne

/-- The two slope bounds are equivalent to selecting the first summand
at every interior threshold. The cuts need no continuity in the threshold. -/
theorem slope_split_iff (e : b < a) :
    R.Slope l a x ∧ R.Slope (-l) (-b) y ↔
      ∀ t ∈ Set.Ioo b a, R.Matches (R.high l t) (x + y) x := by
  constructor
  · rintro ⟨hx, hy⟩ t ⟨bt, ta⟩ p
    have low : - -b < t := by simpa only [neg_neg] using bt
    rw [map_add, map_add, hx.high_eq ta, hy.high_zero low, add_zero]
  intro h
  refine ⟨slope_of_open e (fun t ht => (h t ht).slope), ?_⟩
  apply slope_of_open (neg_lt_neg e)
  intro t ht
  have cut : R.Matches (R.high (-l) t) (x + y) y := by
    intro p
    have first := h (-t) ⟨by cash [ht.2], by cash [ht.1]⟩ p
    have split := R.high_split l (-t) (p.e (x + y))
    rw [neg_neg, ← first, map_add] at split
    rw [map_add]
    exact (add_left_cancel split).symm
  exact cut.slope

/-- Split realizes the tilted cut. -/
lemma matches_split (hx : R.Slope l a x) (hy : R.Slope (-l) b y)
    (h : t < a) (h' : -b < t) : R.Matches (R.high l t) (x+y) x := by
  apply (slope_split_iff (h'.trans h)).mp _ t ⟨h', h⟩
  rw [neg_neg]
  exact ⟨hx, hy⟩

/-- One empty symmetric box already gives both bounds at its radius.
The two endpoint cuts agree, so the zero cut separates their complementary pieces. -/
lemma sign_of_empty_box {d : ℝ} (hd : 0 < d)
    (empty : ∀ p : R.Point, R.box l (-d) d (p.e x) = 0) :
    R.Slope l d (R.high l 0 x) ∧ R.Slope (-l) d (R.high (-l) 0 x) := by
  have upper := (matches_high (R := R) l d x).slope
  have lower := (matches_high (R := R) (-l) d x).slope
  have cut := matches_split upper lower hd (neg_lt_zero.mpr hd)
  have pieces (p : R.Point) :
      p.e (R.high l d x + R.high (-l) d x) = p.e x := by
    have eq := sub_eq_zero.mp (show R.high l (-d) (p.e x) - R.high l d (p.e x) = 0 from empty p)
    rw [map_add, matches_high l d x p, matches_high (-l) d x p, ← eq]
    simpa only [neg_neg] using R.high_split l (-d) (p.e x)
  have first (p : R.Point) : p.e (R.high l d x) = p.e (R.high l 0 x) := by
    rw [cut p, pieces p, matches_high l 0 x p]
  constructor
  · intro p
    rw [← first p]
    exact upper p
  intro p
  have split := R.high_split l 0 x
  rw [neg_zero] at split
  have eq := (pieces p).trans (congrArg p.e split.symm)
  rw [map_add, map_add, first p] at eq
  rw [← add_left_cancel eq]
  exact lower p

/-- Interior boxes characterize the sign gap without a condition on its boundary. -/
theorem sign_iff_empty_boxes {d : ℝ} (hd : 0 < d) :
    (R.Slope l d (R.high l 0 x) ∧ R.Slope (-l) d (R.high (-l) 0 x)) ↔
      ∀ u ∈ Set.Ioo 0 d, ∀ p : R.Point, R.box l (-u) u (p.e x) = 0 := by
  constructor
  · rintro ⟨hx, hy⟩ u ⟨hu, ud⟩ p
    have split := R.high_split l 0 x
    rw [neg_zero] at split
    have cut (t : ℝ) (ht : -d < t) (td : t < d) := matches_split hx hy td ht p
    rw [split] at cut
    rw [box_def, ← cut (-u) (neg_lt_neg ud) (by cash), ← cut u (by cash) ud, sub_self]
  intro empty
  have bounds (u : ℝ) (hu : u ∈ Set.Ioo 0 d) :=
    sign_of_empty_box hu.1 (empty u hu)
  exact ⟨slope_of_open hd (fun u hu => (bounds u hu).1),
    slope_of_open hd (fun u hu => (bounds u hu).2)⟩

/-- The two weighted endpoint bounds average to minus half a bin width
times the total weight. This works even for signed weights. -/
theorem orient_endpoints (g a b x y : ℝ) :
    (a + b) * (-(3 * g / 2) + g) ≤ a * x + b * y ∨
    (a + b) * (-(3 * g / 2) + g) ≤ a * (-x - g) + b * (-y - g) := by
  rcases le_total (a * x + b * y) (a * (-x - g) + b * (-y - g)) with h | h
  · right
    cash
  · left
    cash

/-- For nonnegative weights the least uniform margin is attained by
equal weights on the two adjacent bins starting at `-g` and `0`. -/
theorem orient_iff (g d : ℝ) :
    (∀ a b x y : ℝ, 0 ≤ a → 0 ≤ b →
      (a + b) * (-d + g) ≤ a * x + b * y ∨
      (a + b) * (-d + g) ≤ a * (-x - g) + b * (-y - g)) ↔ 3 * g / 2 ≤ d := by
  constructor
  · intro h
    rcases h 1 1 (-g) 0 zero_le_one zero_le_one with left | right
    · cash
    · cash
  intro hd a b x y ha hb
  have weaken := mul_le_mul_of_nonneg_left
    (add_le_add (neg_le_neg hd) (le_refl g)) (add_nonneg ha hb)
  exact (orient_endpoints g a b x y).imp (weaken.trans ·) (weaken.trans ·)

end Stage

end OAI.NumberTheory.RankCircuits.Sharp
