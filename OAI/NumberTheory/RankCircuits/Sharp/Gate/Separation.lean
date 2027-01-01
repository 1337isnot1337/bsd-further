/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Preparation
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Triform

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Stage

variable {K : Type} [Field K] {Ω : Type}

namespace Resolution

variable (r : Resolution)

abbrev FenceIndex := r.coarse.I × r.coarse.I × Bool
abbrev FineIndex := r.fine.I × r.fine.I × r.fine.I
abbrev RowIndex := r.FenceIndex × r.FineIndex

lemma fence_size : Fintype.card r.FenceIndex ≤ exp (2000*r.p) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  lcash [r.big,r.coarse_size]

lemma fine_index_size : Fintype.card r.FineIndex ≤ exp (3*10^10*r.p) := by
  rw [Fintype.card_prod,Fintype.card_prod]
  lcash [r.fine_size]

lemma row_size : Fintype.card r.RowIndex ≤ exp (10^11*r.p) := by
  rw [Fintype.card_prod]
  lcash [r.big,r.fence_size,r.fine_index_size]

/-- A line with bounded labels. -/
structure Stencil (axis : Axis) where
  l : Line
  axis_eq : l.axis = axis
  s : Trio ℝ
  bound j : |s j| ≤ 3*r.radius

/-- One row of slope data, pieces and cutting words. -/
structure Row (K Ω : Type) (axis : Axis) extends r.Stencil axis where
  x : Trio (Ω → K)
  cut : Trio Cuts
  over j : (cut j).Over axis

variable {r : Resolution} {axis : Axis}

def Stencil.Near (c : r.Stencil axis) (ε : ℝ)
    (w : Watch K Ω) (X : Trio (Ω → K)) :=
  ∀ j, w.R.Near c.l ε (c.s j) (w.e (X j))

namespace Row

structure Spec (c : r.Row K Ω axis) (a b cost : ℝ) (n : ℕ) : Prop where
  separation : (a+b)*(c.s 2 + r.gap) ≤ a*c.s 0 + b*c.s 1
  int j : Integer cost (c.x j)
  length j : (c.cut j).length = n

/-- Coarse fencing. -/
structure Fence (c : r.Row K Ω axis) (w : Watch K Ω) (X : Trio (Ω → K)) : Prop where
  read j : w.Reads (c.cut j) (X j) (c.x j)
  small j : w.R.Bounded c.l r.radius (w.e (c.x j))
  lo0 : w.Slope c.l (c.s 0) (c.x 0)
  lo1 : w.Slope c.l (c.s 1) (c.x 1)
  hi2 : w.Slope (-c.l) (-c.s 2) (c.x 2)

/-- The fine cuts enforce the labels on every input of positive rate,
including inputs substituted later in a patch. -/
structure Fine (c : r.Row K Ω axis) (a b cost : ℝ) : Prop extends c.Spec a b cost 2 where
  bounds (j) {R : Stage K} {x : R.A} {t : ℝ} : 0 < t → R.Rate t x →
    R.Mark c.l ((c.s j - r.eta) * t) ((c.cut j).act R x) ∧
    R.Mark (-c.l) (-(c.s j + r.eta) * t) ((c.cut j).act R x)

structure Sound (c : r.Row K Ω axis) (w : Watch K Ω) (X : Trio (Ω → K)) : Prop where
  read j : w.Reads (c.cut j) (X j) (c.x j)

end Row

/-- Recomposition for a finite list of triples. -/
def Total {I : Type} [Fintype I] (X : Trio (Ω → K)) (Y : I → Trio (Ω → K)) :=
  ∀ w : Watch K Ω, ∀ n p, (∑ i, w.tri n p (Y i)) = w.tri n p X

lemma Total.trans {I J : Type} [Fintype I] [Fintype J] {X : Trio (Ω → K)}
    {Y : I → Trio (Ω → K)} {Z : I → J → Trio (Ω → K)}
    (h : Total X Y) (h' : ∀ i, Total (Y i) (Z i)) :
    Total X (fun ij : I × J => Z ij.1 ij.2) := by
  intro w n p
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun i _ => h' i w n p).trans (h w n p)

/-! ## Coarse slope fences -/

/-- Chosen lower bound after orienting a coarse bin. -/
def shelf (u : Bool) (i : r.coarse.I) :=
  (if u then -r.coarse.label i else r.coarse.label i) - r.gap

lemma shelf_bound (u : Bool) (i : r.coarse.I) :
    |shelf u i| ≤ 3*r.radius := by
  unfold shelf
  split <;> cash [r.coarse.bound i, r.room,r.radius_big,r.gap_pos,r.gap_le]

lemma orient (a b : ℝ) (i j : r.coarse.I) :
    ∃ u, (a+b)*(-2*r.gap + r.gap) ≤ a*shelf u i + b*shelf u j := by
  by_cases h : 0 ≤ a*r.coarse.label i + b*r.coarse.label j
  · exact ⟨false, by simp only [shelf, Bool.false_eq_true, ↓reduceIte]; cash⟩
  exact ⟨true, by simp only [shelf, ↓reduceIte]; cash⟩

lemma above_shelf {w : Watch K Ω} {x y : Ω → K} {l : Line} {i : r.coarse.I}
    (h : w.Box l (r.coarse.label i) (r.coarse.right i) x y) (u v : Bool) :
    w.Slope ((l.turn u).meet v) (shelf u i) y := by
  have near := r.coarse.near h
  cases u
  · exact near.lo.fork (l.fork_meet v)
  · exact near.flip.lo.fork ((-l).fork_meet v)

/-- A bin [x, x + gap] gives the exact lower bound x in one orientation
and -(x + gap) in the other. -/
def endpointShelf (u : Bool) (i : r.coarse.I) : ℝ :=
  if u then -r.coarse.right i else r.coarse.label i

lemma endpointShelf_bound (u : Bool) (i : r.coarse.I) :
    |endpointShelf u i| ≤ 3 * r.radius := by
  cases u
  · change |r.coarse.label i| ≤ 3 * r.radius
    cash [r.coarse.bound i, r.room, r.radius_big]
  · change |-(r.coarse.label i + r.gap)| ≤ 3 * r.radius
    cash [r.coarse.bound i, r.room, r.radius_big, r.gap_pos, r.gap_le]

lemma orient_endpointShelf (a b : ℝ) (i j : r.coarse.I) :
    ∃ u, (a + b) * (-(3 * r.gap / 2) + r.gap) ≤
      a * endpointShelf u i + b * endpointShelf u j := by
  rcases orient_endpoints r.gap a b (r.coarse.label i) (r.coarse.label j) with h | h
  · exact ⟨false, h⟩
  refine ⟨true, ?_⟩
  change _ ≤ a * (-(r.coarse.label i + r.gap)) + b * (-(r.coarse.label j + r.gap))
  simpa only [neg_add, sub_eq_add_neg] using h

lemma above_endpointShelf {w : Watch K Ω} {x y : Ω → K} {l : Line} {i : r.coarse.I}
    (h : w.Box l (r.coarse.label i) (r.coarse.right i) x y) (u v : Bool) :
    w.Slope ((l.turn u).meet v) (endpointShelf u i) y := by
  cases u
  · exact (h.low (r.coarse.order i)).fork (l.fork_meet v)
  · exact (h.upper (r.coarse.order i)).fork ((-l).fork_meet v)

/-- Only the first two slots need bins. Only the third needs the sign gap
and smallness after a zero cut. -/
structure FenceReady (r : Resolution) (axis : Axis) {R : Stage K} (X : Trio R.A) : Prop where
  first (j : Fin 3) : j ≠ 2 → R.Bounded (Line.base axis) r.coarse.rad (X j)
  bin (j : Fin 3) : j ≠ 2 → ∀ k, r.Small axis
    (R.box (Line.base axis) (r.coarse.label k) (r.coarse.right k)) (X j)
  sign (l : Line) : l.axis = axis → After (R.high l 0) l (3 * r.gap / 2) (X 2)
  small (l : Line) : l.axis = axis → r.Small axis (R.high l 0) (X 2)

lemma fenceReady_of_prepared {R : Stage K} {X : Trio R.A}
    (h : ∀ j, r.Prepared axis (X j)) : r.FenceReady axis (R := R) X where
  first j _ := (h j).first
  bin j _ := (h j).bin
  sign l hl p := (((h 2).sign l hl).1 p).lower
    (mul_le_mul_of_nonneg_right (by cash [r.gap_pos]) p.pos.le)
  small l hl := ((h 2).sign l hl).2

open Game

variable (G : Game K) [G.Live] {q : ℝ}

/-- Orient both bins together using their exact endpoints. The third slot
needs a sign margin of only three halves of the gap. -/
lemma fence_of_ready (r : Resolution) (hq : 10^10*r.p ≤ q)
    {X : Trio G.Signal} (hx : ∀ j, Integer q (X j)) (axis : Axis) (a b : ℝ) :
    G.Get (2*q) (fun U => ∃ c : r.FenceIndex → r.Row K G.Ω axis,
      Total X (fun i => (c i).x) ∧
      (∀ i, (c i).Spec a b (1000*q) 1) ∧
      ∀ w ∈ U, r.FenceReady axis (R := w.R) (fun j => w.e (X j)) →
        ∀ i, (c i).Fence w X) := by
  have hr := r.big
  have q4 : 1 ≤ 4*q := by cash
  let l := Line.base axis
  have bin j := G.mesh r.coarse q4 (by lcash [r.coarse_size]) ((hx j).mono (by cash)) l
  have bins := (bin 0).both (bin 1) (c := 3*q) (by cash) (by cash)
  have sign := Get.pair (fun u => G.scatter q4 ((hx 2).mono (by cash)) (l.turn u).other)
  refine (bins.both sign (by cash) (by cash)).map ?_
  rintro U ⟨⟨⟨x,ex,xs,xc⟩,⟨y,ey,ys,yc⟩⟩,h⟩
  choose z ez zs zc using h
  choose turn sep using orient_endpointShelf (r := r) a b
  let cut i := Cuts.box l (r.coarse.label i) (r.coarse.right i)
  have ax u v : ((l.turn u).away v).axis = axis := by simp [l]
  let row i j v : r.Row K G.Ω axis :=
    let u := turn i j
    { l := (l.turn u).meet v
      axis_eq := by simp [l]
      s := tray (endpointShelf u i) (endpointShelf u j) (-(3 * r.gap / 2))
      bound := three (endpointShelf_bound u i) (endpointShelf_bound u j)
        (by
          rw [tray2]
          cash [r.radius_big, r.gap_pos, r.gap_le])
      x := tray (x i) (y j) (z u v)
      cut := tray (cut i) (cut j) (.high ((l.turn u).away v) 0)
      over := three rfl rfl (ax u v) }
  refine ⟨fun t => row t.1 t.2.1 t.2.2, ?_, ?_, ?_⟩
  · exact fun w n p => w.tri_sum n p (X := X) (x := x) (y := y)
      (z := fun i j => z (turn i j)) ex ey (fun i j => ez (turn i j))
  · rintro ⟨i,j,v⟩
    exact ⟨sep i j, three ((xs i).mono (by cash)) ((ys j).mono (by cash))
      ((zs (turn i j) v).mono (by cash)), three rfl rfl rfl⟩

  rintro w hw prep ⟨i,j,v⟩
  let u := turn i j
  have bx := xc w hw (prep.first 0 (by decide)) i
  have by' := yc w hw (prep.first 1 (by decide)) j
  have bz : w.Take ((l.turn u).away v) 0 (X 2) (z u v) := (zc u w hw v).1
  have gap := prep.sign _ (ax u v)
  have small := prep.small _ (ax u v)
  have hi := ((after_iff bz).mp gap).fork ((l.turn u).fork_away v)
  have e := (row i j v).axis_eq
  refine ⟨three bx by' bz, three ((prep.bin 0 (by decide) i).bound bx e)
    ((prep.bin 1 (by decide) j).bound by' e) (small.bound bz e),
    above_endpointShelf bx u v, above_endpointShelf by' u v, ?_⟩
  change w.Slope _ (- -(3 * r.gap / 2)) _
  rw [neg_neg]
  exact hi

/-- Build coarse fences. The first two slots are binned on a fixed
line; orient jointly; the third splits along the two remaining rays. -/
lemma fence (r : Resolution) (hq : 10^10*r.p ≤ q)
    {X : Trio G.Signal} (hx : ∀ j, Integer q (X j)) (axis : Axis) (a b : ℝ) :
    G.Get (2*q) (fun U => ∃ c : r.FenceIndex → r.Row K G.Ω axis,
      Total X (fun i => (c i).x) ∧
      (∀ i, (c i).Spec a b (1000*q) 1) ∧
      ∀ w ∈ U, (∀ j, r.Prepared axis (w.e (X j))) →
        ∀ i, (c i).Fence w X) := by
  refine (fence_of_ready G r hq hx axis a b).map ?_
  rintro U ⟨c, total, spec, sound⟩
  exact ⟨c, total, spec, fun w hw prep => sound w hw (fenceReady_of_prepared prep)⟩

/-! ## Fine binning -/

variable {a b : ℝ}

/-- Clip a label to a previously known bound (lower for the first
two slots, upper for the third slot). -/
def clip (j : Fin 3) (x y : ℝ) :=
  if j = 2 then min x y else max x y

lemma clip_bound (j) {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |clip j x y| ≤ B := by
  unfold clip; split <;> cash

/-- Keep the original bin when its closed interval contains the clipped
label. Otherwise use a zero-width box, also for later substitutions. -/
def fineInterval (ε x y : ℝ) :=
  if x ≤ y ∧ y ≤ x + ε then (x, x + ε) else (y, y)

lemma fineInterval_bounds {ε : ℝ} (he : 0 < ε) (x y : ℝ) :
    let b := fineInterval ε x y
    y - ε ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ y + ε := by
  by_cases h : x ≤ y ∧ y ≤ x + ε
  · simp only [fineInterval, ite_eq_left h]
    exact ⟨sub_le_iff_le_add.mpr h.2, le_add_of_nonneg_right he.le, add_le_add h.1 le_rfl⟩
  · simp only [fineInterval, ite_eq_right h]
    exact ⟨sub_le_self _ he.le, le_rfl, le_add_of_nonneg_right he.le⟩

/-- A nonzero bin on the fenced input contains the clipped label. -/
lemma Row.Fence.box {c : r.Row K Ω axis} {w : Watch K Ω} {X}
    (h : c.Fence w X) (j) (x : ℝ) (p : w.R.Point) :
    let b := fineInterval r.eta x (clip j x (c.s j))
    w.R.box c.l b.1 b.2 (p.e (w.e (c.x j))) =
      w.R.box c.l x (x + r.eta) (p.e (w.e (c.x j))) := by
  by_cases hit : x ≤ clip j x (c.s j) ∧ clip j x (c.s j) ≤ x + r.eta
  · simp only [fineInterval, ite_eq_left hit]
  simp only [fineInterval, ite_eq_right hit]
  rw [box_def, sub_self]
  symm
  by_contra ne
  apply hit
  have order : x ≤ x + r.eta := le_add_of_nonneg_right r.eta_pos.le
  unfold clip
  split
  · subst j
    have hi := (p.loc _).left_le_of_box p.pos order ne (h.hi2 p)
    rw [neg_neg] at hi
    exact ⟨le_min le_rfl hi, (min_le_left ..).trans order⟩
  · rename_i hj
    have lo : w.Slope c.l (c.s j) (c.x j) := by
      fin_cases j
      · exact h.lo0
      · exact h.lo1
      · exact (hj rfl).elim
    exact ⟨le_max_left .., max_le order ((p.loc _).le_right_of_box p.pos order ne (lo p))⟩

lemma clip_separated {s t : Trio ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (a+b)*(s 2 + r.gap) ≤ a*s 0 + b*s 1) :
    (a+b)*(clip 2 (t 2) (s 2) + r.gap) ≤
      a*clip 0 (t 0) (s 0) + b*clip 1 (t 1) (s 1) := by
  simp [clip]; cash

lemma total_cube {I : Type} [Fintype I] {X : Trio (Ω → K)}
    {f : Trio (I → Ω → K)} (h : ∀ j, ∑ i, f j i = X j) :
    Total X (fun i : I × I × I => fun j => f j (tray i.1 i.2.1 i.2.2 j)) := by
  intro w n p
  have e := w.tri_sum n p (X := X) (x := f 0) (y := f 1) (z := fun _ _ => f 2)
    (h 0) (h 1) (fun _ _ => h 2)
  refine (Finset.sum_congr rfl fun i _ => ?_).trans e
  congr 1
  exact (tray_eta _).symm

/-- Refine a coarse row, keeping only the fine cuts that meet the fence. -/
lemma refine_row (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 10^10*r.p ≤ q)
    {c : r.Row K G.Ω axis} (hc : c.Spec a b (1000*q) 1) :
    G.Get (3*q) (fun U => ∃ d : r.FineIndex → r.Row K G.Ω axis,
      Total c.x (fun i => (d i).x) ∧
      (∀ i, (d i).Fine a b (10^6*q)) ∧
      ∀ w ∈ U, ∀ X, c.Fence w X → ∀ i, (d i).Sound w X) := by
  have hr := r.big
  refine (Get.batch (fun j => G.mesh r.fine (by cash) (by lcash [r.fine_size])
    (hc.int j) c.l) (3*q) (by rw [Fintype.card_fin]; lcash)).map ?_
  intro U h
  choose f e fs fc using h

  let k (i : r.FineIndex) := tray i.1 i.2.1 i.2.2
  let s i j := r.fine.label (k i j)
  let label i j := clip j (s i j) (c.s j)
  let bin i j := fineInterval r.eta (s i j) (label i j)
  let cut i j := Cuts.box c.l (bin i j).1 (bin i j).2
  let d (i : r.FineIndex) : r.Row K G.Ω axis :=
    { l := c.l, axis_eq := c.axis_eq
      s := label i
      bound := fun j => clip_bound j (r.fine.bound _) (c.bound j)
      x := fun j => f j (k i j)
      cut := fun j => (c.cut j).thenDo (cut i j)
      over := fun j => ⟨c.over j, c.axis_eq⟩ }
  refine ⟨d,total_cube (f := f) e,fun i => ?_,?_⟩
  · refine ⟨⟨clip_separated (t := s i) ha hb hc.separation,
      fun j => (fs j _).mono (by cash), fun j => by simp [d,cut,Cuts.length,hc.length]⟩, ?_⟩
    intro j R x t ht hx
    obtain ⟨lo, order, hi⟩ := fineInterval_bounds r.eta_pos (s i j) (label i j)
    have rate := (c.cut j).rate hx
    exact ⟨(rate.box_lo ht.le order c.l).lower (mul_le_mul_of_nonneg_right lo ht.le),
      (rate.box_hi ht.le order c.l).lower (mul_le_mul_of_nonneg_right (neg_le_neg hi) ht.le)⟩
  intro w hw X fence i
  constructor
  intro j
  apply (fence.read j).chain (v := cut i j)
  intro p
  exact (fc j w hw (fence.small j) (k i j) p).trans (fence.box j (s i j) p).symm

/-- Fine refinement uses only the bounds needed for the coarse fence. -/
theorem separate_of_ready (r : Resolution) (hq : 10^10*r.p ≤ q)
    {X : Trio G.Signal} (hx : ∀ j, Integer q (X j)) (axis : Axis)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    G.Get q (fun U => ∃ c : r.RowIndex → r.Row K G.Ω axis,
      Total X (fun i => (c i).x) ∧
      (∀ i, (c i).Fine a b (10^6*q)) ∧
      ∀ w ∈ U, r.FenceReady axis (R := w.R) (fun j => w.e (X j)) →
        ∀ i, (c i).Sound w X) := by
  have hr := r.big
  refine (fence_of_ready G r hq hx axis a b).bind (by cash) ?_
  rintro U ⟨c,t,hc,h⟩
  refine (Get.batch (fun i => refine_row G ha hb hq (hc i)) _ (by lcash [r.fence_size])).map ?_
  intro V f sub
  choose d u hd g using f
  exact ⟨fun i => d i.1 i.2,
    t.trans (Z := fun i j => (d i j).x) u, fun _ => hd _ _,
    fun w hw prep i => g i.1 w hw X (h w (sub hw) prep i.1) i.2⟩

/-- One-axis separation lemma. -/
theorem separate (r : Resolution) (hq : 10^10*r.p ≤ q)
    {X : Trio G.Signal} (hx : ∀ j, Integer q (X j)) (axis : Axis)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    G.Get q (fun U => ∃ c : r.RowIndex → r.Row K G.Ω axis,
      Total X (fun i => (c i).x) ∧
      (∀ i, (c i).Fine a b (10^6*q)) ∧
      ∀ w ∈ U, (∀ j, r.Prepared axis (w.e (X j))) →
        ∀ i, (c i).Sound w X) := by
  refine (separate_of_ready G r hq hx axis ha hb).map ?_
  rintro U ⟨c, total, fine, sound⟩
  exact ⟨c, total, fine, fun w hw prep => sound w hw (fenceReady_of_prepared prep)⟩

end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
