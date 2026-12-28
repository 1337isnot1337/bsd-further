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

open Game

variable (G : Game K) [G.Live] {q : ℝ}

/-- Build coarse fences. The first two slots are binned on a fixed
line; orient jointly; the third splits along the two remaining rays. -/
lemma fence (r : Resolution) (hq : 10^10*r.p ≤ q)
    {X : Trio G.Signal} (hx : ∀ j, Integer q (X j)) (axis : Axis) (a b : ℝ) :
    G.Get (2*q) (fun U => ∃ c : r.FenceIndex → r.Row K G.Ω axis,
      Total X (fun i => (c i).x) ∧
      (∀ i, (c i).Spec a b (1000*q) 1) ∧
      ∀ w ∈ U, (∀ j, r.Prepared axis (w.e (X j))) →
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
  choose turn sep using orient (r := r) a b
  let cut i := Cuts.box l (r.coarse.label i) (r.coarse.right i)
  have ax u v : ((l.turn u).away v).axis = axis := by simp [l]
  let row i j v : r.Row K G.Ω axis :=
    let u := turn i j
    { l := (l.turn u).meet v
      axis_eq := by simp [l]
      s := tray (shelf u i) (shelf u j) (-2*r.gap)
      bound := three (shelf_bound u i) (shelf_bound u j)
        (by rw [tray2]; cash [r.radius_big,r.gap_pos,r.gap_le])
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
  have bx := xc w hw (prep 0).first i
  have by' := yc w hw (prep 1).first j
  have bz : w.Take ((l.turn u).away v) 0 (X 2) (z u v) := (zc u w hw v).1
  obtain ⟨gap,small⟩ := (prep 2).sign _ (ax u v)
  have hi := ((after_iff bz).mp gap).fork ((l.turn u).fork_away v)
  have e := (row i j v).axis_eq
  refine ⟨three bx by' bz, three (((prep 0).bin i).bound bx e)
    (((prep 1).bin j).bound by' e) (small.bound bz e),
    above_shelf bx u v, above_shelf by' u v, ?_⟩
  change w.Slope _ (-(-2*r.gap)) _
  rw [neg_mul,neg_neg]
  exact hi

/-! ## Fine binning -/

variable {a b : ℝ}

/-- Clip a label to a previously known bound (lower for the first
two slots, upper for the third slot). -/
def clip (j : Fin 3) (x y : ℝ) :=
  if j = 2 then min x y else max x y

lemma clip_bound (j) {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |clip j x y| ≤ B := by
  unfold clip; split <;> cash

/-- Stop the fine grid one tolerance beyond the fence. This leaves
the high cut unchanged on the fenced input, even at the fence itself. -/
def edge (j : Fin 3) (ε x y : ℝ) :=
  if j = 2 then min x (y + ε) else max x (y - ε)

lemma Row.Fence.high {c : r.Row K Ω axis} {w : Watch K Ω} {X}
    (h : c.Fence w X) (j) (x : ℝ) (p : w.R.Point) :
    w.R.high c.l (edge j r.eta x (c.s j)) (p.e (w.e (c.x j))) =
      w.R.high c.l x (p.e (w.e (c.x j))) := by
  have he := r.eta_pos
  unfold edge
  split
  · subst j
    rcases le_total x (c.s 2 + r.eta) with hx | hx
    · rw [min_eq_left hx]
    rw [min_eq_right hx, h.hi2.high_zero (t := c.s 2 + r.eta) (by cash),
      h.hi2.high_zero (t := x) (by cash)]
  · rename_i hj
    have low : w.Slope c.l (c.s j) (c.x j) := by
      fin_cases j
      · exact h.lo0
      · exact h.lo1
      · exact (hj rfl).elim
    rcases le_total (c.s j - r.eta) x with hx | hx
    · rw [max_eq_left hx]
    rw [max_eq_right hx, low.high_eq (t := c.s j - r.eta) (by cash),
      low.high_eq (t := x) (by cash)]

/-- Both adjusted endpoints lie within one tolerance of the clipped label.
A bin wholly beyond the adjusted fence collapses to a zero-width box. -/
lemma edge_bounds (j) (x y : ℝ) (ε : ℝ) (he : 0 < ε) :
    clip j x y - ε ≤ edge j ε x y ∧
    edge j ε x y ≤ edge j ε (x + ε) y ∧
    edge j ε (x + ε) y ≤ clip j x y + ε := by
  unfold edge clip
  split
  · exact ⟨by cash, by cash, by cash⟩
  · exact ⟨by cash, by cash, by cash⟩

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

/-- Refine a coarse row by clipping both the labels and the fine cuts. -/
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
  let cut i j := Cuts.box c.l (edge j r.eta (s i j) (c.s j))
    (edge j r.eta (s i j + r.eta) (c.s j))
  let d (i : r.FineIndex) : r.Row K G.Ω axis :=
    { l := c.l, axis_eq := c.axis_eq
      s := fun j => clip j (s i j) (c.s j)
      bound := fun j => clip_bound j (r.fine.bound _) (c.bound j)
      x := fun j => f j (k i j)
      cut := fun j => (c.cut j).thenDo (cut i j)
      over := fun j => ⟨c.over j, c.axis_eq⟩ }
  refine ⟨d,total_cube (f := f) e,fun i => ?_,?_⟩
  · refine ⟨⟨clip_separated (t := s i) ha hb hc.separation,
      fun j => (fs j _).mono (by cash), fun j => by simp [d,cut,Cuts.length,hc.length]⟩, ?_⟩
    intro j R x t ht hx
    obtain ⟨lo, order, hi⟩ := edge_bounds j (s i j) (c.s j) r.eta r.eta_pos
    have rate := (c.cut j).rate hx
    exact ⟨(rate.box_lo ht.le order c.l).lower (mul_le_mul_of_nonneg_right lo ht.le),
      (rate.box_hi ht.le order c.l).lower (mul_le_mul_of_nonneg_right (neg_le_neg hi) ht.le)⟩
  intro w hw X fence i
  constructor
  intro j
  apply (fence.read j).chain (v := cut i j)
  intro p
  rw [fc j w hw (fence.small j) (k i j) p]
  unfold cut
  symm
  rw [Cuts.act, box_def, fence.high, fence.high]
  rfl

/-- One-axis separation lemma. -/
theorem separate (r : Resolution) (hq : 10^10*r.p ≤ q)
    {X : Trio G.Signal} (hx : ∀ j, Integer q (X j)) (axis : Axis)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    G.Get q (fun U => ∃ c : r.RowIndex → r.Row K G.Ω axis,
      Total X (fun i => (c i).x) ∧
      (∀ i, (c i).Fine a b (10^6*q)) ∧
      ∀ w ∈ U, (∀ j, r.Prepared axis (w.e (X j))) →
        ∀ i, (c i).Sound w X) := by
  have hr := r.big
  refine (fence G r hq hx axis a b).bind (by cash) ?_
  rintro U ⟨c,t,hc,h⟩
  refine (Get.batch (fun i => refine_row G ha hb hq (hc i)) _ (by lcash [r.fence_size])).map ?_
  intro V f sub
  choose d u hd g using f
  exact ⟨fun i => d i.1 i.2,
    t.trans (Z := fun i j => (d i j).x) u, fun _ => hd _ _,
    fun w hw prep i => g i.1 w hw X (h w (sub hw) prep i.1) i.2⟩

end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
