/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.ANG.Paint.Wash
public import OAI.NumberTheory.EllipticRank.ANG.Balance
public import OAI.NumberTheory.RankCircuits.W.Shell

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

open scoped Pointwise RealInnerProductSpace
open Set

section
variable {l z : Sector ι} {j i : Band} {δ : ℝ}

/-- What we need from a slab choice. -/
structure Shim (δ : ℝ) (i j : Band) : Prop where
  ok : δ ≤ 1
  lo : i.a < (1 - δ) * j.a
  hi : j.b < i.b

private def cap (k : Sector ι) (r : ℝ) := {p ∈ k.cone | p none ≤ r}

private lemma zero_cap {r : ℝ} (h : 0 ≤ r) : (0 : Mom ι) ∈ cap k r :=
  ⟨Sector.cone_faces.mpr (by simp), h⟩

private lemma separate (h : Grazes k l z δ) (s : Shim δ i j) :
    ∃ (f : Face ι) (u v : ℝ),
      (∀ p ∈ cap k i.a, f p < u) ∧ (∀ p ∈ cap l i.b, f p < v) ∧
      ∀ p ∈ z.cone, j.a ≤ p none → u+v < f p := by
  -- The first input supplies at least the fraction 1 - δ of the output height.
  have price (p) (hp : p ∈ k.cone) (q) (hq : q ∈ l.cone) (hz : p + q ∈ z.cone) :
      (1 - δ) * (p + q) none ≤ p none := by
    rw [sub_mul, one_mul, sub_le_iff_le_add]
    exact add_le_add le_rfl (h p hp q hq hz)
  obtain ⟨f, left, right, high⟩ := balance_cone
    (x := k) (y := l) (z := z) (a := coord none) (b := 0) (c := (1 - δ) • coord none)
    (fun p hp q hq hz => by simpa using price p hp q hq hz)
  -- Split the strict gap between the two input bounds.
  obtain ⟨u, hu, gap⟩ := exists_between s.lo
  obtain ⟨w, hw, hw'⟩ := exists_between gap
  refine ⟨f, u, w - u, ?_, ?_, ?_⟩
  · intro p hp
    exact (left p hp.1).trans_lt (hp.2.trans_lt hu)
  · intro q hq
    exact (right q hq.1).trans_lt (sub_pos.mpr hw)
  · intro r hr hrj
    rw [add_sub_cancel]
    exact hw'.trans_le ((mul_le_mul_of_nonneg_left hrj (sub_nonneg.mpr s.ok)).trans (high r hr))
end

abbrev sig (w : World S p α) (x : α → ℤ) := w.x.wval (fun u => (x u : Ainf p))

variable {w : World S p α} {x y : α → ℤ} {l z : Sector ι} {j i : Band} {δ : ℝ}
variable {U : Set (Space ι)}

-- Explicit constructor of frame for Space reducibility
local notation "F₀" => Frame.mk _ a
local notation "e" => w.M.wact.e F₀

private lemma bound_pos {b : ℝ} (hb : 0 < b) {f : Face ι} {r : ℝ}
    (low : ∀ q ∈ cap k b, f q < r) :
    0 < r := by simpa using low _ (zero_cap hb.le)

/-- After truncating horizontally we may also restrict by any halfspace
strictly containing the resulting cone cap. -/
private lemma truncate_half (hw : w.Forward) (hx : HazeAt a k w x)
    {b : ℝ} (hb : 0 < b) {f : Face ι} {r : ℝ}
    (low : ∀ q ∈ cap k b, f q < r) :
    e (half (dual ι f) r) (e ((F₀).below b) (sig w x)) =
      e ((F₀).below b) (sig w x) := by
  have rp := bound_pos hb low
  by_cases nz : dual ι f = 0
  · rw [nz, show half 0 r = (univ : Set (Space ι)) by ext; simp [rp], Action.univ]
  rw [show e ((F₀).below b) (sig w x) = e (strip (-1) b) (sig w x) from by
    change _ = e ((F₀).above (-1) ∩ (F₀).below b) _
    rw [inter_comm, ← Action.inter _ _ ((F₀).below_cell hb.ne')
      ((F₀).above_cell (by norm_num)), hw.wval F₀ _ _ (by norm_num)]]
  have cut : IsCut (strip (-1) b) (dual ι f) r :=
    ⟨Frame.strip_cell F₀ (by norm_num) hb.ne', nz, fun _ => rp.ne'⟩
  rw [Action.inter _ _ (isCell_half _ rp.ne') cut.cell, inter_comm]
  conv_rhs => rw [← w.M.wact.cut F₀ cut]
  apply (add_eq_left.mpr _).symm
  apply hx _ cut.flip.left ⟨_,_,inter_subset_left⟩
  intro q h c
  have qb : mom ι q none ≤ b :=
    (isClosed_le ((continuous_apply none).comp (mom ι).continuous) continuous_const).closure_subset_iff.mpr
      (fun _ m => m.1.2.le) h
  apply (low _ ⟨c,qb⟩).not_ge
  apply (isClosed_le continuous_const (f.continuous.comp (mom ι).continuous)).closure_subset_iff.mpr
    _ h
  intro q m
  change r ≤ f (mom ι q)
  rw [← dual_inner]
  exact le_of_lt (by simpa only [mem_half,inner_neg_left,neg_lt_neg_iff] using m.2)

lemma trim_signal (hw : w.Forward)
    (hx : HazeAt a k w x) (hy : HazeAt a l w y)
    (h : Grazes k l z δ) (s : Shim δ i j)
    (cell : IsCell U) (band : U ⊆ (F₀).slab j)
    (inCone : ∀ q ∈ U, mom ι q ∈ z.cone) :
    e U (sig w x * sig w y) =
      e U (e ((F₀).slab i) (sig w x) * sig w y) := by
  have jp := j.pos.trans j.lt
  have ip := i.pos.trans i.lt
  have ub : U ⊆ (F₀).below j.b := fun _ m => (band m).2
  rw [← Action.trunc_left (hw.wval _ _) cell jp ub s.hi]
  rw [← Action.hcut _ _ ((F₀).below_cell ip.ne') i.pos.ne',
      inter_eq_right.mpr (show (F₀).below i.a ⊆ (F₀).below i.b
        from fun q h => (show q.fst < i.a from h).trans i.lt), inter_comm,
      add_mul,map_add]
  apply add_eq_right.mpr
  rw [mul_comm, ← Action.trunc_left ((hw.wval _ _).project ((F₀).below_cell i.pos.ne'))
    cell jp ub s.hi, mul_comm]
  obtain ⟨f,u,v,lo,hi,gt⟩ := separate h s
  have up := bound_pos i.pos lo
  have vp := bound_pos ip hi
  have cell' := isCell_half (dual ι f) (add_pos up vp).ne'
  apply Action.disjoint_range _ _ cell cell'
  · rw [Set.disjoint_left]
    intro q m
    rw [mem_half,dual_inner]
    exact (gt _ (inCone q m) (band m).1.le).asymm
  · refine Action.mul _ _ (isCell_half (dual ι f) up.ne') (isCell_half (dual ι f) vp.ne')
      cell' ?_ (truncate_half hw hx i.pos lo) (truncate_half hw hy ip hi)
    rintro _ ⟨p,hp,q,hq,rfl⟩
    rw [mem_half, inner_add_right]
    exact add_lt_add hp hq

end OAI.NumberTheory.EllipticRank.ANG
