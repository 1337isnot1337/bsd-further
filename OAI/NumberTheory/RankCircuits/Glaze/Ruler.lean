/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.EC.Torus
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open EC
variable {m : ℕ} [NeZero m]

/-- Boundary sites for blocks of length b. -/
def strip (m b r : ℕ) : Finset (ZMod m) :=
  (Finset.range (m / b + 2)).biUnion fun i =>
    (Finset.Icc (-(r : ℤ)) r).image fun t : ℤ => ((i * b : ℕ) : ZMod m) + t

omit [NeZero m] in
lemma strip_count (b r : ℕ) :
    (strip m b r).card ≤ (m/b+2)*(2*r+1) := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans ?_)
  rw [Finset.sum_const, Finset.card_range, Int.card_Icc, smul_eq_mul]
  gcongr; omega

lemma peel {b r : ℕ} (hp : 0 < b) {x y : ZMod m} (ok : x ∉ strip m b r)
    (dy : (y-x).valMinAbs.natAbs ≤ r) : y.val / b = x.val / b := by
  let q := x.val/b
  have low : q*b ≤ x.val := Nat.div_mul_le_self ..
  have high : x.val < (q+1)*b := (Nat.div_lt_iff_lt_mul hp).mp (lt_add_one q)
  have qm : q ≤ m/b := Nat.div_le_div_right x.val_lt.le
  have far (a i : ℕ) (hi : i < m/b+2) (e : (a : ZMod m) = ↑(i*b)) :
      ¬ (-(r:ℤ) ≤ (x.val:ℤ) - a ∧ (x.val:ℤ) - a ≤ r) := by
    intro t
    refine ok (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,Finset.mem_image.mpr
      ⟨_,Finset.mem_Icc.mpr t, ?_⟩⟩)
    rw [←e]
    simp
  have lo : q*b+r < x.val := by
    have := far (q*b) q (by omega) rfl; omega
  have hi : x.val+r < (q+1)*b := by
    have := far ((q+1)*b) (q+1) (by omega) rfl; omega
  have sz : x.val+r < m := by
    have g := far m 0 (Nat.succ_pos _) (by simp)
    have := x.val_lt; omega
  let k := (x.val : ℤ) + (y-x).valMinAbs
  have lk : 0 ≤ k := by omega
  have cast : (k.toNat : ZMod m) = y := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg lk]
    simp [k,ZMod.coe_valMinAbs]
  have gy : y.val = k.toNat := cast ▸ ZMod.val_natCast_of_lt (by omega)
  rw [gy]
  exact Nat.div_eq_of_lt_le (show q*b ≤ k.toNat by omega)
    (show k.toNat < (q+1)*b by omega)

lemma span_div {b : ℕ} (hp : 0 < b) {x y : ZMod m}
    (h : x.val/b = y.val/b) : (y-x).valMinAbs.natAbs ≤ b := by
  -- The common quotient cancels, leaving two remainders less than b.
  have hx := Nat.mod_add_div x.val b
  have hy := Nat.mod_add_div y.val b
  rw [h] at hx
  have rx := Nat.mod_lt x.val hp
  have ry := Nat.mod_lt y.val hp
  rcases le_total x.val y.val with le | le
  · rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub le]
    omega
  rw [← neg_sub x y, ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub le]
  omega

/-- Grid arm radius, in integral units, when centered at zero. -/
lemma grid_distance (x : Grid m) :
    m * ‖(x : Pt)‖ =
      max |((Grid.ofPair.symm x).1.valMinAbs : ℝ)|
          |((Grid.ofPair.symm x).2.valMinAbs : ℝ)| := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Grid.ofPair.surjective x
  rw [Grid.ofPair.symm_apply_apply]
  have e := Grid.pair_intCast (n := m) a.valMinAbs b.valMinAbs
  rw [ZMod.coe_valMinAbs,ZMod.coe_valMinAbs] at e
  have mp : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  change _ * ‖(Grid.pair (a,b) : Pt)‖ = _
  have hz : ‖Z.mk (a.valMinAbs/m) (b.valMinAbs/m)‖ =
      max |(a.valMinAbs:ℝ)| |(b.valMinAbs:ℝ)| / m := by
    rw [Z.norm_def,Z.u_mk,Z.v_mk,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,
      abs_of_pos mp,max_div_div_right mp.le]
  rw [e,norm_pr,hz,mul_div_cancel₀ _ mp.ne']
  rw [hz,div_le_iff₀ mp,max_le_iff]
  have hh (y : ZMod m) : |(y.valMinAbs:ℝ)| ≤ 1/2 * m := by
    have : y.valMinAbs.natAbs*2 ≤ m := (Nat.le_div_iff_mul_le (by decide)).mp (ZMod.natAbs_valMinAbs_le y)
    have : |(y.valMinAbs:ℝ)| * 2 ≤ m := by simpa using Nat.cast_le (α := ℝ) |>.mpr this
    linarith
  exact ⟨hh _,hh _⟩

lemma close_iff (x y : Grid m) (r : ℕ) :
    m * dist (y : Pt) (x : Pt) ≤ (r : ℝ) ↔
      ((Grid.ofPair.symm y).1 - (Grid.ofPair.symm x).1).valMinAbs.natAbs ≤ r ∧
      ((Grid.ofPair.symm y).2 - (Grid.ofPair.symm x).2).valMinAbs.natAbs ≤ r := by
  rw [dist_eq_norm, ← AddSubgroup.coe_sub, grid_distance, map_sub,max_le_iff]
  simp only [Prod.fst_sub, Prod.snd_sub, ←Int.cast_abs, ←Int.natCast_natAbs,
    Int.cast_natCast, Nat.cast_le]

variable (a : ℕ) (s : Grid m ≃ Grid m)

abbrev Bin (m a : ℕ) := Fin (m / a + 1) × Fin (m / a + 1)

def segment (x : ZMod m) : Fin (m / a + 1) :=
  ⟨x.val / a, Nat.lt_succ_of_le (Nat.div_le_div_right x.val_lt.le)⟩

def bin (x : Grid m) : Bin m a :=
  (segment a (Grid.ofPair.symm (s x)).1, segment a (Grid.ofPair.symm (s x)).2)

def face {m a} (j : Bin m a) : ℕ × ℕ := (j.1.val / a, j.2.val / a)

@[simp] lemma faced (x : Grid m) :
    face (bin a s x) =
      ((Grid.ofPair.symm (s x)).1.val/(a*a), (Grid.ofPair.symm (s x)).2.val/(a*a)) := by
  simp [face,bin,segment,Nat.div_div_eq_div_mul]

lemma span_bin (ap : 0 < a) {x y : Grid m} (h : bin a s x = bin a s y) :
    m * dist (s y : Pt) (s x : Pt) ≤ (a : ℝ) := by
  rw [close_iff]
  exact ⟨span_div ap (congrArg (fun j => j.1.val) h), span_div ap (congrArg (fun j => j.2.val) h)⟩

lemma span_face (ap : 0 < a) {x y : Grid m} (h : face (bin a s x) = face (bin a s y)) :
    m * dist (s y : Pt) (s x : Pt) ≤ ((a*a:ℕ) : ℝ) := by
  simp only [faced, Prod.mk.injEq] at h
  rw [close_iff]
  exact ⟨span_div (by positivity) h.1, span_div (by positivity) h.2⟩

open Finset Classical

def rim (r : ℕ) : Finset (Grid m) :=
  ((strip m (a * a) r ×ˢ univ) ∪ (univ ×ˢ strip m (a * a) r)).map
    (Grid.ofPair.toEquiv.trans s.symm).toEmbedding

lemma rim_count (r : ℕ) :
    (rim a s r).card ≤ 2*m*((m/(a*a)+2)*(2*r+1)) := by
  rw [rim,card_map]
  refine (card_union_le ..).trans ?_
  rw [card_product, card_product, card_univ, ZMod.card]
  nlinarith [Nat.mul_le_mul_left m (strip_count (m := m) (a*a) r)]

lemma rim_near (ap : 0 < a) {x y : Grid m} {r : ℕ} (ok : x ∉ rim a s r)
    (h : m * dist (s y : Pt) (s x : Pt) ≤ (r : ℝ)) : face (bin a s x) = face (bin a s y) := by
  have w : Grid.ofPair.symm (s x) ∉
      (strip m (a*a) r ×ˢ univ) ∪ (univ ×ˢ strip m (a*a) r) :=
    fun hw => ok (mem_map.mpr ⟨_,hw, by
      change s.symm (Grid.ofPair (Grid.ofPair.symm (s x))) = _
      simp⟩)
  simp [mem_product] at w
  rw [close_iff] at h
  rw [faced, faced]
  congr 1
  · exact (peel (by positivity) w.1 h.1).symm
  exact (peel (by positivity) w.2 h.2).symm

end OAI.NumberTheory.RankCircuits.Glaze
