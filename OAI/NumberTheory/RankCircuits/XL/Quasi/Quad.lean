/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Goal
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Serre
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Homogeneous relations among integral series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open PowerSeries OAI.NumberTheory.Transcendence.Exponential.ME

abbrev ZSer := PowerSeries ℤ

def castS : ZSer →+* PowerSeries ℂ := map (Int.castRingHom ℂ)

lemma coeff_castS (f : ZSer) (n : ℕ) : coeff n (castS f) = ↑(coeff n f) :=
  coeff_map ..

lemma castS_mk (a : ℕ → ℤ) : castS (mk a) = intSeries a := by
  ext; simp [coeff_castS, coeff_intSeries]

lemma castS_injective : Function.Injective castS := by
  intro _ _ h; ext n
  exact Int.cast_injective (α := ℂ) (by rw [← coeff_castS, ← coeff_castS, h])

namespace Frame

def anomaly : ZSer := mk (eisCoeff 1 (-24))
def a4 : ZSer := mk (eisCoeff 3 240)
def a6 : ZSer := mk (eisCoeff 5 (-504))
def tower := a4 ^ 3
def disc := tower - a6 ^ 2

lemma cast_anomaly : castS anomaly = e2 := castS_mk _
lemma cast_a4 : castS a4 = e4 := castS_mk _
lemma cast_a6 : castS a6 = e6 := castS_mk _

lemma tower_hol (n : ℕ) : castS tower ∈ hol n 12 := by
  rw [tower, map_pow, cast_a4]
  exact hol_pow (e4_mem_hol n) 3

lemma disc_hol (n : ℕ) : castS disc ∈ hol n 12 := by
  rw [disc, map_sub, map_pow, cast_a6]
  exact Submodule.sub_mem _ (tower_hol n) (hol_pow (e6_mem_hol n) 2)

lemma order_anomaly : order anomaly = 0 := by
  exact_mod_cast ((order_eq_nat (n := 0) (φ := anomaly)).mpr (by simp [anomaly, eisCoeff]))

lemma anomaly_ne : anomaly ≠ 0 :=
  order_finite_iff_ne_zero.mp (by simp [order_anomaly])

lemma order_tower : order tower = 0 := by
  exact_mod_cast ((order_eq_nat (n := 0) (φ := tower)).mpr (by simp [tower, a4, eisCoeff]))

lemma order_disc : order disc = 1 := by
  rw [← Nat.cast_one (R := ℕ∞), order_eq_nat]
  norm_num [disc,tower,a4,a6,pow_succ,coeff_one_mul,eisCoeff]

end Frame

open _root_.OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

@[ext]
structure Quad where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
deriving DecidableEq

def Quad.base (x : Quad) := 2 * x.i + 12 * x.j + 12 * x.k
def Quad.wt (u : ℕ) (x : Quad) := x.base + u * x.l

def Quad.term (f : ZSer) (x : Quad) : ZSer := anomaly ^ x.i * tower ^ x.j * disc ^ x.k * f ^ x.l

structure Pack where
  s : Finset Quad
  c : Quad → ℤ
  ne : s.Nonempty
  nz : ∀ x ∈ s, c x ≠ 0

namespace Pack

variable (p : Pack) {u w : ℕ}

def Homog (u w : ℕ) : Prop := ∀ x ∈ p.s, x.wt u = w

def term (f : ZSer) (x : Quad) : ZSer := ↑(p.c x) * x.term f

def eval (f : ZSer) : ZSer := ∑ x ∈ p.s, p.term f x

lemma factor (f : ZSer) (d : ℕ) (hd : ∀ x ∈ p.s, x.l = d) :
    p.eval f = p.eval 1 * f^d := by
  unfold eval
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by simp [term, Quad.term, hd x hx, mul_assoc]

def restrict (t : Finset Quad) (ht : t ⊆ p.s) (ne : t.Nonempty) : Pack :=
  ⟨t, p.c, ne, fun _ h => p.nz _ (ht h)⟩

def marked (wgt : Quad → ℕ) (f : ZSer) : ZSer := ∑ x ∈ p.s, (wgt x : ZSer) * p.term f x

def Irred (f : ZSer) : Prop := p.eval f = 0 ∧ ∀ q : Pack, q.s ⊂ p.s → q.eval f ≠ 0

variable {p} {f : ZSer}

lemma extract (h : p.eval f = 0) : ∃ q : Pack, q.s ⊆ p.s ∧ q.Irred f := by
  induction p using (measure (fun x : Pack => x.s.card)).wf.induction with
  | h p ih =>
    by_cases g : ∀ q : Pack, q.s ⊂ p.s → q.eval f ≠ 0
    · exact ⟨p,le_rfl,h,g⟩
    push Not at g
    obtain ⟨q,t,g⟩ := g
    obtain ⟨r,s,k⟩ := ih q (Finset.card_lt_card t) g
    exact ⟨r,s.trans t.1,k⟩

lemma Irred.fixed (h : p.Irred f) {wgt : Quad → ℕ} (hm : p.marked wgt f = 0) :
    ∃ d, ∀ x ∈ p.s, wgt x = d := by
  obtain ⟨x,hx⟩ := p.ne
  let d := wgt x
  use d
  by_contra! fail
  let t := p.s.filter (fun y => wgt y ≠ d)
  let q : Pack := ⟨t, fun y => (↑(wgt y) - (d:ℤ)) * p.c y,
    let ⟨y,hy,hn⟩ := fail; ⟨y,Finset.mem_filter.mpr ⟨hy,hn⟩⟩, by
      intro y h
      obtain ⟨hy,hn⟩ := Finset.mem_filter.mp h
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hn)) (p.nz y hy)⟩
  have sub : q.s ⊂ p.s :=
    ⟨Finset.filter_subset .., fun e => (Finset.mem_filter.mp (e hx)).2 rfl⟩
  apply h.2 q sub
  rw [eval, Finset.sum_subset sub.1]
  · rw [← show p.marked wgt f - d * p.eval f = 0 by rw [hm, h.1]; ring,
      marked, eval, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [term, q, sub_mul, mul_assoc]
  · intro y hy hn
    have : wgt y = d := not_not.mp fun h => hn (Finset.mem_filter.mpr ⟨hy,h⟩)
    simp [term, q, this]

variable {R : Type} [CommRing R] {δ : Derivation ℤ R R}

/-- Differentiate a relation while keeping the tower and discriminant constant.
Multiplying by the images of both varying series avoids division. -/
lemma vertical_identity (h : p.eval f = 0)
    (ι : ZSer →+* R) (ht : δ (ι tower) = 0) (hd : δ (ι disc) = 0) :
    ι (anomaly * p.marked Quad.l f) * δ (ι f) =
      ι (-(f * p.marked Quad.i f)) * δ (ι anomaly) := by
  let c := ι anomaly * ι f
  let L (u r : R) := c * δ u = u * r
  have mul {u r v s} (hu : L u r) (hv : L v s) : L (u*v) (r+s) := by
    unfold L at *
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination u * hv + v * hu
  have pow {u r} (n : ℕ) (hu : L u r) : L (u^n) (n * r) := by
    induction n with
    | zero => simp [L]
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
      exact mul ih hu
  have const {u} (hu : δ u = 0) : L u 0 := by
    unfold L
    rw [hu, mul_zero, mul_zero]
  let r := ι f * δ (ι anomaly)
  let s := ι anomaly * δ (ι f)
  have a : L (ι anomaly) r := mul_assoc _ _ _
  have b : L (ι f) s := by
    unfold L s c
    ring
  have termL (x : Quad) : L (ι (p.term f x)) (x.i * r + x.l * s) := by
    simpa [term, Quad.term] using mul (const (δ.map_intCast (p.c x)))
      (mul (mul (mul (pow x.i a) (pow x.j (const ht))) (pow x.k (const hd))) (pow x.l b))
  have e : c * δ (ι (p.eval f)) = ι (p.marked Quad.i f) * r + ι (p.marked Quad.l f) * s := by
    simp only [eval, marked, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show _ = _ from termL x, map_mul, map_mul, map_natCast, map_natCast]
    ring
  rw [h, map_zero, map_zero, mul_zero] at e
  unfold r s at e
  rw [map_neg, map_mul, map_mul]
  linear_combination -e

lemma order_sum_lowest {α : Type} {s : Finset α} {x : α} (hx : x ∈ s) (g : α → ZSer)
    {n : ℕ} (hn : order (g x) = ↑n)
    (h : ∀ y ∈ s, y ≠ x → ↑n < order (g y)) :
    order (∑ y ∈ s, g y) ≤ ↑n := by
  apply order_le
  rw [map_sum, Finset.sum_eq_single_of_mem x hx]
  · exact (order_eq_nat.mp hn).1
  · exact fun _ hy ne => coeff_of_lt_order _ (h _ hy ne)

end Pack
end OAI.NumberTheory.RankCircuits.XL.Quasi
