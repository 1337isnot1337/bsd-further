/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.Midpoint

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Block
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Maximum principle and model equality

A separately midpoint convex function bounded above on an intervals
product attains an upper bound at corners (`Cube.maximum`). Apply on
the diagonal cube, then two rounds of propagation; `FullProfile.k_eq`
gives the vanishing of the score K−model.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

/--
Both blocks varying over the same rectangular box with endpoints in
a subfield.
-/
structure Cube (S : Subfield ℝ) where
  lo : Block
  hi : Block
  lo_in : lo.In S
  hi_in : hi.In S
  le : lo ≤ hi

namespace Cube

variable {S : Subfield ℝ} (c : Cube S)

structure Has (u : Duo) : Prop where
  mem : u.In S
  lo (b) : c.lo ≤ u b
  hi (b) : u b ≤ c.hi

abbrev Ends := Bool → Fin 3 → Bool

def corner (e : Ends) : Duo := fun b i => cond (e b i) (c.hi i) (c.lo i)

private theorem of_coords {u : Duo}
    (h : ∀ b i, u b i ∈ S ∧ c.lo i ≤ u b i ∧ u b i ≤ c.hi i) : c.Has u :=
  ⟨fun b i => (h b i).1, fun b i => (h b i).2.1, fun b i => (h b i).2.2⟩

theorem has_corner (e : Ends) : c.Has (c.corner e) := by
  refine c.of_coords fun b i => ?_
  unfold corner
  cases e b i
  · exact ⟨c.lo_in i, le_rfl, c.le i⟩
  · exact ⟨c.hi_in i, c.le i, le_rfl⟩

/-- Coordinates outside `I` are pinned to one of the endpoints. -/
def Pins (u : Duo) (I : Finset (Bool × Fin 3)) : Prop :=
  ∀ b i, (b, i) ∉ I → u b i = c.lo i ∨ u b i = c.hi i

def Mid (f : Duo → ℝ) : Prop :=
  ∀ u v,
    Duo.Cost S v → c.Has u → c.Has (u + v) → c.Has (u + v + v) → 2 * f (u + v) ≤ f u + f (u + v + v)

variable {c} {u : Duo}

variable {f : Duo → ℝ} {k : ℝ}

/-- Pin one coordinate at a time by reflecting the nearer endpoint through it. -/
theorem maximum
    (mid : c.Mid f) (bounded : ∃ M, ∀ u, c.Has u → f u ≤ M) (corners : ∀ e, f (c.corner e) ≤ k)
    (hu : c.Has u) : f u ≤ k := by
  obtain ⟨M, hM⟩ := bounded
  suffices ∀ I, c.Pins u I → f u ≤ k from
    this Finset.univ (fun _ _ h => (h (Finset.mem_univ _)).elim)
  intro I
  induction I using Finset.induction_on generalizing u with
  | empty =>
    intro h
    have ends (b i) : ∃ p : Bool, u b i = cond p (c.hi i) (c.lo i) :=
      (h b i (Finset.notMem_empty _)).elim (fun l => ⟨false, l⟩) (fun r => ⟨true, r⟩)
    choose e he using ends
    rw [show u = c.corner e from funext fun b => funext (he b)]
    exact corners e
  | @insert p I _ ih =>
    obtain ⟨b, i⟩ := p
    intro pin
    let V (t : ℝ) : Duo := fun a j => if (a, j) = (b, i) then t else u a j
    let R (t : ℝ) := t ∈ S ∧ c.lo i ≤ t ∧ t ≤ c.hi i
    have inside {t} (ht : R t) : c.Has (V t) := by
      refine c.of_coords fun a j => ?_
      unfold V
      split
      · next eq => obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq; exact ht
      · exact ⟨hu.mem a j, hu.lo a j, hu.hi a j⟩
    have endpt {t} (ht : R t) (e : t = c.lo i ∨ t = c.hi i) : f (V t) ≤ k := by
      refine ih (inside ht) fun a j h => ?_
      unfold V
      split
      · next eq => obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq; exact e
      · next ne => exact pin a j (by simp [ne, h])
    have add (s t : ℝ) : V s + Duo.cost b (.axis i) t = V (s + t) := by
      funext a j
      by_cases h : a = b
      · by_cases g : j = i <;> simp [h, g, V, Duo.cost, Ray.vec]
      · simp [h, V, Duo.cost]
    have start : V (u b i) = u := by funext a j; simp [V]; grind
    rw [← start]
    refine le_of_double (P := R) (f := fun t => f (V t)) (fun _ h => hM _ (inside h))
      ?_ ⟨hu.mem b i, hu.lo b i, hu.hi b i⟩
    rintro t ⟨ht, l, r⟩
    let a := min (t - c.lo i) (c.hi i - t)
    have ha : a ∈ S := min_rec' (· ∈ S) (S.sub_mem ht (c.lo_in i)) (S.sub_mem (c.hi_in i) ht)
    have nn : 0 ≤ a := le_min (sub_nonneg.mpr l) (sub_nonneg.mpr r)
    have L : a ≤ t - c.lo i := min_le_left ..
    have H : a ≤ c.hi i - t := min_le_right ..
    have x : R (t - a) := ⟨S.sub_mem ht ha, by linarith, by linarith⟩
    have y : R (t + a) := ⟨S.add_mem ht ha, by linarith, by linarith⟩
    have h := mid _ _ (.step b (.axis i) ha nn) (inside x)
    rw [add, sub_add_cancel, add] at h
    have e := h (inside ⟨ht, l, r⟩) (inside y)
    rcases le_total (t - c.lo i) (c.hi i - t) with g | g
    · exact ⟨_, y, e.trans (by linarith only [endpt x (.inl (by simp [a, min_eq_left g]))])⟩
    · exact ⟨_, x, e.trans (add_le_add le_rfl (endpt y (.inr (by simp [a, min_eq_right g]))))⟩


theorem Mid.sub
    (mid : c.Mid f) {g : Duo → ℝ} (aff : ∀ u d, Duo.Cost S d → g u + g (u + d + d) = 2 * g (u + d))
    : c.Mid (fun u => f u - g u) := by
  intro u v cost a b e
  linarith only [aff u _ cost, mid u v cost a b e]

end Cube

/-! ## Diagonal cube -/

namespace Duo

variable (u : Duo)

theorem cap_A : u.cap .A = (u false).a := mul_one _
theorem cap_B : u.cap .B = (u false).b := mul_one _
theorem cap_C : u.cap .C = (u true).a := one_mul _
theorem cap_H : u.cap .H = (u true).b := one_mul _
theorem cap_X : u.cap .X = (u false).b * (u true).b := rfl
theorem cap_Y : u.cap .Y = (u false).det * (u true).a := rfl
theorem cap_Z : u.cap .Z = (u false).a * (u true).det := rfl
theorem cap_D : u.cap .D = (u false).det * (u true).det := rfl

end Duo

namespace FullProfile

def diag (S : Subfield ℝ) : Cube S where
  lo := 0
  hi := ![1, 1, 0]
  lo_in _ := S.zero_mem
  hi_in i := by fin_cases i <;> simp
  le i := by fin_cases i <;> simp

variable {S : Subfield ℝ} {u : Duo}

theorem diag_has (hu : u.Box S) (d : u.Diagonal) : (diag S).Has u := by
  refine (diag S).of_coords fun b i => ⟨hu.1 b i, ?_⟩
  fin_cases i
  · simpa [diag, (u b).coord₀, d b] using And.intro (hu.2 b).a (hu.2 b).le_a
  · simpa [diag, (u b).coord₁, d b] using And.intro (hu.2 b).b (hu.2 b).le_b
  · exact ⟨(d b).ge, (d b).le⟩

theorem diag_flat (hu : (diag S).Has u) : u.Diagonal := fun b => le_antisymm (hu.hi b 2) (hu.lo b 2)

theorem diag_box (hu : (diag S).Has u) : u.Box S := by
  refine ⟨hu.mem, fun b => ?_⟩
  have x := diag_flat hu b
  have a : 0 ≤ (u b).a ∧ (u b).a ≤ 1 := by
    simpa [diag, (u b).coord₀, x] using And.intro (hu.lo b 0) (hu.hi b 0)
  have q : 0 ≤ (u b).b ∧ (u b).b ≤ 1 := by
    simpa [diag, (u b).coord₁, x] using And.intro (hu.lo b 1) (hu.hi b 1)
  refine ⟨⟨a.1, q.1, ?_⟩, by simpa [x] using a.2, by simpa [x] using q.2⟩
  simpa [Block.det, x] using mul_nonneg a.1 q.1

private def bit (e : Bool) : ℝ := cond e 1 0

private theorem bit_upper (a b c d : Bool)
    : 2 * min (min (bit b * bit d) (bit a * bit b * bit c)) (bit a * (bit c * bit d)) +
        min (bit b + bit d)
          (min (min (bit a + bit b) (bit a + bit d)) (min (bit c + bit b) (bit c + bit d)))
      ≤ (bit a * bit b) * (bit c * bit d) +
        (bit b * bit d + bit a * bit b * bit c + bit a * (bit c * bit d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bit]

variable {v : Duo → Values} (h : FullProfile S v)
include h

theorem corners (e : Cube.Ends)
    : let r := (diag S).corner e
      2 * (v r).t + (v r).k ≤ r.cap .D + (r.cap .X + r.cap .Y + r.cap .Z) := by
  intro r
  have hr : (diag S).Has r := (diag S).has_corner e
  have x (b) : r b 2 = 0 := diag_flat hr b
  have g := h.good (diag_box hr)
  refine (add_le_add (mul_le_mul_of_nonneg_left g.upper_t (by norm_num : (0 : ℝ) ≤ 2))
    g.upper_k).trans ?_
  simp only [h.cap (diag_box hr), Duo.cap_X, Duo.cap_Y, Duo.cap_Z, Duo.cap_D,
    Duo.cap_A, Duo.cap_B, Duo.cap_C, Duo.cap_H, Block.det, Block.a, Block.b, Block.x, x,
    add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
  exact bit_upper (e false 0) (e false 1) (e true 0) (e true 1)

/-- The two lower bounds have nonnegative errors, so it suffices to bound their sum. -/
theorem diag_exact (hu : (diag S).Has u) : (v u).ExactT ∧ (v u).ExactK := by
  let err (r : Duo) :=
    2 * (v r).t + (v r).k - (r.cap .D + (r.cap .X + r.cap .Y + r.cap .Z))
  have bound : err u ≤ 0 := by
    refine Cube.maximum (f := err) ?_ ?_ (fun e => sub_nonpos.mpr (h.corners e)) hu
    · intro r d c a b e
      have step := h.step c (diag_box a) (diag_box b) (diag_box e)
      dsimp only [err]
      linarith only [step.mid_t, step.mid_k, c.cap r .D, c.cap r .X, c.cap r .Y, c.cap r .Z]
    · refine ⟨4, fun r a => ?_⟩
      have b := diag_box a
      have t := (h.good b).upper_t.trans (min_le_right ..)
      have k := (h.good b).upper_k.trans (min_le_left ..)
      rw [h.cap b] at t k
      dsimp only [err]
      linarith only [t, k, b.cap_le .Z, b.cap_le .B, b.cap_le .H, b.nonneg .D,
        b.nonneg .X, b.nonneg .Y, b.nonneg .Z]
  have b := diag_box hu
  have t := (h.good b).lower_t
  have k := (h.good b).lower_k
  rw [h.cap b] at t k
  simp only [Values.ExactT, Values.ExactK, h.cap b]
  unfold err at bound
  constructor <;> linarith only [t, k, bound]

/-! ## Propagation -/

theorem t_eq (hu : u.In S) {m : ℝ} (hm : 1 < m) (hs : u.Small m) :
    (v u).t = u.cap .D := by
  rw [← h.cap (hs.box hu hm.le)]
  symm
  refine Duo.propagate le_rfl hm
    (P := fun u => (v u).ExactT)
    (fun _ b d => (h.diag_exact (diag_has b d)).1) ?_ hu hs
  intro r d c a x y z
  have b := a.add c.mem
  exact (h.step c ⟨a, x⟩ ⟨b, y⟩ ⟨b.add c.mem, z⟩).down_t

theorem k_eq (hu : u.In S) {m : ℝ} (hm : 1 < m) (hs : u.Small m) : (v u).k = u.model := by
  obtain ⟨n, hn, nm⟩ := exists_between hm
  have a : (v u).ExactK := by
    refine Duo.propagate hn.le nm (P := fun u => (v u).ExactK)
      (fun _ b d => (h.diag_exact (diag_has b d)).2) ?_ hu hs
    intro r d c a x y z mid
    have b := a.add c.mem
    have f := b.add c.mem
    apply (h.step c (x.box a hn.le) (y.box b hn.le) (z.box f hn.le)).down_k mid
    rw [h.t_eq a hn x, h.t_eq f hn z, h.t_eq b hn y, c.cap]
  rw [Values.ExactK, h.cap (hs.box hu hm.le)] at a
  unfold Duo.model
  linarith only [a, h.t_eq hu hm hs]

end FullProfile

end OAI.NumberTheory.BSD.RADCOM.C05.Four
