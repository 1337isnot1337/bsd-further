/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Trop.LinearCert

/-!
Farkas certificates for magnitude comparisons. After taking valuations,
each literal is a weak or strict linear inequality *modulo its scale*.
To certify inconsistency, we work modulo a judiciously chosen maximum scale →
get extra scale bounds by positive combinations → include more weak rows →
contradict every possibility for the scale attaining the maximum. Linearity
of these steps suffices for small certificates. Packed vectors encode the
multiplicative identities.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tropic.Mag

open OAI.NumberTheory.RankCircuits.Growth

variable (k : Kit)

/-- g is a scale modulo G. -/
def Mark (G g : k.K) : Prop := scale g ≼ₐ[G] 1

def join (g h : k.K) : k.K := if scale g ≤ scale h then h else g

theorem rootMark (G : k.K) : Mark k G G := Grow.scale_self _

theorem twoMark (G : k.K) : Mark k G 2 := (Grow.scale_self 2).weaken

private theorem viaLe {G g h : k.K} (m : Mark k G h) (l : scale g ≤ scale h) :
    Mark k G g :=
  (Grow.of_abs_le (by simpa only [abs_of_pos (scale_pos (K := k.K) _)] using l)).trans m

theorem leftMark (G g h : k.K) (m : Mark k G (join k g h)) : Mark k G g := by
  apply viaLe k m
  unfold join; split
  · assumption
  · exact le_rfl

theorem rightMark (G g h : k.K) (m : Mark k G (join k g h)) : Mark k G h := by
  apply viaLe k m
  unfold join; split
  · exact le_rfl
  · exact le_of_not_ge ‹_›

/-- g cannot be the maximal contender G. -/
def Out (G g : k.K) : Prop := g ≠ G

theorem joinOut (G g h : k.K) (l : Out k G g) (r : Out k G h) : Out k G (join k g h) := by
  unfold join; split <;> assumption

theorem finish (G : k.K) (p : Out k G G) : False := p rfl

variable (b : Basis k)

-- Exact monomial equalities. A factor can itself be a decoded product.
theorem ofMul (x : k.K) (c : Pack) (hx : Val k b c x)
    (y : k.K) (d : Pack) (hy : Val k b d y)
    (z : k.K) (e : Pack) (hz : Val k b e z) (h : x*y = z) (nz : z ≠ 0) :
    Val k b ((c.plus d).plus e.swap) 1 := by
  subst z
  simpa only [mul_inv_cancel₀ nz] using (hx.mul hy).mul hz.inv

theorem ofInv (x : k.K) (c : Pack) (hx : Val k b c x)
    (y : k.K) (d : Pack) (hy : Val k b d y) (h : x⁻¹ = y) (nz : x ≠ 0) :
    Val k b (c.plus d) 1 := by
  subst y
  simpa only [mul_inv_cancel₀ nz] using hx.mul hy

theorem ofPow (x : k.K) (c : Pack) (hx : Val k b c x)
    (y : k.K) (d : Pack) (hy : Val k b d y) (n : Nat) (h : x^n = y) (nz : x ≠ 0) :
    Val k b ((c.times n).plus d.swap) 1 := by
  subst y
  simpa only [mul_inv_cancel₀ (pow_ne_zero n nz)] using (hx.pow n).mul hy.inv

theorem negUnit (c : Pack) (h : Val k b c 1) : Val k b c.swap 1 := by
  simpa only [inv_one] using Decode.inv h

variable (G : k.K)

/-- Lower bounded valuation mod G (logs, sign convention large positive). -/
def LB (c : Pack) : Prop := ∃ x : k.K, Val k b c x ∧ 1 ≼ₐ[G] x

theorem ofUnit (c : Pack) (h : Val k b c 1) : LB k b G c :=
  ⟨_,h,.rfl⟩

theorem zero : LB k b G Pack.zero := ofUnit k b G _ (.nil _)

theorem plus (c : Pack) (p : LB k b G c) (d : Pack) (q : LB k b G d) :
    LB k b G (c.plus d) := by
  obtain ⟨x,hx,h⟩ := p; obtain ⟨y,hy,g⟩ := q
  exact ⟨_,hx.mul hy,by simpa using h.mul g⟩

theorem times (c : Pack) (p : LB k b G c) (n : Nat) : LB k b G (c.times n) := by
  obtain ⟨x,hx,h⟩ := p
  exact ⟨_,hx.pow n,by simpa using h.pow n⟩

theorem scaleLB (g : k.K) (c : Pack) (hc : Val k b c (scale g)) : LB k b G c := by
  refine ⟨_, hc, .of_abs_le ?_⟩
  rw [abs_one, abs_of_pos (scale_pos _)]
  exact one_le_two.trans (two_le_scale g)

theorem marked (g : k.K) (c : Pack) (hc : Val k b c (scale g)) (m : Mark k G g) :
    LB k b G c.swap := by
  have nz := (scale_pos g).ne'
  refine ⟨_, hc.inv, ?_⟩
  simpa [mul_inv_cancel₀ nz] using Grow.mul m (Grow.refl (scale g)⁻¹)

private theorem ofGrow {x y : k.K} {c d : Pack} (hx : Val k b c x)
    (hy : Val k b d y) (h : x ≼ₐ[G] y) (nz : x ≠ 0) : LB k b G (d.plus c.swap) :=
  ⟨_, hy.mul hx.inv,
    by simpa [mul_inv_cancel₀ nz] using h.mul (Grow.refl x⁻¹)⟩

theorem weak (g : k.K) (x : k.K) (c : Pack) (hx : Val k b c x)
    (y : k.K) (d : Pack) (hy : Val k b d y) (h : Cmp k g x y) (nz : x ≠ 0)
    (m : Mark k G g) : LB k b G (d.plus c.swap) :=
  ofGrow k b G hx hy (Grow.mono_scale h m) nz

theorem strong (g : k.K) (x : k.K) (c : Pack) (hx : Val k b c x)
    (y : k.K) (d : Pack) (hy : Val k b d y) (h : ¬ Cmp k g y x) (nz : x ≠ 0) :
    LB k b G (d.plus c.swap) :=
  ofGrow k b G hx hy (.of_abs_le (Much.abs_lt h).le) nz

-- If the product balances, x is bounded above. For nonzero x the lower
-- bound on y makes x * y a unit, so balance gives x * y = 1.
private theorem upper {c d : Pack} {x : k.K} (hx : Val k b c x)
    (l : LB k b G d) (check : Checked k b (c.plus d)) : x ≼ₐ[G] 1 := by
  by_cases nz : x = 0
  · subst x
    exact Grow.zero _
  obtain ⟨y, hy, h⟩ := l
  have unit : IsUnit (x * y) := isUnit_iff_ne_zero.mpr (mul_ne_zero nz (h.nonzero one_ne_zero))
  have balance := (hx.mul hy).eq_one check unit
  simpa only [mul_one, balance] using (Grow.refl x).mul h

theorem forceMark (g : k.K) (c : Pack) (hc : Val k b c (scale g))
    (d : Pack) (l : LB k b G d) (check : Checked k b (c.plus d)) : Mark k G g :=
  upper k b G hc l check

theorem forceOut (g : k.K) (x : k.K) (c : Pack) (hx : Val k b c x)
    (y : k.K) (d : Pack) (hy : Val k b d y) (h : ¬ Cmp k g y x) (nz : x ≠ 0)
    (e : Pack) (l : LB k b G e) (check : Checked k b ((d.plus c.swap).plus e)) :
    Out k G g := by
  intro he; subst g
  apply h
  have v := hy.mul hx.inv
  unfold Cmp
  simpa [mul_assoc, inv_mul_cancel₀ nz] using (upper k b G v l check).mul (Grow.refl x)

end OAI.NumberTheory.RankCircuits.Tropic.Mag
