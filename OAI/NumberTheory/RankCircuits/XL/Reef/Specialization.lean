/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Transport
public import OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

namespace Lagoon

variable {F k : Type*} [Field F] [Field k] {v : Lagoon F k}

open WeierstrassCurve
variable {E : WeierstrassCurve F} {D : WeierstrassCurve k}

open Pt
variable {P Q : Pt E} {P' Q' : Pt D}

/-- Kernel (infinity together with points reducing to infinity). -/
def Disk (v : Lagoon F k) (P : Pt E) : Prop := P ≠ 0 → ¬v.Bdd P.x

/-- Affine reduction; residue may be singular. -/
structure Wet (v : Lagoon F k) (P : Pt E) (a b : k) : Prop where
  ne : P ≠ 0
  x : v.Res P.x a
  y : v.Res P.y b

/-- Reduction to a smooth point. -/
def Spec (v : Lagoon F k) (P : Pt E) (P' : Pt D) : Prop :=
  (P' = 0 ∧ v.Disk P) ∨ (P' ≠ 0 ∧ v.Wet P P'.x P'.y)

lemma disk_zero (v : Lagoon F k) : v.Disk (0 : Pt E) := by simp [Disk]
lemma disk_neg : v.Disk (-P) ↔ v.Disk P := by simp [Disk]
lemma Disk.neg (h : v.Disk P) : v.Disk (-P) := disk_neg.mpr h

lemma not_disk : ¬v.Disk P ↔ P ≠ 0 ∧ v.Bdd P.x := by simp [Disk]

lemma Wet.not_disk {a b} (h : v.Wet P a b) : ¬v.Disk P := fun hd => hd h.ne h.x.bdd

lemma spec_zero_iff : v.Spec P (0 : Pt D) ↔ v.Disk P := by simp [Spec]

lemma spec_zero (v : Lagoon F k) : v.Spec (0 : Pt E) (0 : Pt D) :=
  spec_zero_iff.mpr v.disk_zero

lemma Spec.wet (h : v.Spec P P') (hp : P' ≠ 0) : v.Wet P P'.x P'.y :=
  (h.resolve_left fun hz => hp hz.1).2

lemma Spec.unique (h : v.Spec P P') (h' : v.Spec P Q') : P' = Q' := by
  rcases h with ⟨rfl,hd⟩ | ⟨hp,hp'⟩ <;> rcases h' with ⟨rfl,hd⟩ | ⟨hq,hq'⟩
  · rfl
  · exact (hq'.not_disk hd).elim
  · exact (hp'.not_disk hd).elim
  · exact eq_of_xy hp hq (hp'.x.unique hq'.x) (hp'.y.unique hq'.y)

lemma Spec.zero_iff (h : v.Spec P P') : P' = 0 ↔ v.Disk P :=
  ⟨fun he => spec_zero_iff.mp (he ▸ h), fun hd => h.unique (spec_zero_iff.mpr hd)⟩

namespace Coast
variable (c : v.Coast E D)
include c

lemma y_bdd (hp : v.Bdd P.x) : v.Bdd P.y := by
  by_cases hz : P = 0
  · rw [hz,y_zero]; exact v.bdd_zero
  refine v.quadratic ((c.a₁.bdd.mul hp).add c.a₃.bdd)
    ((((hp.pow 3).add (c.a₂.bdd.mul (hp.pow 2))).add (c.a₄.bdd.mul hp)).add c.a₆.bdd) ?_
  linear_combination eqn hz

lemma exists_wet (h : ¬v.Disk P) : ∃ a b, v.Wet P a b := by
  obtain ⟨hp,hx⟩ := not_disk.mp h
  obtain ⟨b,hy⟩ := c.y_bdd hx
  obtain ⟨a,hx⟩ := hx
  exact ⟨a,b,hp,hx,hy⟩

lemma equation_wet {a b} (h : v.Wet P a b) : D.toAffine.Equation a b :=
  c.equation (ns h.ne).1 h.x h.y

lemma exists_spec [D.IsElliptic] (P : Pt E) : ∃ P' : Pt D, v.Spec P P' := by
  by_cases hd : v.Disk P
  · exact ⟨_,spec_zero_iff.mpr hd⟩
  obtain ⟨a,b,h⟩ := c.exists_wet hd
  have hns := Affine.equation_iff_nonsingular.mp (c.equation_wet h)
  exact ⟨ofNS hns,.inr ⟨ofNS_ne hns,h⟩⟩

lemma spec_neg (h : v.Spec P P') : v.Spec (-P) (-P') := by
  rcases h with ⟨rfl,h⟩ | ⟨hp,h⟩
  · rw [neg_zero]; exact spec_zero_iff.mpr h.neg
  · refine .inr ⟨neg_ne_zero.mpr hp, neg_ne_zero.mpr h.ne, by simpa using h.x, ?_⟩
    rw [y_neg h.ne, y_neg hp]
    exact (h.y.neg.sub (c.a₁.mul h.x)).sub c.a₃

lemma slope_bdd {m} (h : Chord P Q m) (hp : v.Bdd P.x) (hq : v.Bdd Q.x)
    (ha : v.Bdd (P+Q).x) : v.Bdd m :=
  v.quadratic c.a₁.bdd (((c.a₂.bdd.add hp).add hq).add ha) (by rw [h.x_add]; ring)

lemma dx_bdd (hx : v.Bdd P.x) : v.Bdd P.dx :=
  ((((v.bdd_ofNat 3).mul (hx.pow 2)).add (((v.bdd_ofNat 2).mul c.a₂.bdd).mul hx)).add
    c.a₄.bdd).sub (c.a₁.bdd.mul (c.y_bdd hx))

lemma dy_bdd (hx : v.Bdd P.x) : v.Bdd P.dy :=
  (((v.bdd_ofNat 2).mul (c.y_bdd hx)).add (c.a₁.bdd.mul hx)).add c.a₃.bdd

/-- Adding a disk point preserves the affine reduction, even at a singular residue. -/
lemma wet_add_disk {a b} (hp : v.Wet P a b) (hq : v.Disk Q) : v.Wet (P + Q) a b := by
  by_cases hz : Q = 0
  · rwa [hz, add_zero]
  have ha : P + Q ≠ 0 := fun he => hp.not_disk ((add_eq_zero_iff_eq_neg.mp he).symm ▸ hq.neg)
  obtain ⟨m, h⟩ := exists_chord hp.ne hz ha

  -- Normalize the slope m by t = 1/(P.x-Q.x).
  let t := (P.x - Q.x)⁻¹
  have hx := hp.x.bdd
  have hr : ¬v.Bdd (P.x - Q.x) :=
    fun hb => hq hz (by simpa using hx.sub hb)
  have ht : v.Res t 0 := v.huge_inv hr
  have tr : t * (P.x - Q.x) = 1 := inv_mul_cancel₀ (v.huge_ne hr)
  have hdx := c.dx_bdd hx
  have hdy := c.dy_bdd hx
  have ez : (P + Q).x = P.x - P.dx * t + (m * t) * P.dy := by
    linear_combination -t * h.derivative + (P.x - (P + Q).x) * tr

  -- Equating the two formulas for the sum's x-coordinate gives a
  -- monic quadratic in m * t that reduces to u² = 0.
  have hm : v.Res (m * t) 0 := by
    have hlin : v.Res ((E.a₁ - P.dy * t) * t) 0 :=
      (c.a₁.bdd.sub (hdy.mul ht.bdd)).mul_small ht
    have hrhs : v.Res (((E.a₂ + 3 * P.x - P.dx * t) * t - 1) * t) 0 := by
      have hb := (c.a₂.bdd.add ((v.bdd_ofNat 3).mul hx)).sub (hdx.mul ht.bdd)
      exact ((hb.mul ht.bdd).sub v.bdd_one).mul_small ht
    apply v.small_quadratic hlin hrhs
    linear_combination t ^ 2 * (ez - h.x_add) - t * tr
  have hsum : v.Res (P + Q).x a := by
    rw [ez]
    simpa using (hp.x.sub (hdx.mul_small ht)).add (hm.small_mul hdy)
  refine ⟨ha, hsum, ?_⟩

  -- Eliminate m² from the y-coordinate using the chord's x-coordinate formula.
  have ey : (P + Q).y = P.y + P.dx * (m * t + E.a₁ * t) -
      ((P + Q).x + E.a₂ + 2 * P.x) * t * P.dy := by
    have dy_eq : P.dy = 2 * P.y + E.a₁ * P.x + E.a₃ := rfl
    linear_combination h.y_add - (m + E.a₁) * ez + P.dy * (t * h.x_add + tr) + dy_eq
  rw [ey]
  have hs := (hsum.bdd.add c.a₂.bdd).add ((v.bdd_ofNat 2).mul hx)
  have hu : v.Res (m * t + E.a₁ * t) 0 := by
    simpa using hm.add (c.a₁.bdd.mul_small ht)
  simpa using (hp.y.add (hdx.mul_small hu)).sub ((hs.mul_small ht).small_mul hdy)

/-- Points differing by a disk point have the same affine reduction
whenever the first has one. -/
lemma wet_close {a b} (hp : v.Wet P a b) (hd : v.Disk (P - Q)) : v.Wet Q a b := by
  simpa only [neg_sub, add_sub_cancel] using c.wet_add_disk hp hd.neg

lemma away_add (hp : ¬v.Disk P) (hq : v.Disk Q) : ¬v.Disk (P+Q) := by
  obtain ⟨_, _, h⟩ := c.exists_wet hp
  exact (c.wet_add_disk h hq).not_disk

lemma disk_add (hp : v.Disk P) (hq : v.Disk Q) : v.Disk (P+Q) := by
  by_contra ha
  apply c.away_add ha hq.neg
  simpa using hp

lemma slope_res {m m'} (hp : P' ≠ 0) (hq : Q' ≠ 0)
    (hP : v.Wet P P'.x P'.y) (hQ : v.Wet Q Q'.x Q'.y)
    (h : Chord P Q m) (hm : v.Res m m') : Chord P' Q' m' := by
  refine ⟨hp, hq, v.transfer h.through ?_ ?_, v.transfer h.cross ?_ ?_⟩
  all_goals
    apply_rules [Res.mul, Res.add, Res.sub, Res.pow, hP.x, hP.y, hQ.x, hQ.y,
      c.a₁, c.a₂, c.a₃, c.a₄]

lemma spec_add (hp : v.Spec P P') (hq : v.Spec Q Q') : v.Spec (P+Q) (P'+Q') := by
  rcases hp with ⟨rfl,hP⟩ | ⟨hp,hP⟩ <;> rcases hq with ⟨rfl,hQ⟩ | ⟨hq,hQ⟩
  · rw [zero_add]; exact spec_zero_iff.mpr (c.disk_add hP hQ)
  · rw [zero_add, add_comm]; exact .inr ⟨hq,c.wet_add_disk hQ hP⟩
  · rw [add_zero]; exact .inr ⟨hp,c.wet_add_disk hP hQ⟩
  · by_cases hd : v.Disk (P+Q)
    · refine .inl ⟨add_eq_zero_iff_eq_neg.mpr ?_,hd⟩
      have h : v.Spec (-Q) P' :=
        .inr ⟨hp,c.wet_close hP (by simpa using hd)⟩
      exact h.unique (c.spec_neg (.inr ⟨hq,hQ⟩))
    · obtain ⟨ha,hb⟩ := not_disk.mp hd
      obtain ⟨m,h⟩ := exists_chord hP.ne hQ.ne ha
      obtain ⟨m',hm⟩ := c.slope_bdd h hP.x.bdd hQ.x.bdd hb
      have h' := c.slope_res hp hq hP hQ h hm
      have hx : v.Res (P + Q).x (P' + Q').x := by
        rw [h.x_add, h'.x_add]
        apply_rules [Res.sub, Res.add, Res.pow, Res.mul, hP.x, hQ.x, c.a₁, c.a₂]
      refine .inr ⟨h'.ne, ha, hx, ?_⟩
      rw [h.y_add, h'.y_add]
      apply_rules [Res.sub, Res.neg, Res.add, Res.mul, hP.x, hP.y, c.a₁, c.a₃]

lemma spec_sub (hp : v.Spec P P') (hq : v.Spec Q Q') : v.Spec (P-Q) (P'-Q') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact c.spec_add hp (c.spec_neg hq)

lemma spec_nsmul (hp : v.Spec P P') (n : ℕ) : v.Spec (n • P) (n • P') := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact v.spec_zero
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact c.spec_add ih hp

def shore : AddSubgroup (Pt E) where
  carrier := {P | ∃ P' : Pt D, v.Spec P P'}
  zero_mem' := ⟨_,v.spec_zero⟩
  add_mem' := by rintro _ _ ⟨_,hp⟩ ⟨_,hq⟩; exact ⟨_,c.spec_add hp hq⟩
  neg_mem' := by rintro _ ⟨_,hp⟩; exact ⟨_,c.spec_neg hp⟩

variable [D.IsElliptic]

/-- Good reduction homomorphism. -/
def reduce : Pt E →+ Pt D where
  toFun P := (c.exists_spec P).choose
  map_zero' := (c.exists_spec 0).choose_spec.unique v.spec_zero
  map_add' P Q := (c.exists_spec _).choose_spec.unique
    (c.spec_add (c.exists_spec P).choose_spec (c.exists_spec Q).choose_spec)

lemma spec_reduce (P : Pt E) : v.Spec P (c.reduce P) := (c.exists_spec P).choose_spec

end Coast

lemma Spec.map (h : v.Spec P P')
    {L k' : Type*} [Field L] [Field k'] {B : WeierstrassCurve L} {B' : WeierstrassCurve k'}
    {w : Lagoon L k'}
    (f : F →+* L) (hf : E.map f = B) (g : k →+* k') (hg : D.map g = B')
    (hw : ∀ {x a}, v.Res x a → w.Res (f x) (g a)) :
    w.Spec (Pt.map f hf P) (Pt.map g hg P') := by
  rcases h with ⟨rfl,hp⟩ | ⟨hp,h⟩
  · rw [map_zero, spec_zero_iff]
    intro h
    have hh := hp ((Pt.map_eq_zero ..).not.mp h)
    have hi := hw (v.huge_inv hh)
    rw [map_zero] at hi
    rw [x_map]
    intro hx
    have e := hx.mul_small hi
    rw [← map_mul, mul_inv_cancel₀ (v.huge_ne hh), map_one] at e
    exact one_ne_zero (w.one.unique e)
  · refine .inr ⟨Pt.map_ne_zero _ _ hp,Pt.map_ne_zero _ _ h.ne,?_,?_⟩
    · rw [x_map, x_map]; exact hw h.x
    · rw [y_map, y_map]; exact hw h.y

end Lagoon
end OAI.NumberTheory.RankCircuits.XL.Reef
