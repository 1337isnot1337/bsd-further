/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Rix
public import OAI.NumberTheory.RankCircuits.AdicCancellation
public import Mathlib.Algebra.Regular.Pow
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

variable {R : Type} [CommRing R] {x y z a b : R}

def box (x y : R) : Ideal R := Ideal.span {x, y}

lemma box_comm (x y : R) : box x y = box y x := by
  unfold box; rw [Set.pair_comm]

lemma box_left (x y : R) : x ∈ box x y := Ideal.subset_span (by simp)
lemma box_right (x y : R) : y ∈ box x y := Ideal.subset_span (by simp)

lemma box_le {I : Ideal R} (hx : x ∈ I) (hy : y ∈ I) : box x y ≤ I :=
  by rw [box, Ideal.span_le]; exact Set.pair_subset_iff.mpr ⟨hx,hy⟩

lemma box_of_dvd (y : R) (h : x ∣ z) : z ∈ box x y :=
  Ideal.mem_of_dvd (box x y) h (box_left x y)

lemma box_of_dvd_right (x : R) (h : y ∣ z) : z ∈ box x y :=
  box_comm y x ▸ box_of_dvd x h

lemma box_mono (h : x ∣ a) (k : y ∣ b) : box a b ≤ box x y :=
  box_le (box_of_dvd _ h) (box_of_dvd_right _ k)

lemma mem_box : z ∈ box x y ↔ ∃ a b, z = x*a + y*b := by
  simp only [box, Ideal.mem_span_pair, mul_comm _ x, mul_comm _ y, eq_comm]

lemma mul_box (a : R) (h : z ∈ box x y) : a*z ∈ box x (a*y) := by
  obtain ⟨b,c,rfl⟩ := mem_box.mp h
  exact mem_box.mpr ⟨a*b,c,by ring⟩

/-- Bi-regular pair -/
structure Bi (x y : R) : Prop where
  left : IsRegular x
  right : IsRegular y
  cancel {z : R} : x ∣ y * z → x ∣ z

@[symm] lemma Bi.symm (h : Bi x y) : Bi y x :=
  ⟨h.right, h.left, fun {z} => cancel_mod_swap h.left.left (fun _ => h.cancel) z⟩

lemma box_cancel (hc : ∀ w, x ∣ y * w → x ∣ w) :
    y * z ∈ box x (y * a) ↔ z ∈ box x a :=
  cancel_pair_iff.mp hc a z

lemma Bi.box_cancel (h : Bi x y) : y*z ∈ box x (y*a) ↔ z ∈ box x a :=
  WPrism.box_cancel (fun _ => h.cancel)

lemma bi_prime (p : Prime x) (hx : IsRegular x) (hy : IsRegular y) (h : ¬ x ∣ y) :
    Bi x y :=
  ⟨hx,hy,fun k => (p.dvd_or_dvd k).resolve_left h⟩

lemma Bi.mul (h : Bi x y) (k : Bi x z) : Bi x (y*z) :=
  ⟨h.left,h.right.mul k.right, fun e => k.cancel (h.cancel (by rwa [← mul_assoc]))⟩

lemma bi_one (hx : IsRegular x) : Bi x 1 :=
  ⟨hx,isRegular_one,fun e => by simpa using e⟩

lemma Bi.pow (h : Bi x y) (n : ℕ) : Bi x (y^n) := by
  induction n with
  | zero => rw [pow_zero]; exact bi_one h.left
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Bi.powers (h : Bi x y) (n m : ℕ) : Bi (x^n) (y^m) :=
  (h.symm.pow n).symm.pow m

variable {ι : Type} {s : Finset ι} {f : ι → R}

lemma bi_prod (hx : IsRegular x) (h : ∀ i ∈ s, Bi x (f i)) :
    Bi x (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => .mul) (bi_one hx) h

def mult (x y : R) := rix (box x y) ⊤

lemma mult_comm (x y : R) : mult x y = mult y x := by
  unfold mult; rw [box_comm]

lemma mult_one (x : R) : mult x 1 = 1 :=
  rix_of_le fun a _ => box_of_dvd_right x (one_dvd a)

/-- If L contains x and M is its preimage under multiplication by y,
then multiplication by y carries M modulo (x, z) onto L ∩ (x, y) modulo (x, yz). -/
lemma rix_box_inf (hc : ∀ w, x ∣ y * w → x ∣ w) (z : R) {L M : Ideal R} (hx : x ∈ L)
    (preimage : ∀ b, y * b ∈ L ↔ b ∈ M) :
    rix (box x (y * z)) (L ⊓ box x y) = rix (box x z) M := by
  symm
  refine rix_via (y • LinearMap.id) (fun _ _ => (box_cancel hc).symm)
    (fun a ha => ⟨(preimage a).mpr ha, box_of_dvd_right _ (dvd_mul_right y a)⟩) ?_
  rintro w ⟨hw, hxy⟩
  obtain ⟨a, b, rfl⟩ := mem_box.mp hxy
  have hb : y * b ∈ L :=
    (L.add_mem_iff_right (L.mul_mem_right a hx)).mp hw
  refine ⟨b, (preimage b).mp hb, ?_⟩
  change x * a + y * b - y * b ∈ box x (y * z)
  rw [add_sub_cancel_right]
  exact box_of_dvd _ (dvd_mul_right ..)

/-- Multiplication by y identifies R/(x, z) with (x, y)/(x, yz). -/
lemma rix_box_mul (hc : ∀ w, x ∣ y * w → x ∣ w) (z : R) :
    rix (box x (y * z)) (box x y) = mult x z := by
  simpa only [top_inf_eq, mult] using
    rix_box_inf hc z (L := ⊤) (M := ⊤) Submodule.mem_top (fun _ => Iff.rfl)

lemma mult_mul (hc : ∀ w, x ∣ y * w → x ∣ w) (z : R) :
    mult x (y * z) = mult x y * mult x z := by
  have k := box_mono (dvd_refl x) (dvd_mul_right y z)
  rw [mul_comm (mult x y), ← rix_box_mul hc z]
  exact (rix_mul k le_top).symm

lemma Bi.rix_box_inf (h : Bi x y) (z : R) {L M : Ideal R} (hx : x ∈ L)
    (preimage : ∀ b, y * b ∈ L ↔ b ∈ M) :
    rix (box x (y * z)) (L ⊓ box x y) = rix (box x z) M :=
  WPrism.rix_box_inf (fun _ => h.cancel) z hx preimage

lemma Bi.rix_box_mul (h : Bi x y) (z : R) :
    rix (box x (y * z)) (box x y) = mult x z :=
  WPrism.rix_box_mul (fun _ => h.cancel) z

lemma Bi.mult_mul (h : Bi x y) (z : R) :
    mult x (y * z) = mult x y * mult x z :=
  WPrism.mult_mul (fun _ => h.cancel) z

lemma Bi.mult_pow (h : Bi x y) (n : ℕ) : mult x (y^n) = mult x y ^ n := by
  induction n with
  | zero => simp [mult_one]
  | succ n ih => rw [pow_succ', h.mult_mul, ih, pow_succ']

lemma Bi.mult_powers (h : Bi x y) (n m : ℕ) :
    mult (x^n) (y^m) = mult x y ^ (n*m) := by
  rw [(h.symm.pow n).symm.mult_pow, mult_comm, h.symm.mult_pow, mult_comm, pow_mul]

lemma mult_prod (h : ∀ i ∈ s, Bi x (f i)) :
    mult x (∏ i ∈ s, f i) = ∏ i ∈ s, mult x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mult_one]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi, h.1.mult_mul, ih h.2]

end OAI.NumberTheory.RankCircuits.WPrism
