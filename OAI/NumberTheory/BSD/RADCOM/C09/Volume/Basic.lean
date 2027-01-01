/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Sky
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Width

/-!
# Basic effective volume estimates
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Topology Classical

variable {ι κ : Type} {G : QGroup} {a : ℕ}

namespace Edges

variable (B : Edges ι Packet) (G : QGroup)

@[simp] lemma profile_apply (i j : ι) : B.profile G i j = (B i j).profile G := rfl

lemma profile_lsc : (B.profile G).Lsc := fun i j => Packet.lsc_profile _ (B i j)

@[simp] lemma profile_zero : (0 : Edges ι Packet).profile G = 0 := by
  apply ext; simp

@[simp] lemma profile_add (C : Edges ι Packet) :
    (B+C).profile G = B.profile G + C.profile G := by
  apply ext; simp

@[simp] lemma profile_erase (i : ι) :
    (B.erase i).profile G = (B.profile G).erase i := rfl

@[simp] lemma profile_submatrix (f : κ → ι) :
    (B.submatrix f).profile G = (B.profile G).submatrix f := rfl

@[simp] lemma profile_single (i j : ι) (p : Packet) :
    (single i j p).profile G = single i j (p.profile G) := by
  apply ext; intro a b
  simp only [profile_apply, single_apply]
  split_ifs <;> simp

@[simp] lemma profile_block_zero (C : Edges κ Packet) :
    (B.block C 0).profile G = (B.profile G).block (C.profile G) 0 := by
  apply ext; rintro (_|_) (_|_) <;> simp

@[simp] lemma profile_aug (p : ι → Packet) :
    (B.aug p).profile G = (B.profile G).aug (fun i => (p i).profile G) := by
  apply ext; rintro (_|_) (_|_) <;> simp

@[simp] lemma rescale_apply (r : ι → ℝ) (i j : ι) :
    B.rescale r i j = (B i j).biscale (r i) (r j) := rfl

@[simp] lemma rescale_zero (r : ι → ℝ) : (0 : Edges ι Packet).rescale r = 0 := by
  apply ext; simp

@[simp] lemma rescale_add (C : Edges ι Packet) (r : ι → ℝ) :
    (B+C).rescale r = B.rescale r + C.rescale r := by
  apply ext; simp

@[simp] lemma rescale_zero' : B.rescale 0 = B := by apply ext; simp

@[simp] lemma rescale_rescale (r s : ι → ℝ) :
    (B.rescale r).rescale s = B.rescale (r+s) := by
  apply ext; simp [Packet.biscale_add_add]

@[simp] lemma rescale_aug (p : ι → Packet) (r : ι → ℝ) (s : ℝ) :
    (B.aug p).rescale (vaug r s) =
      (B.rescale r).aug (fun i => (p i).biscale (r i) s) := by
  apply ext; rintro (_|_) (_|_) <;> simp [Packet.star_biscale]

@[simp] lemma fee_rescale [Finite ι] (r : ι → ℝ) (i : ι) :
    (B.rescale r).fee i = Real.exp (r i) * B.fee i := by
  let := Fintype.ofFinite ι
  simp [fee_eq, Finset.mul_sum]

variable {G}

/-- Lower semicontinuity under relabeling or restriction. -/
lemma Lsc.submatrix {E : Edges ι (Profile G)} (h : E.Lsc) (f : κ → ι) :
    (E.submatrix f).Lsc := fun _ _ => h _ _

lemma Lsc.erase {E : Edges ι (Profile G)} (h : E.Lsc) (i : ι) :
    (E.erase i).Lsc := h.submatrix _

end Edges

namespace Sky

variable (S : Sky G a)

def p (q : Packet) := Real.sqrt ↑a * ‖q.q‖ + Real.sqrt S.C * q.δ

lemma p_nonneg (q : Packet) : 0 ≤ S.p q := by
  have := q.δ_nonneg
  unfold p; positivity

@[simp] lemma p_zero : S.p 0 = 0 := by simp [p]

@[simp] lemma p_star (q : Packet) : S.p (star q) = S.p q := by simp [p]

lemma sum_steps {M : Type} [AddCommMonoid M] (f : M → ℝ) (a : ι → M) (c : ι → ℝ)
    (h : ∀ x i, f (x + a i) ≤ f x + c i) (x : M) (s : Finset ι) :
    f (x + ∑ i ∈ s, a i) ≤ f x + ∑ i ∈ s, c i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (a i), ← add_assoc,
      add_comm (c i), ← add_assoc]
    exact (h _ _).trans (add_le_add_left ih _)

variable [S.Basic]
include S

lemma full : G.Full := Basic.full' (S := S)
lemma pos : 0 < a := Basic.pos' (S := S)
lemma C_nonneg : 0 ≤ S.C := Basic.C_nonneg' (S := S)

lemma energy_est (q : Packet) {t : ℝ} (ht : 0 < t) :
    S.energy q t - a * ‖q.q‖ ^ 2 ∈ Set.Icc 0 (S.C * q.δ ^ 2) :=
  Basic.energy_est q ht

lemma energy_nonneg (q : Packet) {t : ℝ} (ht : 0 < t) : 0 ≤ S.energy q t :=
  (show 0 ≤ (a:ℝ) * ‖q.q‖ ^ 2 by positivity).trans (sub_nonneg.mp (S.energy_est q ht).1)

lemma energy_le (q : Packet) {t : ℝ} (ht : 0 < t) : S.energy q t ≤ S.p q ^ 2 := by
  have h := (S.energy_est q ht).2
  have := q.δ_nonneg
  unfold p
  rw [add_sq, mul_pow, mul_pow (Real.sqrt S.C), Real.sq_sqrt S.C_nonneg,
    Real.sq_sqrt (Nat.cast_nonneg a)]
  have h' : 0 ≤ 2 * (Real.sqrt (a:ℝ) * ‖q.q‖) * (Real.sqrt S.C * q.δ) := by positivity
  linarith

lemma regular_zero : S.regular 0 := by
  simpa using Basic.regular_profile (S := S) 0

lemma regular_atOne (x : ι) {P} (h : S.regular P) (j : ι) :
    S.regular (atOne x P j) := by
  by_cases e : j = x <;> simp [e, h, S.regular_zero]

lemma lsc_of_regular {E : Edges ι (Profile G)} (h : E.All S.regular) :
    E.Lsc := fun i j => Basic.regular_lsc (h i j)

lemma profile_regular (B : Edges ι Packet) :
    (B.profile G).All S.regular := fun _ _ => Basic.regular_profile _

lemma vol_nonneg [Finite ι] (E : Edges ι (Profile G)) (k : ι → ℝ) :
    0 ≤ S.vol E k := Basic.nonneg E k

section

variable [Finite ι] {E : Edges ι (Profile G)}

lemma vol_budget (h : E.Lsc) (k : ι → ℝ) : S.vol E k ≤ budget k := by
  let := Fintype.ofFinite ι
  exact (Basic.bound h k).trans (le_budget k)

lemma vol_vanish (h : E.Lsc) {k : ι → ℝ} {i : ι} (hk : k i ≤ 0) : S.vol E k = 0 := by
  let := Fintype.ofFinite ι
  refine le_antisymm ((Basic.bound h k).trans ?_) (S.vol_nonneg E k)
  exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right hk))

lemma widthFn_vol (h : E.Lsc) : WidthFn (S.vol E) where
  vanish := S.vol_vanish h
  secant k i _ hs :=
    ⟨(Basic.secant h k i hs).1, (Basic.secant h k i hs).2.trans
      (mul_le_mul_of_nonneg_left (S.vol_budget (h.erase i) _) hs)⟩

lemma continuous_vol (h : E.Lsc) : Continuous (S.vol E) := (S.widthFn_vol h).continuous

lemma continuous_raw (h : E.Lsc) : Continuous (S.raw E) :=
  (S.continuous_vol h).comp (continuous_id.sub continuous_const)

lemma raw_nonneg (F : Edges ι (Profile G)) (w : ι → ℝ) : 0 ≤ S.raw F w := S.vol_nonneg _ _

end

section

variable (B : Edges ι Packet)

lemma v_zero [Fintype ι] (k : ι → ℝ) : S.v 0 k = ∏ i, max (k i) 0 := by
  unfold v; rw [Edges.profile_zero, Basic.zero]

lemma v_scale [Fintype ι] (k r : ι → ℝ) :
    S.v (B.rescale r) (fun i => Real.exp (r i) * k i) =
      Real.exp (∑ i, r i) * S.v B k := Basic.scale B k r

lemma widthFn_v [Finite ι] : WidthFn (S.v B) := S.widthFn_vol (B.profile_lsc G)

variable [Finite ι] [Finite κ]

lemma v_nonneg (k : ι → ℝ) : 0 ≤ S.v B k := S.vol_nonneg _ _

lemma v_vanish {k : ι → ℝ} {i : ι} (hk : k i ≤ 0) : S.v B k = 0 :=
  (S.widthFn_v B).vanish hk

lemma v_budget (k : ι → ℝ) : S.v B k ≤ budget k := S.vol_budget (B.profile_lsc G) k

lemma v_mono : Monotone (S.v B) := (S.widthFn_v B).mono

lemma v_secant (k : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    S.v B (k + atOne i s) - S.v B k ∈
      Set.Icc 0 (s * S.v (B.erase i) (verase k i)) :=
  Basic.secant (B.profile_lsc G) k i hs

lemma v_secant_sub (k : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    S.v B k - S.v B (k - atOne i s) ∈ Set.Icc 0 (s * S.v (B.erase i) (verase k i)) := by
  have h := S.v_secant B (k - atOne i s) i hs
  rw [sub_add_cancel, sub_eq_add_neg k, ← atOne_neg, verase_add, verase_atOne,
    add_zero, atOne_neg, ← sub_eq_add_neg k] at h
  exact h

lemma v_reindex (f : κ ≃ ι) (k : ι → ℝ) :
    S.v (B.submatrix f) (k ∘ f) = S.v B k := Basic.reindex (B.profile_lsc G) f k

lemma v_block (C : Edges κ Packet) (k : ι → ℝ) (l : κ → ℝ) :
    S.v (B.block C 0) (Sum.elim k l) = S.v B k * S.v C l := by
  unfold v; rw [Edges.profile_block_zero, Basic.block (B.profile_lsc G) (C.profile_lsc G)]

lemma v_aug_zero (k : ι → ℝ) (t : ℝ) :
    S.v (B.aug 0) (vaug k t) = S.v B k * max t 0 := by
  change S.v (B.block 0 0) (Sum.elim k (fun _ : Unit => t)) = _
  rw [S.v_block, S.v_zero]
  simp

@[fun_prop] lemma continuous_v : Continuous (S.v B) := (S.widthFn_v B).continuous

lemma v_sub_tendsto {α : Type*} {L : Filter α} (F : α → Edges ι Packet)
    {k l : α → ι → ℝ} {u : ι → ℝ}
    (hk : Tendsto k L (𝓝 u)) (hl : Tendsto l L (𝓝 u)) :
    Tendsto (fun n => S.v (F n) (k n) - S.v (F n) (l n)) L (𝓝 0) :=
  WidthFn.sub_tendsto (fun n => S.widthFn_v (F n)) hk hl

@[simp] lemma v_erase_aug_inl (k : ι → ℝ) (x : ι) (p : ι → Packet) (t : ℝ) :
    S.v ((B.aug p).erase (.inl x)) (verase (vaug k t) (.inl x)) =
      S.v ((B.erase x).aug (verase p x)) (vaug (verase k x) t) := by
  rw [← S.v_reindex _ (eraseInl x Unit)]
  simp

@[simp] lemma v_erase_aug_inr (k : ι → ℝ) (p : ι → Packet) (t : ℝ) (u : Unit) :
    S.v ((B.aug p).erase (.inr u)) (verase (vaug k t) (.inr u)) = S.v B k :=
  (S.v_reindex _ (eraseProbe ι) _).symm

lemma v_aug_vanish (k : ι → ℝ) (p : ι → Packet) {t : ℝ} (ht : t ≤ 0) :
    S.v (B.aug p) (vaug k t) = 0 := S.v_vanish _ (i := .inr ()) ht

@[simp] lemma v_aug_zero_width (k : ι → ℝ) (p : ι → Packet) :
    S.v (B.aug p) (vaug k 0) = 0 := S.v_aug_vanish B k p le_rfl

lemma v_aug_secant (k : ι → ℝ) (p : ι → Packet) {s t : ℝ} (h : s ≤ t) :
    S.v (B.aug p) (vaug k t) - S.v (B.aug p) (vaug k s) ∈
      Set.Icc 0 ((t-s) * S.v B k) := by
  simpa only [vaug_add_atOne_inr, add_sub_cancel, v_erase_aug_inr] using
    S.v_secant (B.aug p) (vaug k s) (.inr ()) (sub_nonneg.mpr h)

lemma v_aug_le (k : ι → ℝ) (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    S.v (B.aug p) (vaug k t) ≤ t * S.v B k := by
  simpa using (S.v_aug_secant B k p ht).2

lemma v_as_aug (k : ι → ℝ) (x : ι) :
    S.v B k = S.v ((B.erase x).aug fun j => B j x) (vaug (verase k x) (k x)) := by
  rw [← S.v_reindex _ (eraseEquiv x), Edges.submatrix_eraseEquiv, comp_eraseEquiv]

variable (k : ι → ℝ) (p : ι → Packet)

@[simp] lemma probeLoss_zero : S.probeLoss B k p 0 = 0 := by simp [probeLoss]

lemma probeLoss_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.probeLoss B k p t :=
  sub_nonneg.mpr (S.v_aug_le B k p ht)

lemma probeLoss_mono : Monotone (S.probeLoss B k p) := by
  intro s t h
  unfold probeLoss
  linarith [(S.v_aug_secant B k p h).2]

lemma probeLoss_empty {t : ℝ} (ht : 0 ≤ t) : S.probeLoss B k 0 t = 0 := by
  rw [probeLoss, S.v_aug_zero, max_eq_left ht, mul_comm, sub_self]

lemma probeLoss_vanish {k : ι → ℝ} {i : ι} (hk : k i ≤ 0) (t : ℝ) :
    S.probeLoss B k p t = 0 := by
  have h : vaug k t (.inl i) ≤ 0 := hk
  rw [probeLoss, S.v_vanish B hk, S.v_vanish _ h, mul_zero, sub_self]

end

/-! ### Paying for edge additions by energy -/

variable [S.Layered]

omit S in
lemma optimize {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → a ≤ (1+t) * (b^2 + c^2 / t)) : √a ≤ b + c := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  obtain ⟨x,hb',hx⟩ := exists_between (lt_sub_iff_add_lt.mpr hd)
  let y := d-x
  have xp := lt_of_le_of_lt hb hb'
  have hc' : c < y := by unfold y; linarith
  have yp := lt_of_le_of_lt hc hc'
  rw [show d = x+y from by unfold y; ring]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ _ := h (y/x) (by positivity)
    _ ≤ (1+y/x) * (x^2 + y^2 / (y/x)) := by gcongr
    _ = (x+y)^2 := by field_simp

/-- Trade a shift of the probe width for a shift of one base width, then optimize
their ratio to control the square root of the total loss. -/
lemma sqrt_step [Finite ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p : ι → Packet) (i : ι) (q : Packet) {t : ℝ} (ht : 0 ≤ t) :
    √(S.probeLoss B k (p + atOne i q) t) ≤
      √(S.probeLoss B k p t) + √(budget k * Real.exp 1) * S.p q := by
  have hq := S.p_nonneg q
  rcases ht.eq_or_lt with he|ht'
  · simp [← he]; positivity
  by_cases hi : k i ≤ 0
  · simp [S.probeLoss_vanish _ _ hi]; positivity
  have hb := budget_pos k
  apply optimize (by positivity) (by positivity)
  intro r hr
  rw [Real.sq_sqrt (S.probeLoss_nonneg _ _ _ ht), mul_pow, Real.sq_sqrt (by positivity)]
  let s := r*t
  have hs : 0 < s := by unfold s; positivity
  let v' := S.v (B.aug p) (vaug k t - atOne (.inl i) (S.energy q s/s))
  have he : 0 ≤ S.energy q s/s := div_nonneg (S.energy_nonneg q hs) hs.le
  have hv : S.v (B.aug p) (vaug k t) - v' ≤ budget k * Real.exp 1 * S.p q ^ 2 / r := by
    calc
      _ ≤ _ := (S.v_secant_sub _ _ _ he).2
      _ ≤ (S.energy q s/s) * (t * (budget k * Real.exp 1)) := by
        apply mul_le_mul_of_nonneg_left _ he
        rw [S.v_erase_aug_inl]
        exact (S.v_aug_le _ _ _ ht).trans (mul_le_mul_of_nonneg_left
          ((S.v_budget _ _).trans (budget_verase_le (le_of_not_ge hi))) ht)
      _ ≤ (S.p q ^ 2/s) * (t * (budget k * Real.exp 1)) := by
        gcongr; exact S.energy_le _ hs
      _ = _ := by dsimp [s]; field_simp
  have hw := Layered.width (S := S) (B.aug p) (vaug k t)
    (x := .inl i) (y := .inr ()) (by simp) ht' q hs
  rw [Edges.aug_add_single, vaug_add_atOne_inr, vaug_inr,
    le_div_iff₀ (by positivity)] at hw
  rw [show v' / t * (t+s) = (1+r)*v' by dsimp [s]; field_simp] at hw
  calc
    _ ≤ _ := S.probeLoss_mono _ _ _ (le_add_of_nonneg_right hs.le)
    _ ≤ (t+s)*S.v B k - (1+r)*v' := sub_le_sub_left hw _
    _ = (1+r)*(S.probeLoss B k p t + (S.v (B.aug p) (vaug k t) - v')) := by
      unfold probeLoss s; ring
    _ ≤ _ := by gcongr

omit S in
lemma many_steps {M : Type} [AddCommMonoid M] [Fintype ι] (f : (ι → M) → ℝ)
    (q : ι → M) (c : ι → ℝ)
    (h : ∀ p i, f (p + atOne i (q i)) ≤ f p + c i) (p : ι → M) :
    f (p + q) ≤ f p + ∑ i, c i := by
  simpa only [sum_atOne] using sum_steps f (fun i => atOne i (q i)) c h p Finset.univ

lemma sqrt_probeLoss_add [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p q : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    √(S.probeLoss B k (p + q) t) ≤
      √(S.probeLoss B k p t) + √(budget k * Real.exp 1) * ∑ i, S.p (q i) := by
  rw [Finset.mul_sum]
  exact many_steps (fun p => √(S.probeLoss B k p t)) q _
    (fun _ _ => S.sqrt_step _ _ _ _ _ ht) p

lemma probeLoss_bound [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    S.probeLoss B k p t ≤ budget k * Real.exp 1 * (∑ i, S.p (p i))^2 := by
  have h := S.sqrt_probeLoss_add B k 0 p ht
  rw [zero_add, S.probeLoss_empty _ _ ht, Real.sqrt_zero, zero_add] at h
  have hb := budget_pos k
  simpa only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ budget k * Real.exp 1)] using
    (Real.sqrt_le_iff.mp h).2

/-- Add all edges incident to one vertex at once. The square-root estimate
for the probe controls the change of volume, even over an arbitrary graph. -/
lemma add_star_bound [Fintype ι] (B A : Edges ι Packet) (k : ι → ℝ) (x : ι) :
    S.v (B + A.away x) k - S.v (B + A) k ≤
      (2 * ∑ j : {i // i ≠ x}, S.p (A j x)) * budget k * Real.exp 1 := by
  let c := ∑ j : {i // i ≠ x}, S.p (A j x)
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => S.p_nonneg _
  have hb := budget_pos k
  rcases le_total 0 (k x) with hx|hx
  case inr =>
    rw [S.v_vanish _ hx, S.v_vanish _ hx, sub_self]
    change 0 ≤ 2 * c * budget k * Real.exp 1
    positivity
  let D := (B + A).erase x
  let p := fun j : {i // i ≠ x} => B j x
  let q := fun j : {i // i ≠ x} => A j x
  let f (z) := S.probeLoss D (verase k x) z (k x)
  have upper (z) : √(f z) ≤ √(budget k) := by
    apply Real.sqrt_le_sqrt
    refine (sub_le_self _ (S.v_nonneg ..)).trans ?_
    have e : k x ≤ Real.exp (k x - 1) := by simpa using Real.add_one_le_exp (k x - 1)
    refine (mul_le_mul e (S.v_budget _ _) (S.v_nonneg ..) (Real.exp_pos _).le).trans ?_
    rw [budget_verase, mul_left_comm, ← Real.exp_add, sub_add_sub_cancel, sub_self,
      Real.exp_zero, mul_one]
  have cost := S.sqrt_probeLoss_add D (verase k x) p q hx
  have d : √(f (p + q)) - √(f p) ≤ √(budget k * Real.exp 1 * Real.exp 1) * c := by
    refine (sub_le_iff_le_add'.mpr cost).trans ?_
    gcongr; exact budget_verase_le hx
  have h := mul_le_mul d (add_le_add (upper (p + q)) (upper p)) (by positivity) (by positivity)
  rw [mul_comm (_ - _), ← sq_sub_sq, Real.sq_sqrt (S.probeLoss_nonneg _ _ _ hx),
    Real.sq_sqrt (S.probeLoss_nonneg _ _ _ hx), mul_assoc (budget k),
    ← sq, Real.sqrt_mul hb.le, Real.sqrt_sq (Real.exp_pos _).le] at h
  rw [S.v_as_aug _ k x, S.v_as_aug (B + A) k x, Edges.erase_add, Edges.erase_away,
    ← Edges.erase_add, show (fun j : {i // i ≠ x} => (B + A.away x) j x) = p by
      funext j; simp [p]]
  change S.v (D.aug p) _ - S.v (D.aug (p + q)) _ ≤ 2 * c * budget k * Real.exp 1
  unfold probeLoss at h
  rw [sub_sub_sub_cancel_left] at h
  refine h.trans (le_of_eq ?_)
  linear_combination 2 * c * Real.exp 1 * Real.sq_sqrt hb.le

/-- Peel one star at a time. The double sum charges each deleted edge twice. -/
lemma add_bound [Fintype ι] (B A : Edges ι Packet) (k : ι → ℝ) :
    S.v B k - S.v (B + A) k ≤
      (∑ i, ∑ j, S.p (A i j)) * budget k * Real.exp 1 := by
  suffices ∀ s : Finset ι, (∀ i ∉ s, ∀ j, A i j = 0) →
      S.v B k - S.v (B + A) k ≤ (∑ i, ∑ j, S.p (A i j)) * budget k * Real.exp 1 by
    exact this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing A with
  | empty =>
    intro h
    have e : A = 0 := by ext i j; exact h i (by simp) j
    simp [e]
  | insert x s _ ih =>
    intro hs
    have apart i (hi : i ∉ s) j : A.away x i j = 0 := by
      by_cases h : i = x
      · simp [h]
      · simp [Edges.away_apply, hs i (by simp [hi, h])]
    have row i : ∑ j, S.p (A i j) = (∑ j, S.p (A.away x i j)) + S.p (A i x) +
        (if i = x then ∑ j : {i // i ≠ x}, S.p (A j x) else 0) := by
      rw [← sum_verase x, ← sum_verase x (fun j => S.p (A.away x i j))]
      by_cases h : i = x
      · subst i
        simp [← A.flip x, S.p_star]
      · simp [Edges.away_apply, h, fun j : {i // i ≠ x} => j.2]
    simp_rw [row, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← sum_verase x (fun i => S.p (A i x)), A.diag, S.p_zero, add_zero]
    linear_combination ih (A.away x) apart + S.add_star_bound B A k x

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
