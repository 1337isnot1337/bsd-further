/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.SlicedDefs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Pressure along an interval presentation
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Set OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} {s : C.Slice} {x y : C.Cut}

namespace Sheet.Slice.Valid
variable [C.Length] (h : s.Valid)
include h

lemma gap_pull_sub (hx : x ≤ s.obj.full) (y : C.Cut) :
    gap (s.pull x) y - gap s.lo y = gap x (s.push y) := by
  have hly : y ⊓ s.pull x ≤ s.hi := inf_le_right.trans (s.pull_le_hi _)
  have e := h.len_push hly
  rw [h.push_inf (s.lo_le_pull x), h.push_pull hx, gap,
    inf_assoc, inf_eq_right.mpr (s.lo_le_pull x)] at e
  rw [gap, gap, gap, h.len_pull hx, inf_comm x, e, inf_comm y, inf_comm s.lo]
  ring

lemma loss_pull_sub {ι : Type*} [Fintype ι] (hx : x ≤ s.obj.full) (p : Pens ι C.Cut) :
    p.loss (s.pull x) - p.loss s.lo = (p.map s.push).loss x := by
  rw [Pens.loss_eq, Pens.loss_eq, Pens.loss_eq, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, h.gap_pull_sub hx]
  rfl

lemma loss_map_pull {ι : Type*} [Fintype ι] (hx : x ≤ s.obj.full) (p : Pens ι C.Cut) :
    (p.map s.pull).loss (s.pull x) = p.loss x := by
  simp [Pens.loss_eq, h.gap_pull hx]

end Sheet.Slice.Valid

namespace Deg.Sliced

section
variable {V : Type*} [Sub V] {D E : Deg C.Cut V}
variable (h : D.Sliced s E)
include h

lemma le (hx : E.Reg x) : x ≤ s.obj.full := ((h.reg _).mp hx).1

lemma pull (hx : E.Reg x) : D.Reg (s.pull x) := ((h.reg _).mp hx).2

lemma push (hy : D.Reg y) (hlo : s.lo ≤ y) (hhi : y ≤ s.hi) : E.Reg (s.push y) :=
  (h.reg _).mpr ⟨h.valid.push_le _, by rwa [h.valid.pull_push hlo hhi]⟩

lemma bot : E.Reg ⊥ := (h.reg _).mpr ⟨bot_le,h.lo⟩

end

section Law
variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
variable {D E : Deg C.Cut V} (h : D.Sliced s E)
include h

omit [PartialOrder V] [IsOrderedAddMonoid V] in
lemma deg_bot : E.deg ⊥ = 0 := by rw [h.deg h.bot, Slice.pull_bot, sub_self]

lemma law_of_sort
    (inf : ∀ {x y}, D.Reg x → D.Reg y → D.Reg (x ⊓ y))
    (sup : ∀ {x y}, D.Reg x → D.Reg y → D.Reg (x ⊔ y))
    (supermod : ∀ {x y}, D.Reg x → D.Reg y →
      D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y)) :
    E.Law := by
  have hi {x y} (hx : E.Reg x) (hy : E.Reg y) : E.Reg (x ⊓ y) :=
    (h.reg _).mpr ⟨inf_le_left.trans (h.le hx), h.valid.pull_inf x y ▸ inf (h.pull hx) (h.pull hy)⟩
  have hs {x y} (hx : E.Reg x) (hy : E.Reg y) : E.Reg (x ⊔ y) :=
    (h.reg _).mpr ⟨sup_le (h.le hx) (h.le hy), h.valid.pull_sup x y ▸ sup (h.pull hx) (h.pull hy)⟩
  refine ⟨hs, hi, h.bot, h.deg_bot, fun hx hy => ?_⟩
  rw [h.deg hx, h.deg hy, h.deg (hi hx hy), h.deg (hs hx hy),
    h.valid.pull_inf, h.valid.pull_sup, ← add_sub_add_comm,
    ← add_sub_add_comm]
  exact sub_le_sub (supermod (h.pull hx) (h.pull hy)) le_rfl

end Law

variable {D E : Deg C.Cut ℝ} (h : D.Sliced s E)
include h

lemma feasible (hd : D.Feasible) : E.Feasible where
  nonempty := ⟨_, h.bot⟩
  bdd := by
    obtain ⟨c, hc⟩ := hd.bdd
    refine ⟨c - D.deg s.lo, fun _ hx => ?_⟩
    rw [h.deg hx]
    exact sub_le_sub_right (hc (h.pull hx)) _
  host := ⟨_, fun _ hx => h.le hx⟩

/-- Pulling back identifies the regular cuts in the two intervals. -/
lemma image_reg_Icc {a : C.Cut} (ha : a ≤ s.obj.full) (b : C.Cut) :
    s.pull '' {x | (E.restrict (· ∈ Icc a b)).Reg x} =
      {y | (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).Reg y} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hl, hu⟩, rfl⟩
    exact ⟨h.pull hx, s.pull_mono hl, s.pull_mono hu⟩
  · rintro y ⟨hy, hl, hu⟩
    have ly := (s.lo_le_pull _).trans hl
    have uy := hu.trans (s.pull_le_hi _)
    have lower := (h.valid.push_pull ha).ge.trans (s.push_mono hl)
    have upper := (h.valid.push_le_iff uy).mpr hu
    exact ⟨s.push y, ⟨h.push hy ly uy, lower, upper⟩, h.valid.pull_push ly uy⟩

private lemma restrict_full : E.restrict (· ≤ s.obj.full) = E :=
  Deg.ext (fun _ => ⟨And.left, fun hx => ⟨hx, h.le hx⟩⟩) (fun _ => rfl)

variable [C.Length]

lemma weak (hd : D.RelativeLaw) : E.Weak where
  toLaw := h.law_of_sort hd.inf hd.sup hd.supermod
  bdd := (h.feasible hd.toFeasible).bdd
  host := (h.feasible hd.toFeasible).host
  usc := by
    intro x hx c hc
    rw [h.deg hx, sub_lt_iff_lt_add] at hc
    filter_upwards [self_mem_nhdsWithin,
      (s.continuous_pull.continuousWithinAt.tendsto_nhdsWithin
        (show MapsTo s.pull {x | E.Reg x} {x | D.Reg x} from fun _ hx => h.pull hx)).eventually
        (hd.usc _ (h.pull hx) _ hc)]
      with y hy hy'
    rwa [h.deg hy, sub_lt_iff_lt_add]

section
variable [C.Ranked]

lemma good (hd : D.ClosedLaw) : E.Good where
  toLaw := h.law_of_sort hd.inf hd.sup hd.supermod
  bdd := (h.feasible hd.toFeasible).bdd
  host := (h.feasible hd.toFeasible).host
  closed := by
    have hi : IsClosed {p : C.Cut × ℝ | p.1 ≤ s.obj.full} :=
      isClosed_le continuous_fst continuous_const
    have hc := hi.inter (hd.usc.preimage ((s.continuous_pull.comp continuous_fst).prodMk
      (continuous_snd.add (continuous_const (y := D.deg s.lo)))))
    convert hc using 1
    ext ⟨x, t⟩
    change (E.Reg x ∧ t ≤ E.deg x) ↔ x ≤ s.obj.full ∧ D.Reg (s.pull x) ∧ _
    rw [← and_assoc, ← h.reg]
    exact and_congr_right fun hx => by rw [h.deg hx, le_sub_iff_add_le]; rfl

end

variable {ι : Type*} [Fintype ι]

lemma penalize (p : Pens ι C.Cut) :
    (D.penalize p).Sliced s (E.penalize (p.map s.push)) where
  valid := h.valid
  lo := h.lo
  hi := h.hi
  reg := h.reg
  deg {x} hx := by
    change E.Reg x at hx
    rw [deg_penalize, deg_penalize, deg_penalize,
      h.deg hx, ← h.valid.loss_pull_sub (h.le hx)]
    abel

lemma penalize_pull (q : Pens ι C.Cut) :
    (D.penalize (q.map s.pull)).Sliced s (E.penalize q) where
  valid := h.valid
  lo := h.lo
  hi := h.hi
  reg := h.reg
  deg {x} hx := by
    change E.Reg x at hx
    rw [deg_penalize, deg_penalize, deg_penalize, h.deg hx,
      h.valid.loss_map_pull (h.le hx), ← s.pull_bot,
      h.valid.loss_map_pull bot_le, Pens.loss_bot]
    abel

lemma score (hx : E.Reg x) (t : ℝ) :
    E.score t x = D.score t (s.pull x) - D.score t s.lo := by
  simp only [Deg.score, h.deg hx, h.valid.len_pull (h.le hx)]
  ring

section
variable (hd : D.Feasible)
include hd

/-- The supremum over regular cuts shifts by the score at the lower end of the slice. -/
lemma H_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b) (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).H t =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).H t - D.score t s.lo := by
  have he := (h.feasible hd).restrict (r := (· ∈ Icc a b)) ⟨a, ha, le_rfl, hab⟩
  have hf := hd.restrict (r := (· ∈ Icc (s.pull a) (s.pull b)))
    ⟨_, h.pull ha, le_rfl, s.pull_mono hab⟩
  apply eq_of_forall_ge_iff
  intro c
  rw [he.H_le_iff, sub_le_iff_le_add, hf.H_le_iff]
  change (∀ x, (E.restrict (· ∈ Icc a b)).Reg x → E.score t x ≤ c) ↔
    ∀ y ∈ {y | (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).Reg y},
      D.score t y ≤ c + D.score t s.lo
  rw [← h.image_reg_Icc (h.le ha) b, Set.forall_mem_image]
  exact forall_congr' fun x => forall_congr' fun hx => by
    rw [h.score hx.1, sub_le_iff_le_add]

/-- Subtracting the score at the lower end of the slice preserves all maximizers. -/
lemma image_opt_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b) (t : ℝ) :
    s.pull '' {x | (E.restrict (· ∈ Icc a b)).Opt t x} =
      {y | (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).Opt t y} := by
  let F := D.restrict (· ∈ Icc (s.pull a) (s.pull b))
  have opt : {x | (E.restrict (· ∈ Icc a b)).Opt t x} =
      {x | (E.restrict (· ∈ Icc a b)).Reg x} ∩ s.pull ⁻¹' {y | D.score t y = F.H t} := by
    ext x
    change ((E.restrict (· ∈ Icc a b)).Reg x ∧
        E.score t x = (E.restrict (· ∈ Icc a b)).H t) ↔
      (E.restrict (· ∈ Icc a b)).Reg x ∧ D.score t (s.pull x) = F.H t
    apply and_congr_right
    intro hx
    rw [h.score hx.1, h.H_Icc hd ha hab]
    exact sub_left_inj
  rw [opt, image_inter_preimage, h.image_reg_Icc (h.le ha)]
  rfl

lemma H_le (b : C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).H t =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).H t - D.score t s.lo := by
  simpa using h.H_Icc hd h.bot (bot_le : ⊥ ≤ b) t

lemma H (t : ℝ) :
    E.H t =
      (D.restrict (· ∈ Icc s.lo s.hi)).H t - D.score t s.lo := by
  simpa only [h.restrict_full, h.valid.pull_full] using h.H_le hd s.obj.full t

lemma P (p : Pens ι C.Cut) (t : ℝ) :
    E.P (p.map s.push) t =
      (D.restrict (· ∈ Icc s.lo s.hi)).P p t - D.pObj p t s.lo := by
  rw [pObj_eq_score]
  exact (h.penalize p).H (hd.penalize _) (-t)

lemma P_pull (p : Pens ι C.Cut) (t : ℝ) :
    E.P p t =
      (D.restrict (· ∈ Icc s.lo s.hi)).P (p.map s.pull) t - D.score (-t) s.lo := by
  have e := (h.penalize_pull p).H (hd.penalize _) (-t)
  rw [Deg.score, deg_penalize, ← s.pull_bot, h.valid.loss_map_pull bot_le, Pens.loss_bot, sub_zero] at e
  exact e

lemma P_le (b : C.Cut) (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).P (p.map s.push) t =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).P p t - D.pObj p t s.lo := by
  rw [pObj_eq_score]
  exact (h.penalize p).H_le (hd.penalize _) b (-t)

end

section
variable [C.Complete] (hd : D.ClosedLaw)
include hd

lemma pull_hi (t : ℝ) :
    s.pull (E.hi t) =
      (D.restrict (· ∈ Icc s.lo s.hi)).hi t := by
  have he := h.good hd
  have hf := hd.restrict_Icc (a := s.lo) (b := s.hi) ⟨_, h.lo, le_rfl, s.lo_le_hi⟩
  have greatest : IsGreatest {x | E.Opt t x} (E.hi t) :=
    ⟨he.hi_opt t, fun _ hx => he.le_hi hx⟩
  have mono : Monotone s.pull := fun _ _ hxy => s.pull_mono hxy
  have image := h.image_opt_Icc hd.toFeasible h.bot (bot_le : ⊥ ≤ s.obj.full) t
  simp [h.restrict_full, h.valid.pull_full] at image
  have pulled := mono.map_isGreatest greatest
  rw [image] at pulled
  exact pulled.unique ⟨hf.hi_opt t, fun _ hx => hf.le_hi hx⟩

lemma hi_push (t : ℝ) :
    E.hi t =
      s.push ((D.restrict (· ∈ Icc s.lo s.hi)).hi t) := by
  rw [← h.pull_hi hd]
  exact (h.valid.push_pull (h.le ((h.good hd).hi_reg t))).symm

lemma pull_lo_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b) (t : ℝ) :
    s.pull ((E.restrict (· ∈ Icc a b)).lo t) =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).lo t := by
  have he := (h.good hd).closedLaw.restrict_Icc (a := a) (b := b) ⟨a, ha, le_rfl, hab⟩
  have hf := hd.restrict_Icc (a := s.pull a) (b := s.pull b)
    ⟨_, h.pull ha, le_rfl, s.pull_mono hab⟩
  let G := E.restrict (· ∈ Icc a b)
  have least : IsLeast {x | G.Opt t x} (G.lo t) :=
    ⟨he.lo_opt t, fun _ hx => he.lo_le hx⟩
  have mono : Monotone s.pull := fun _ _ hxy => s.pull_mono hxy
  have pulled := mono.map_isLeast least
  rw [h.image_opt_Icc hd.toFeasible ha hab t] at pulled
  exact pulled.unique ⟨hf.lo_opt t, fun _ hx => hf.lo_le hx⟩

lemma lo_push_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b) (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).lo t =
      s.push ((D.restrict (· ∈ Icc (s.pull a) (s.pull b))).lo t) := by
  have he := (h.good hd).closedLaw.restrict_Icc (a := a) (b := b) ⟨a, ha, le_rfl, hab⟩
  rw [← h.pull_lo_Icc hd ha hab]
  exact (h.valid.push_pull (h.le (he.lo_reg t).1)).symm

end
end Deg.Sliced
end OAI.NumberTheory.BSD.RADCOM
