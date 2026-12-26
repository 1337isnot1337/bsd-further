/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Draw
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Blade
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.StackProof

/-!
# Unary prefix projection matrices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First Set Tape

namespace Page

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι] (p : Page T E ι) (i : ι)

def finger (P : E.Point KB) (d : ℝ) : Row p.dim := p.rows (fun _ => P) (axisTest i d) 0

lemma rows_axisTest (P : E.Point KB) (d) :
    p.rows (fun _ => P) (axisTest i d) = fun _ => p.finger i P d := rfl

variable (q : Option Nat.Primes)

/-- Masked unary frame. -/
def thumb (P : E.Point KB) (d : ℝ) : IMat p.dim p.dim :=
  p.slice q {i} (fun _ => P) (p.pick (axisTest i d) 0)

lemma thumb_none (P d) : (p.thumb i none P d).row = p.finger i P d :=
  p.slice_none (readsOnly_axisTest (Finset.mem_singleton_self i) d) _ _

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable (P : κ → E.Point KB) (d : κ → ℝ)

def sizes (k : ℕ) (j : κ) : ℕ := (p.slot k).count i (d j)

def pile (k : ℕ) := stackRows (p.sizes i d k) fun j => jets T.K (P j) (p.deg k i) q

abbrev RackBack (k : ℕ) := Matrix (Fin (p.deg k i)) ((j : κ) × Fin (p.sizes i d k j)) KB

/-- Unary projection matrix on the full frame. -/
def sticker {k : ℕ} (B : p.RackBack i d k) (j : κ) :=
  (p.slot k).blade i (stackProj (p.sizes i d k) (fun j => jets T.K (P j) (p.deg k i) q) B j)

variable {p}

lemma Valid.thumb_sticker (hp : p.Valid)
    {k : ℕ} {B : p.RackBack i d k} (hB : p.pile i q P d k * B = 1) (j l : κ) :
    p.thumb i q (P j) (d j) k * p.sticker i q P d B l =
      if j = l then p.thumb i q (P j) (d j) k else 0 := by
  rw [thumb, slice, mask_mul]
  ext x y
  by_cases hx : x ∈ p.pick (axisTest i (d j)) 0 k
  · have ho := stackProj_entry _ _ B hB l j (x.2 i) (y.2 i)
      (((p.slot k).pos_le_iff i (hp.pos i) _ _).mp hx)
    rw [mask_pos _ hx, frame, sticker,
      Slot.prod_blade_entry _ _ _ _ _ _ (if j = l then 1 else 0)]
    · split
      · rw [mask_pos _ hx, one_mul]
      · simp
    · rw [ops, ite_eq_left (Finset.mem_singleton_self _)]
      exact ho
  · rw [mask_neg _ hx]
    split
    · rw [mask_neg _ hx]
    · rfl

open Filter

omit [DecidableEq κ] in
lemma entry_le_sum {f : κ → ℝ} (hf : 0 ≤ f) (j : κ) :
    f j ≤ ∑ l, f l :=
  Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)

omit [DecidableEq κ] in
lemma Valid.sum_sizes (hp : p.Valid) (hd : 0 ≤ d) (hs : ∑ j, d j < p.span i) :
    ∀ᶠ k in limFilter, ∑ j, p.sizes i d k j < p.deg k i := by
  have hc (j : κ) := hp.toValid.tendsto_count (i := i)
    (d := d j) ⟨hd j, (entry_le_sum hd j).trans hs.le⟩
  filter_upwards [(tendsto_finsetSum _ fun j _ => hc j).eventually_lt (hp.tendsto i) hs] with k hk
  rw [← Finset.sum_div, div_lt_div_iff_of_pos_right (n_pos_real k)] at hk
  unfold sizes
  exact_mod_cast hk

lemma Valid.pile_right (hp : p.Valid) (hd : 0 ≤ d) (hs : ∑ j, d j < p.span i)
    (hP : Function.Injective P) :
    ∀ᶠ k in limFilter, ∃ B : p.RackBack i d k, p.pile i none P d k * B = 1 := by
  filter_upwards [hp.sum_sizes i d hd hs] with k hk
  exact stackRows_right hP (fun j => E.adapt_flag _ _) hk

private lemma row_sum_rank {n K : Type*} [Field K] [Fintype n]
    (A B : κ → Matrix n n K) (S : κ → Submodule K (n → K))
    (hS : ∀ j, S j = Submodule.span K (range (A j).row))
    (h : ∀ j l, A j * B l = if j = l then A j else 0) :
    Module.finrank K (⨆ j, S j : Submodule K (n → K)) =
      ∑ j, Module.finrank K (S j) := by
  have ind : iSupIndep S := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro t v hv hz j hj
    -- The j-th projection reads off the j-th term of any relation.
    let f := (B j).vecMulLinear
    have act (l : κ) :
        Set.EqOn f (if l = j then 1 else 0 : Module.End K (n → K)) (S l) := by
      rw [hS]
      apply LinearMap.eqOn_span'
      rintro _ ⟨i, rfl⟩
      change (A l * B j) i = _
      rw [h]
      split <;> rfl
    have e := congrArg f hz
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j hj] at e
    · simpa [e] using (act j (hv j hj)).symm
    · intro l hl hlj
      simpa [hlj] using act l (hv l hl)
  rw [Submodule.iSup_eq_range_dfinsupp_lsum, ← Module.finrank_directSum]
  exact LinearMap.finrank_range_of_inj ind.dfinsupp_lsum_injective

omit [DecidableEq κ] in
lemma Valid.ratio_fingers (hp : p.Valid) (hd : 0 ≤ d) (hs : ∑ j, d j < p.span i)
    (hP : Function.Injective P) :
    Row.ratio (⨆ j, p.finger i (P j) (d j)) =
      ∑ j, (p.finger i (P j) (d j)).ratio := by
  classical
  apply tendsto_nhds_unique (Row.tendsto_ratio _)
  refine (tendsto_finsetSum _ (fun j _ => (p.finger i (P j) (d j)).tendsto_ratio)).congr' ?_
  filter_upwards [hp.pile_right i P d hd hs hP] with k hk
  obtain ⟨B,hB⟩ := hk
  rw [iSup_apply, row_sum_rank _ _ _ _ (hp.thumb_sticker i _ P d hB),
    Nat.cast_sum, Finset.sum_div]
  intro j
  rw [← p.thumb_none]; rfl

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
