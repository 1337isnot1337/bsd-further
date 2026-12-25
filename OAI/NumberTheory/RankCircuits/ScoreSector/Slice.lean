/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Basic
public import OAI.NumberTheory.RankCircuits.ScoreSector.Rectangle
public import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
public import OAI.NumberTheory.RankCircuits.QPrice.Nonarch

/-! ## Slicing by histograms -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
  OAI.NumberTheory.RankCircuits.ScoreSector
variable
  {S S' I K X Y : Type}
  {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y} {w w' : X → ℝ} {T : X → K}

open Filter

namespace OAI.NumberTheory.RankCircuits.ScoreSector

namespace Trial

/-- Strings of strings. -/
def comp (t : Trial L) (r : Trial t.M) : Trial L where
  I := r.I × t.I
  A := r.A
  M := r.M
  word a i := t.word (r.word a i.1) i.2
  loc i := (t.loc i.2).comp (r.loc i.1)

lemma len_comp (t : Trial L) (r : Trial t.M) :
    (t.comp r).len = r.len * t.len := Fintype.card_prod _ _

lemma score_comp (t : Trial L) (r : Trial t.M) (w : X → ℝ) :
    (t.comp r).score w = r.score (t.score w) :=
  funext fun _ => Fintype.sum_prod_type _

lemma read_comp [CommMonoid K] (t : Trial L) (r : Trial t.M) (T : X → K) :
    (t.comp r).read T = r.read (t.read T) :=
  funext fun _ => Fintype.prod_prod_type _

lemma hist_comp (t : Trial L) {r : Trial t.M} (hr : r.Hist) :
    (t.comp r).Hist := fun a b s => by
  obtain ⟨e, he⟩ := hr a b s
  exact ⟨e.prodCongr (.refl _), fun i => t.loc i.2 _ (he i.1)⟩

end Trial

lemma eventually_log_types (I : Type) [Finite I] {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * Real.log (Nat.card (I → Fin (n + 1))) ≤ n * ε := by
  rcases hc.eq_or_lt with rfl | hc
  · exact Eventually.of_forall fun n => by rw [zero_mul]; positivity
  filter_upwards [eventually_bits_types I (show 0 < ε / c / Real.log 2 by positivity)] with n hn
  rw [bits, Real.logb, mul_comm _ (n : ℝ), ← mul_div_assoc, div_le_div_iff_of_pos_right
    (show 0 < Real.log 2 by positivity), ← mul_div_assoc, le_div_iff₀ hc] at hn
  rwa [mul_comm]

namespace Slice
variable {J : Type} {n : ℕ}

/-- Finite partition into rectangles. -/
structure Bin (N : Layout J X) (I : Type) where
  code : X → I
  rect (i) : N.Rectangle {x | code x = i}

abbrev Bins (L : Layout S X) := (s : L.supp) × L.Leg s

def counts (L : Layout S X) (x : Fin n → X) (b : Bins L) : Fin (n + 1) :=
  wordType (fun i => L.coord b.1 (x i)) b.2

lemma sameHist_of_counts {x y : Fin n → X} (h : counts L x = counts L y) :
    L.SameHist x y := fun s => by
  by_cases hs : s ∈ L.supp
  · have he : wordType (fun i => L.coord s (x i)) = wordType (fun i => L.coord s (y i)) :=
      funext fun j => congrFun h ⟨⟨s,hs⟩, j⟩
    obtain ⟨σ, hσ⟩ := perm_of_wordType_eq he
    exact ⟨σ, fun i => (L.coord_eq_iff ..).mp (hσ i).symm⟩
  · exact ⟨.refl _, fun _ => L.rel_of_notMem hs _ _⟩

/-- Partition of words by their local histograms. -/
def histBin (L : Layout S X) (n : ℕ) : Bin (L.pow n) (Bins L → Fin (n + 1)) where
  code := counts L
  rect b _ x hx := funext fun ⟨s, j⟩ => by
    obtain ⟨y, hy, h⟩ := hx s
    have e : (fun i => L.coord s (x i)) = fun i => L.coord s (y i) :=
      funext fun i => L.at_coord s _ _ (h i)
    calc
      _ = counts L y ⟨s,j⟩ := congrFun (congrArg wordType e) j
      _ = _ := congrFun (show counts L y = b from hy) _

variable {N : Layout J X} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k) (l : J → S) {s : Finset S}

variable [Finite X]

private lemma value_restrict {d : Set X} (hd : N.Rectangle d)
    (T : X → K) :
    p.val (N.map l) (d.indicator T) ≤
      p.val (hd.layout.map l) (T ∘ Subtype.val) := by
  let := Fintype.ofFinite d
  refine p.val_le_of_push (hd.local_val.map l) fun y => ?_
  by_cases hy : y ∈ d
  · rw [Fintype.sum_eq_single (⟨y, hy⟩ : d)]
    · simp [hy]
    · intro x hx
      exact ite_eq_right fun h => hx (Subtype.ext h)
  · rw [Set.indicator_of_notMem hy]
    symm
    refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hy ?_
    exact h ▸ x.property

private lemma capture [Finite I] (c : Bin N I)
    (hT : T ≠ 0) (hs : s.Nonempty) (hl : (N.map l).supp ⊆ s) :
    ∃ i, T ∘ (Subtype.val : {x | c.code x = i} → X) ≠ 0 ∧
      p.real (N.map l) T ≤
        p.real ((c.rect i).layout.map l) (T ∘ Subtype.val) + p.width s * Real.log (Nat.card I) := by
  let := Fintype.ofFinite I
  have : Nonempty I := ⟨c.code (Function.ne_iff.mp hT).choose⟩
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image Finset.univ
    (fun i => p.val ((c.rect i).layout.map l) (T ∘ Subtype.val)) Finset.univ_nonempty
  have h := p.val_sum_le hs hl fun j =>
    (value_restrict p l (c.rect j) T).trans (himax j (Finset.mem_univ j))
  have hs : ∑ j, {x | c.code x = j}.indicator T = T := by
    funext x
    simp [Set.indicator]
  rw [hs, p.val_eq_real _ hT] at h
  have hi : T ∘ (Subtype.val : {x | c.code x = i} → X) ≠ 0 := by
    intro e
    rw [e, p.val_zero] at h
    simp at h
  rw [p.val_eq_real _ hi, ← WithBot.coe_add, WithBot.coe_le_coe,
    ← Nat.card_eq_fintype_card] at h
  exact ⟨i, hi, h⟩

def Bin.trial [NeZero n] (c : Bin (N.pow n) I) (i : I) : Trial N where
  I := Fin n
  A := {x | c.code x = i}
  M := (c.rect i).layout
  word := Subtype.val
  loc j _ _ _ h := h j

lemma Bin.inj [NeZero n] (c : Bin (N.pow n) I) (i : I) :
    Function.Injective (c.trial i).word := Subtype.val_injective

lemma Bin.len [NeZero n] (c : Bin (N.pow n) I) (i : I) :
    (c.trial i).len = n := Fintype.card_fin _

/-- Amplifying and partitioning, some canonical trial captures the price except a
logarithmic toll. -/
lemma amplify [Finite I] [NeZero n] (c : Bin (N.pow n) I)
    (hT : T ≠ 0) (hs : s.Nonempty) (hl : (N.map l).supp ⊆ s) :
    ∃ i, (c.trial i).read T ≠ 0 ∧
      n * p.real (N.map l) T ≤
        p.real ((c.trial i).M.map l) ((c.trial i).read T)
          + p.width s * Real.log (Nat.card I) := by
  have e : (N.pow n).map l = (N.map l).pow n := Layout.map_pi ..
  obtain ⟨i, hi, hi'⟩ :=
    capture p l c (OAI.NumberTheory.ExtendedRiemannHypothesis.tpow_ne_zero hT n) hs (by
      rw [e]
      exact ((N.map l).supp_pow n).trans hl)
  refine ⟨i, hi, ?_⟩
  refine le_trans (le_of_eq ?_) hi'
  rw [e, tpow, Layout.pow, p.real_tpi _ (fun _ => hT)]
  simp

/-- Full local histograms have subexponential cardinality; so injective
histogram trials approximate price arbitrarily well. -/
lemma amplify_hist [Nonempty S] (hT : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Trial N, Function.Injective d.word ∧ d.Hist ∧ d.read T ≠ 0 ∧
      d.len * p.real (N.map l) T ≤ p.real (d.M.map l) (d.read T) + d.len * ε := by
  let s := insert (Classical.arbitrary S) (N.map l).finite_supp.toFinset
  have : Finite ↥N.supp := N.finite_supp
  obtain ⟨n, hn, hnε⟩ := ((eventually_gt_atTop 0).and
    (eventually_log_types (Bins N) (p.width_nonneg s) hε)).exists
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, hi, hi'⟩ := amplify p l (histBin N n) hT (s := s)
    (Finset.insert_nonempty ..) (by simp [s])
  refine ⟨(histBin N n).trial i, (histBin N n).inj i,
    fun x y => sameHist_of_counts (Eq.trans x.property (Eq.symm y.property)), hi, ?_⟩
  rw [Bin.len]
  exact le_trans hi' (add_le_add le_rfl hnε)

end Slice
end OAI.NumberTheory.RankCircuits.ScoreSector

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

/-- To bound sector price it's enough to bound trials with fixed histograms. -/
lemma sector_le_of_hist_flat {z : EReal}
    (h : ∀ t : Trial L, t.Hist → t.Flat w → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) ≤ z) :
    P.sector L w T ≤ z := by
  refine P.sector_le fun t ht a ha => ?_
  rcases isEmpty_or_nonempty S with hS | hS
  · exact h t (fun _ _ s => isEmptyElim s) ht a ha
  by_contra! hlt
  obtain ⟨y, hy, hyy⟩ := EReal.exists_between_coe_real hlt
  rw [EReal.coe_lt_coe_iff, payoff, lt_div_iff₀ t.cast_len_pos] at hyy
  obtain ⟨r, _, hr, hne, hp⟩ := Slice.amplify_hist (RankCircuits.QPrice.ofUnitPrice P) id
    (N := t.M) (show t.read T ≠ 0 from fun e => ha (congrFun e _)) (sub_pos.mpr hyy)
  rw [Layout.map_id, Layout.map_id] at hp
  change r.len * P.real t.M (t.read T) ≤ P.real r.M (r.read (t.read T)) + r.len * _ at hp
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
  have hscore (x) : (t.comp r).score w x = r.len * t.score w a := by
    conv_lhs => rw [score_comp, show t.score w = fun _ => t.score w a from funext fun j => ht j a]
    exact score_const ..
  have hz := h _ (t.hist_comp hr) (fun _ _ => by rw [hscore, hscore]) b
    (by rw [read_comp]; exact hb)
  simp only [payoff, read_comp] at hz
  have hi := EReal.coe_lt_coe_iff.mp (hz.trans_lt hy)
  rw [div_lt_iff₀ (t.comp r).cast_len_pos, len_comp, Nat.cast_mul] at hi
  change P.real r.M _ + _ < _ at hi
  rw [hscore b] at hi
  linarith only [hp, hi]

lemma sector_le_of_hist {z : EReal}
    (h : ∀ t : Trial L, t.Hist → ∀ a, t.read T a ≠ 0 → ↑(t.payoff P w T a) ≤ z) :
    P.sector L w T ≤ z :=
  P.sector_le_of_hist_flat fun t ht _ => h t ht

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
