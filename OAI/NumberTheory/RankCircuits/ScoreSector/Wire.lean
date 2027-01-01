/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Sum

/-! ## Sector price of a wire -/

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

/-- On a fiber of constant score the soft price is the common score plus the
logarithmic cost of its multiplicity. Empty fibers impose no condition. -/
lemma soft_le_iff_flat_fibers [Fintype X] {d : ℝ} (hd : 0 ≤ d) (w : X → ℝ)
    {J : ℕ → Type*} [∀ n, Fintype (J n)] (label : ∀ n, (Fin n → X) → J n)
    (flat : ∀ n x y, label n x = label n y → ∑ i, w (x i) = ∑ i, w (y i))
    (cost : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ d * Real.log (Fintype.card (J n)) ≤ n * ε)
    {z : EReal} :
    embedBot (soft d (fun x => ↑(w x))) ≤ z ↔
      ∀ n : ℕ, 0 < n → ∀ (j : J n) (x : Fin n → X), label n x = j →
        ↑(((∑ i, w (x i)) + d * Real.log (Nat.card {y // label n y = j})) / n) ≤ z := by
  let c (x : X) : WithBot ℝ := ↑(w x)
  have test := fun r : ℝ => soft_le_iff_fibers hd c label cost (y := ↑r)
  have fiber (n : ℕ) (hn : 0 < n) (j : J n) (x : Fin n → X) (hx : label n x = j) (r : ℝ) :
      soft d (fun y : {y // label n y = j} => ∑ i, c (y.val i)) ≤ n • (↑r : WithBot ℝ) ↔
        ↑(((∑ i, w (x i)) + d * Real.log (Nat.card {y // label n y = j})) / n) ≤ (r : EReal) := by
    have : Nonempty {y // label n y = j} := ⟨⟨x, hx⟩⟩
    have same (y : {y // label n y = j}) :
        ∑ i, c (y.val i) = (↑(∑ i, w (x i)) : WithBot ℝ) := by
      rw [← flat n y.val x (y.property.trans hx.symm), WithBot.coe_sum]
    rw [funext same, soft_const, ← WithBot.coe_nsmul, ← WithBot.coe_add,
      WithBot.coe_le_coe, nsmul_eq_mul, EReal.coe_le_coe_iff,
      div_le_iff₀ (by positivity : 0 < (n : ℝ)), mul_comm r, Nat.card_eq_fintype_card]
  -- Test against real separators to include both infinite endpoints of EReal.
  constructor
  · intro h n hn j x hx
    by_contra! hgap
    obtain ⟨r, hz, hr⟩ := EReal.exists_between_coe_real hgap
    have bound : soft d c ≤ ↑r := embedBot_le.mp (h.trans hz.le)
    exact hr.not_ge ((fiber n hn j x hx r).mp ((test r).mp bound n hn j))
  · intro h
    by_contra! hgap
    obtain ⟨r, hz, hr⟩ := EReal.exists_between_coe_real hgap
    apply hr.not_ge
    rw [← embedBot_coe, embedBot_le]
    refine (test r).mpr fun n hn j => ?_
    rcases isEmpty_or_nonempty {y // label n y = j} with hempty | ⟨⟨x, hx⟩⟩
    · rw [soft_empty]
      exact bot_le
    exact (fiber n hn j x hx r).mpr ((h n hn j x hx).trans hz.le)

private lemma score_eq_of_type_eq (w : X → ℝ) {n : ℕ} {x y : Fin n → X}
    (h : wordType x = wordType y) : ∑ i, w (x i) = ∑ i, w (y i) := by
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  exact Fintype.sum_equiv σ _ _ fun i => congrArg w (hσ i).symm

lemma soft_le_iff_types [Fintype X] {d : ℝ} (hd : 0 ≤ d) (w : X → ℝ) {z : EReal} :
    embedBot (soft d (fun x => ↑(w x))) ≤ z ↔
      ∀ n : ℕ, 0 < n → ∀ (c : X → Fin (n + 1)) (x : Fin n → X), wordType x = c →
        ↑(((∑ i, w (x i)) + d * Real.log (Nat.card {y : Fin n → X // wordType y = c})) / n) ≤ z := by
  refine soft_le_iff_flat_fibers hd w (J := fun n => X → Fin (n + 1)) (fun _ => wordType)
    (fun _ _ _ => score_eq_of_type_eq w) ?_
  intro ε hε
  obtain ⟨n, hn, hc⟩ := ((eventually_gt_atTop 0).and (eventually_log_types X hd hε)).exists
  exact ⟨n, hn, by rwa [Nat.card_eq_fintype_card] at hc⟩

lemma soft_le_of_types [Fintype X] {d : ℝ} (hd : 0 ≤ d) (w : X → ℝ) {z : EReal}
    (h : ∀ (n : ℕ), 0 < n → ∀ (c : X → Fin (n+1)) (x : Fin n → X), wordType x = c →
      ↑(((∑ i, w (x i)) + d * Real.log (Nat.card {y : Fin n → X // wordType y = c})) / n) ≤ z) :
    embedBot (soft d (fun x => ↑(w x))) ≤ z :=
  (soft_le_iff_types hd w).mpr h

/-- Different histograms can give the same total score. Each attained score
needs just one trial, with all words of that score available as labels. -/
lemma soft_le_iff_score [Fintype X] {d : ℝ} (hd : 0 ≤ d) (w : X → ℝ) {z : EReal} :
    embedBot (soft d (fun x => ↑(w x))) ≤ z ↔
      ∀ n : ℕ, 0 < n → ∀ x : Fin n → X,
        ↑(((∑ i, w (x i)) + d * Real.log
          (Nat.card {y : Fin n → X // ∑ i, w (y i) = ∑ i, w (x i)})) / n) ≤ z := by
  let total (n : ℕ) (x : Fin n → X) := ∑ i, w (x i)
  have cost (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧
      d * Real.log (Fintype.card (Set.range (total n))) ≤ n * ε := by
    obtain ⟨n, hn, hc⟩ := ((eventually_gt_atTop 0).and (eventually_log_types X hd hε)).exists
    refine ⟨n, hn, ?_⟩
    cases isEmpty_or_nonempty (Set.range (total n)) with
    | inl empty =>
      rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
      positivity
    | inr nonempty =>
      -- Pick a representative for each score. Equal histograms force equal scores.
      have count : Fintype.card (Set.range (total n)) ≤ Fintype.card (X → Fin (n + 1)) := by
        refine Fintype.card_le_of_injective (fun t => wordType (Set.rangeSplitting (total n) t)) ?_
        intro a b hab
        apply Subtype.ext
        rw [← Set.apply_rangeSplitting (total n) a, ← Set.apply_rangeSplitting (total n) b]
        exact score_eq_of_type_eq w hab
      rw [Nat.card_eq_fintype_card] at hc
      exact (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by exact_mod_cast count)) hd).trans hc
  rw [soft_le_iff_flat_fibers hd w (fun n => Set.rangeFactorization (total n))
    (fun _ _ _ h => congrArg Subtype.val h) cost]
  constructor
  · intro h n hn x
    simpa only [Set.rangeFactorization_eq_rangeFactorization_iff, total] using h n hn _ x rfl
  · intro h n hn j x hx
    subst j
    simpa only [Set.rangeFactorization_eq_rangeFactorization_iff, total] using h n hn x

end OAI.NumberTheory.RankCircuits.ScoreSector

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) [DecidableEq S] (a b : S)

open Trial

private abbrev wireTrial (a b : S) [Finite X] {n : ℕ} [NeZero n] (w : X → ℝ) (r : ℝ)
    : Trial (Layout.wire a b X) where
  I := Fin n
  A := {x : Fin n → X // ∑ i, w (x i) = r} × {x : Fin n → X // ∑ i, w (x i) = r}
  M := Layout.wire a b _
  word p i := (p.1.val i, p.2.val i)
  loc i _ _ _ h :=
    ⟨fun e => congrArg (fun x => x.val i) (h.1 e), fun e => congrArg (fun x => x.val i) (h.2 e)⟩

lemma sector_wire [Fintype X] (w : X → ℝ) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) =
      embedBot (soft (W {a,b}) (fun x => ↑(w x))) := by
  have hs : ({a,b} : Finset S).Nonempty := by simp
  apply le_antisymm
  · have hw : (Layout.wire a b X).IsScore (fun p => w p.1) :=
      (Layout.isScore_atom a w).pull (Layout.local_fst _ _)
    rw [show wire X K = ∑ x, fun p => if p = (x,x) then 1 else 0 by
      funext ⟨x,y⟩; simp [wire, ite_and, eq_comm]]
    refine P.sector_sum_le_soft hs ?_ hw (fun x => ?_)
    · exact (Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))
    · rw [P.sector_delta hw, embedBot_coe]
  · refine (soft_le_iff_score (P.width_nonneg _ hs) w).mpr fun n hn x => ?_
    have : NeZero n := ⟨hn.ne'⟩
    let r := ∑ i, w (x i)
    let A := {y : Fin n → X // ∑ i, w (y i) = r}
    let z : A := ⟨x, rfl⟩
    have : Nonempty A := ⟨z⟩
    let t := wireTrial a b (n := n) w r
    have ht : t.Flat (fun p => w p.1) :=
      fun u v => u.1.property.trans v.1.property.symm
    have he : t.read (wire X K) = wire A K := by
      funext ⟨u,v⟩
      change (∏ i, wire X K (u.val i,v.val i)) = _
      by_cases e : u = v
      · subst v
        simp [wire]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (fun h => e (Subtype.ext h))
      simp only [wire, ite_eq_right e]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    have hz : t.read (wire X K) (z,z) ≠ 0 := by rw [he]; simp [wire]
    have hp : P.real t.M (t.read (wire X K)) = W {a,b} * Real.log (Nat.card A) := by
      rw [← WithBot.coe_eq_coe, ← P.val_eq_real _ (fun e => hz (congrFun e _)), he]
      exact P.val_wire a b A
    have hl := P.payoff_le_sector ht hz
    rw [payoff, hp, add_comm, show t.len = n from Fintype.card_fin n] at hl
    exact hl

lemma sector_wire_iSup (w : X → ℝ) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) =
      ⨆ s : Finset X, embedBot (soft (W {a,b}) (fun x : s => ↑(w x))) := by
  let f (s : Finset X) (p : ↥s × ↥s) : X × X := (p.1, p.2)
  have hf (s : Finset X) : (Layout.wire a b s).Local (Layout.wire a b X) (f s) :=
    fun _ _ _ h => ⟨fun e => congrArg Subtype.val (h.1 e), fun e => congrArg Subtype.val (h.2 e)⟩
  have he (s : Finset X) : (fun p => wire X K (f s p)) = wire s K := by
    funext p; simp [wire, f]
  apply le_antisymm
  · refine P.sector_le_of_cofinal fun t ht _ => ?_
    let s := ((ht.image Prod.fst).union (ht.image Prod.snd)).toFinset
    refine ⟨_, _, _, hf s, ?_, le_iSup_of_le s ?_⟩
    · intro p hp
      exact ⟨(⟨p.1, Set.Finite.mem_toFinset _ |>.mpr (.inl ⟨p,hp,rfl⟩)⟩,
        ⟨p.2, Set.Finite.mem_toFinset _ |>.mpr (.inr ⟨p,hp,rfl⟩)⟩), rfl⟩
    · rw [he]
      exact (P.sector_wire a b (fun x : s => w x)).le

  · refine iSup_le fun s => ?_
    rw [← P.sector_wire a b (fun x : s => w x), ← he]
    exact P.sector_pull_le (fun p => w p.1) _ (hf s)

lemma sector_wire_zero (w : X → ℝ) (hd : W {a,b} = 0) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) = ⨆ x, (w x : EReal) := by
  apply le_antisymm
  · rw [sector_wire_iSup, hd]
    refine iSup_le fun s => ?_
    by_contra! h
    obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real h
    apply hy'.not_ge
    rw [← embedBot_coe, embedBot_le, soft_zero]
    exact Finset.sup_le fun x _ =>
      WithBot.coe_le_coe.mpr (EReal.coe_le_coe_iff.mp ((le_iSup (fun x => (w x : EReal)) x).trans hy.le))
  · refine iSup_le fun x => ?_
    simpa [wire] using P.entry_le_sector (Layout.wire a b X) (fun p => w p.1)
      (T := wire X K) (x := (x,x)) (by simp [wire])

lemma sector_wire_le_iff (w : X → ℝ) (hd : 0 < W {a,b}) (y : ℝ) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) ≤ y ↔
      ∀ s : Finset X, ∑ x ∈ s, Real.exp (w x / W {a,b}) ≤ Real.exp (y / W {a,b}) := by
  rw [sector_wire_iSup, iSup_le_iff]
  refine forall_congr' fun s => ?_
  rw [← embedBot_coe, embedBot_le, ← scaleBot_le_scaleBot (inv_pos.mpr hd),
    ← expBot_le_expBot, expBot_soft hd.ne']
  simp only [scaleBot_coe, expBot_coe, div_eq_inv_mul]
  rw [Finset.sum_coe_sort s (fun x => Real.exp ((W {a,b})⁻¹ * w x))]

lemma sector_wire_log (hd : 0 < W {a,b}) {r : ℝ} (hr : 0 < r)
    (h : HasSum (fun x => Real.exp (w x / W {a,b})) r) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) = ↑(W {a,b} * Real.log r) := by
  apply le_antisymm
  · rw [P.sector_wire_le_iff a b _ hd, mul_div_cancel_left₀ _ hd.ne', Real.exp_log hr]
    exact fun s => sum_le_hasSum s (fun _ _ => (Real.exp_pos _).le) h
  · by_contra! hn
    obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real hn
    have hub := (P.sector_wire_le_iff a b w hd y).mp hy.le
    have hir := le_of_tendsto h (Eventually.of_forall hub)
    rw [← Real.log_le_iff_le_exp hr, le_div_iff₀ hd, mul_comm] at hir
    exact hy'.not_ge (EReal.coe_le_coe_iff.mpr hir)

lemma sector_wire_geometric {c : ℝ} (hc : 0 < c) :
    P.sector (Layout.wire a b ℕ) (fun p => -c * p.1) (wire ℕ K) =
      ↑(W {a,b} * -Real.log (1 - Real.exp (-c / W {a,b}))) := by
  rcases (P.width_nonneg {a,b} (by simp)).eq_or_lt with he | hd
  · rw [P.sector_wire_zero a b (fun x : ℕ => -c * x) he.symm, ← he, zero_mul]
    apply le_antisymm
    · exact iSup_le fun x => EReal.coe_le_coe_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _))

    · exact le_iSup_of_le 0 (by simp)
  · have he : Real.exp (-c / W {a,b}) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hd)
    rw [← Real.log_inv]
    refine P.sector_wire_log a b (w := fun x : ℕ => -c * x) hd
      (inv_pos.mpr (sub_pos.mpr he)) ?_
    refine (hasSum_geometric_of_lt_one (Real.exp_pos _).le he).congr_fun fun x => ?_
    rw [← Real.exp_nat_mul, mul_comm (-c), ← mul_div_assoc]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

-- Credit: part of the sector_wire upper bound proof (diagonal decomposition,
-- layout support) adapts val_wire_soft (seed OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum) for scored prices.
