/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Marker.Score

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

namespace Sync

/-- Starting sparsity and precision scale. -/
@[trop_unfold] abbrev outer := Q 490

/-- Intermediate sparsity and precision scale. -/
@[trop_unfold] abbrev inner := Q 483

abbrev Heap := HFin horizonN

structure Regular (k : ℕˢ) (f : ScoreVec → ℝˢ) : Prop where
  approx : ∀ t : Heap ⟶ᵢ ScoreVec, ∃ g : Heap ⟶ᵢ ℝˢ,
    ∀ i, ScoreOK k outer (t i) → g i =ₐ[outer] f (t i)
  zero : f 0 =ₐ[outer] 0
  perm : ∀ r : HPerm Marker, (∀ i, i ∉ pool k → r i = i) →
    ∀ x, ScoreOK k outer x → f (reshuffle r x) =ₐ[outer] f x
  size : ∀ x, ScoreOK k outer x → (f x)^2 ≼ₐ[Q 466] 1 + voice x

/-- Combine disjoint scores. -/
def Push (k : ℕˢ) (a : ℝˢ) (f : ScoreVec → ℝˢ) : Prop :=
  ∀ x y, ScoreOK k a x → ScoreOK k a y → Apart x y → voice x + voice y ≤ a →
    f x + f y ≤ₐ[a] max (f (x+y)) (f (x-y))

variable {k : ℕˢ} {a : ℝˢ} {f : ScoreVec → ℝˢ}

-- Each coordinate can copy any coordinate of z with either sign.
-- Disjoint addition and subtraction preserve this family.
@[internal] private def signedCopies (z x : ScoreVec) : Prop :=
  ∀ i, ∃ j, |x i| = |z j|

private theorem copies_fit :
    (markerCount * 2) ^ markerCount ≤ horizonN := by
  have bound : (markerCount : ℝˢ) * (markerCount * 2) ≤ logHorizonCore := by
    trop [logHorizonCore_pos, toLogHorizonCore (i := 501) (by decide)]
  have fit : hexp ((markerCount : ℝˢ) * (markerCount * 2)) ≤ horizonN := by
    apply le_trans _ horizonH_bounds.1
    standardize with bound
    exact Real.exp_le_exp_of_le bound
  standardize with fit
  rw [Real.exp_nat_mul] at fit
  have le (r : ℝ) (hr : 0 ≤ r) (n : ℕ) : r ^ n ≤ Real.exp r ^ n := by
    apply pow_le_pow_left₀ hr
    linarith [Real.add_one_le_exp r]
  exact_mod_cast (le _ (by positivity) _).trans fit

private theorem list_copies (z : ScoreVec) :
    ∃ t : Heap ⟶ᵢ ScoreVec, ∀ x, signedCopies z x ↔ ∃ i, x = t i := by
  have fit := copies_fit
  standardize with fit
  exact enumerate z fit
where
  enumerate {n N : ℕ} (z : Fin n → ℝ) (fit : (n * 2) ^ n ≤ N) :
      ∃ t : Fin N → Fin n → ℝ, ∀ x : Fin n → ℝ,
        (∀ i, ∃ j, |x i| = |z j|) ↔ ∃ i, x = t i := by
    let eval (p : Fin n × Bool) := if p.2 then -z p.1 else z p.1
    obtain ⟨e⟩ : Nonempty ((Fin n → Fin n × Bool) ↪ Fin N) :=
      Function.Embedding.nonempty_of_card_le (by simpa using fit)
    letI : Nonempty (Fin n → Fin n × Bool) := ⟨fun i => (i, false)⟩
    -- Decode a sign and a source index independently at each coordinate.
    refine ⟨fun i j => eval (Function.invFun e i j), fun x => ?_⟩
    have coord (i : Fin n) : (∃ j, |x i| = |z j|) ↔ ∃ p, x i = eval p := by
      simp [abs_eq_abs, Prod.exists, Bool.exists_bool, eval]
    rw [← (Function.invFun_surjective e.injective).exists (p := fun p => x = fun j => eval (p j))]
    simp only [coord, funext_iff]
    exact Classical.skolem

private theorem get_peak (z : ScoreVec) (hz : ScoreOK k a z) (cap : a ≤ outer)
    (reg : Regular k f) (δ : ℝˢ) :
    ∃ x, ScoreOK k a x ∧ signedCopies z x ∧ ∀ y, ScoreOK k a y → signedCopies z y →
      f y - δ * voice y ≤ₐ[outer] f x - δ * voice x := by
  obtain ⟨t, cover⟩ := list_copies z
  obtain ⟨g, good⟩ := reg.approx t
  obtain ⟨n, hn⟩ := (cover z).mp (fun i => ⟨i, rfl⟩)
  have start : ScoreOK k a (t n) := hn ▸ hz
  have peak : ∃ i, ScoreOK k a (t i) ∧ ∀ j, ScoreOK k a (t j) →
      g j - δ * voice (t j) ≤ g i - δ * voice (t i) := by
    standardize with start
    exact aux _ _ start
  obtain ⟨i, hi, mx⟩ := peak
  refine ⟨t i, hi, (cover _).mpr ⟨i, rfl⟩, ?_⟩
  intro y hy copy
  obtain ⟨j, rfl⟩ := (cover y).mp copy
  trop only [mx j hy, good j (hy.mono cap), good i (hi.mono cap)]
where
  aux {I : Type} [Fintype I] {i : I} (P : I → Prop) (v : I → ℝ) (h : P i) :
      ∃ i, P i ∧ ∀ j, P j → v j ≤ v i :=
    Set.exists_max_image {i | P i} v (Set.toFinite _) ⟨i,h⟩

/-- Spend a sparsity margin to drive upper error down to tiny. -/
theorem amplify (hk : RetireOK k) (reg : Regular k f)
    (ha : 0 ≤ a) (cap : a ≤ outer) (h : Push k a f)
    (b : ℝˢ) (hb : Q 466 ≤ b)
    (δ : ℝˢ) (δ0 : 0 ≤ δ) (small : δ ≺ₐ[b] 1) (gap : 1 ≺ₐ[δ⁻¹] a)
    (δne : δ ≠ 0) :
    ∀ z, ScoreOK k b z → f z ≤ₐ[b] 0 := by
  intro z hz
  have ba : b ≤ a := by trop
  have hz' := hz.mono ba
  obtain ⟨x, hx, copy, mx⟩ := get_peak z hz' cap reg δ
  have peak : f z ≤ₐ[b] f x - δ * voice x := by
    trop only [mx z hz' (fun i => ⟨i, rfl⟩), hz.1, hb, ba, cap, small]
  -- The size bound leaves room for a disjoint copy at the maximum.
  have room : voice x + voice x ≤ a := by
    trop only [peak, reg.size x (hx.mono cap), reg.size z (hz'.mono cap), hz.1,
      δ0, δne, small, gap, hb, ha, cap]
  obtain ⟨r, off, apart⟩ := exists_apart_reshuffle x hk hx (room.trans (cap.trans (by trop)))
  let y := reshuffle r x
  have hy := hx.reshuffle r off
  have size : voice x + voice y ≤ a := by simpa [y] using room
  have both : signedCopies z (x + y) ∧ signedCopies z (x - y) := by
    unfold signedCopies
    rw [← forall_and]
    intro i
    rcases apart i with h | h
    · simpa [h, y] using copy (r⁻¹ i)
    · have zero : y i = 0 := h
      simpa [zero] using copy i
  -- Both penalties are at most twice the penalty at x.
  have bound (u : ScoreVec) (hu : ScoreOK k a u) (cu : signedCopies z u)
      (le : voice u ≤ voice x + voice y) :
      f u ≤ₐ[b] f x + δ * voice x := by
    unfold y at le
    rw [voice_reshuffle] at le
    trop only [mx u hu cu, mul_le_mul_of_nonneg_left le δ0, hb, ba, cap]
  have plus := bound _ (hx.add hy apart size) both.1 (voice_add ..)
  have minus := bound _ (hx.sub hy apart size) both.2 (voice_sub ..)
  trop only [h _ _ hx hy apart size, reg.perm r off x (hx.mono cap), peak, plus, minus, hb, ba, cap]

/-- A pure displacement deficit a, and a cross residual f.
We only need a on a single midpoint state, even to solve a generally
asymmetric cross problem. -/
structure PairTest (k : ℕˢ) (a f : ScoreVec → ℝˢ) : Prop where
  regA : Regular k a
  regF : Regular k f
  quadA : ∀ x y, ScoreOK k outer x → ScoreOK k outer y → Apart x y →
    voice x + voice y ≤ outer →
    2*(a x + a y) ≤ₐ[outer] a (x+y) + a (x-y)
  quadF : ∀ x y, ScoreOK k outer x → ScoreOK k outer y → Apart x y →
    voice x + voice y ≤ outer →
    2*f x ≤ₐ[outer] f (x+y) + f (x-y)
  even : ∀ x, ScoreOK k outer x →
    0 ≤ₐ[outer] f x + f (-x) ∧ f x + f (-x) ≤ₐ[outer] 4 * a x

theorem pair_tiny (hk : RetireOK k) {A : ScoreVec → ℝˢ}
    (h : PairTest k A f) (z : ScoreVec) (hz : ScoreOK k scoreBudget z) :
    f z =ₐ[scoreBudget] 0 := by
  have Ap : Push k outer A := fun x y hx hy d s => by
    trop [h.quadA x y hx hy d s]
  have Asmall := amplify hk h.regA (by trop) le_rfl Ap inner (by trop)
    (Q 485)⁻¹ (by trop) (by trop) (by trop) (by trop)
  have cap : inner ≤ outer := by trop
  have Fp : Push k inner f := by
    intro x y hx hy d s
    have both := hx.sub hy d s
    have odd := (h.even _ (both.mono cap)).2
    rw [neg_sub] at odd
    have u := h.quadF x y (hx.mono cap) (hy.mono cap) d (s.trans cap)
    have v := h.quadF y x (hy.mono cap) (hx.mono cap) d.symm (by rw [add_comm]; exact s.trans cap)
    rw [add_comm y x] at v
    trop only [u,v,odd,Asmall _ both]
  have Fsmall := amplify hk h.regF (by trop) cap Fp scoreBudget (by trop)
    (Q 478)⁻¹ (by trop) (by trop) (by trop) (by trop)
  trop only [Fsmall z hz,Fsmall (-z) hz.neg, (h.even z (hz.mono (by trop))).1]

end Sync
end OAI.NumberTheory.RankCircuits.Igneous
