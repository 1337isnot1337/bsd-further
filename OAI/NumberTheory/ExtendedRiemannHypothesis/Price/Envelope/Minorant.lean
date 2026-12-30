/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Hull
import OAI.NumberTheory.HeckeWeil.T.Extract.Minor

/-!
# Extracting a multiplicative minorant

Take the subadditive hull in exponential units and apply the shared extraction
theorem. Its contextual order law transfers pullback and kernel bounds.
Tensoring with a scalar on a singleton then gives the scalar rule.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence Tensor Filter
open OAI.NumberTheory.HeckeWeil.T
  (normOut normOut_nonneg normOut_add normOut_soft normOut_strictMono normOut_zero Book Shape Minor)

variable {K S X Y : Type} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice S v)

/-! ## Envelope -/

private def rate (w : ℝ) [Finite X] (L : Layout S X) : (X → K) → ℝ :=
  hull (fun T => normOut w (p.val L T))

private lemma rate_nonneg (w) [Finite X] (L : Layout S X) (T) :
    0 ≤ rate p w L T :=
  hull_nonneg (fun _ => normOut_nonneg ..) _

variable {w : ℝ} (hw : 0 < w)
include hw

section

variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}

private lemma rate_map (e : (X → K) →+ (Y → K))
    (h : ∀ T, p.val M (e T) ≤ p.val L T) (T : X → K) :
    rate p w M (e T) ≤ rate p w L T :=
  hull_map_le (fun _ => normOut_nonneg ..) (fun _ => normOut_nonneg ..) e
    (fun _ => (normOut_strictMono hw).monotone (h _)) T

private lemma rate_map_mul (e : (X → K) →+ (Y → K)) {a : WithBot ℝ}
    (h : ∀ T, p.val M (e T) ≤ a + p.val L T) (T : X → K) :
    rate p w M (e T) ≤ normOut w a * rate p w L T :=
  hull_map_le_mul (fun _ => normOut_nonneg ..) (fun _ => normOut_nonneg ..) e (normOut_nonneg ..)
    (fun _ => ((normOut_strictMono hw).monotone (h _)).trans_eq (normOut_add ..)) T

private lemma rate_pull {f : Y → X} (hf : M.Local L f) (T : X → K) :
    rate p w M (T ∘ f) ≤ rate p w L T :=
  rate_map p hw ⟨⟨fun T => T ∘ f, rfl⟩, fun _ _ => rfl⟩
    (fun T => p.val_pull_le T hf) T

private lemma rate_tmul (L : Layout S X) (M : Layout S Y) (T U) :
    rate p w (L.prod M) (tmul T U) ≤ rate p w L T * rate p w M U := by
  -- With U fixed, it suffices to pay the original cost for T.
  let e : (X → K) →+ (X × Y → K) :=
    ⟨⟨fun V => tmul V U, funext fun _ => zero_mul _⟩, fun _ _ => funext fun _ => add_mul ..⟩
  rw [mul_comm]
  refine hull_map_le_mul_of_bound (fun _ => normOut_nonneg ..) (fun _ => normOut_nonneg ..)
    e (rate_nonneg p w M U) (fun V => ?_) T
  -- Now take the hull in the other variable using multiplicativity of p.
  rw [mul_comm]
  exact rate_map_mul p hw
    ⟨⟨tmul V, funext fun _ => mul_zero _⟩, fun _ _ => funext fun _ => mul_add ..⟩
    (fun W => (p.val_tmul L M V W).le) U

end

omit hw in
private def book (w : ℝ) : Book S K := ⟨fun L T => scaleBot w (logBot (rate p w L T))⟩

private lemma book_val [Finite X] (L : Layout S X) (T) :
    normOut w ((book p w).val L T) = rate p w L T := by
  simp only [book, normOut, scaleBot_scaleBot, inv_mul_cancel₀ hw.ne',
    scaleBot_one, expBot_logBot (rate_nonneg ..)]

private lemma unit_rate : rate p w (Layout.subsingle S Unit) 1 = 1 := by
  let L := Layout.subsingle S Unit
  let T : Unit → K := fun _ => 1
  change hull (fun U => normOut w (p.val L U)) T = 1
  apply le_antisymm
  · exact (hull_le (fun _ => normOut_nonneg ..) _).trans_eq (by rw [p.val_one, normOut_zero])
  -- In any decomposition of the unit, at least one term has large enough entry.
  apply (hull_glb (fun _ => normOut_nonneg ..) _).2
  rintro _ ⟨I, _, U, h, rfl⟩
  have he := congrFun h ()
  rw [Finset.sum_apply] at he
  rcases isEmpty_or_nonempty I with he' | hn
  · simp [T] at he
  obtain ⟨i, -, hi⟩ := p.ultra.finset_image_add_of_nonempty
    (fun i => U i ()) Finset.univ_nonempty
  rw [he, show T () = 1 from rfl, map_one] at hi
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => normOut_nonneg ..) (Finset.mem_univ i))
  calc (1 : ℝ) = normOut w 0 := (normOut_zero w).symm
    _ ≤ normOut w (p.val L (U i)) :=
      (normOut_strictMono hw).monotone
        ((logBot_one.symm.trans_le (logBot_mono zero_le_one hi)).trans (p.entry_le_val ..))

private lemma shape : Shape (book p w) w where
  pos := hw
  soft := by
    intro X I _ _ L T
    rw [← (normOut_strictMono hw).le_iff_le, normOut_soft hw, book_val p hw]
    simp only [book_val p hw]
    exact hull_sum_le (fun _ => normOut_nonneg ..) ..
  unit := (normOut_strictMono hw).injective <| by
    rw [book_val p hw, unit_rate p hw, normOut_zero]
  pull f hf T := by
    rw [← (normOut_strictMono hw).le_iff_le, book_val p hw, book_val p hw]
    exact rate_pull p hw hf _
  submul := by
    intro X Y _ _ L M T U
    rw [← (normOut_strictMono hw).le_iff_le, normOut_add, book_val p hw, book_val p hw,
      book_val p hw]
    exact rate_tmul p hw L M T U

section

variable {p} {q : Book S K} (hq : Minor (book p w) w q)
include hq

private lemma q_le [Finite X] (L : Layout S X) (T) : q.val L T ≤ p.val L T := by
  apply (hq.le L T).trans
  rw [← (normOut_strictMono hw).le_iff_le, book_val p hw]
  exact hull_le (fun _ => normOut_nonneg ..) _

private lemma q_pull [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
    {f : Y → X} (hf : M.Local L f) (T : X → K) :
    q.val M (T ∘ f) ≤ q.val L T := by
  rw [← add_zero (q.val M (T ∘ f)), ← add_zero (q.val L T)]
  apply hq.lift
  intro Z _ N U
  rw [add_zero, add_zero, ← (normOut_strictMono hw).le_iff_le, book_val p hw, book_val p hw]
  exact rate_pull p hw ((hf.comp (M.local_fst N)).prod (M.local_snd N)) (tmul T U)

private lemma q_smul [Finite X] (L : Layout S X) (c : K) (T) :
    q.val L (c • T) = logBot (v c) + q.val L T := by
  -- Pull back the tensor product along x ↦ ((), x).
  let I := Layout.subsingle S Unit
  have upper (d : K) (U : X → K) : q.val L (d • U) ≤ logBot (v d) + q.val L U := by
    have h := q_pull hw hq ((L.local_const I ()).prod L.local_id) (tmul (fun _ => d) U)
    rw [hq.mul] at h
    have hd := (q_le hw hq I (fun _ => d)).trans_eq (p.val_const I d)
    exact h.trans (add_le_add hd le_rfl)
  refine le_antisymm (upper c T) ?_
  by_cases hc : c = 0
  · simp [hc]
  -- Scaling back by the inverse gives the reverse bound.
  have h := add_le_add (le_refl (logBot (v c))) (upper c⁻¹ (c • T))
  rwa [inv_smul_smul₀ hc, ← add_assoc, ← logBot_mul, ← map_mul, mul_inv_cancel₀ hc,
    map_one, logBot_one, zero_add] at h

private lemma q_eq_bot [Finite X] (L : Layout S X) (T) : q.val L T = ⊥ ↔ T = 0 := by
  refine ⟨fun h => funext fun x => ?_, ?_⟩
  · let I := Layout.subsingle S Unit
    have lower : q.val I (T x • 1) ≤ q.val L T := by
      rw [show T x • (1 : Unit → K) = T ∘ (fun _ : Unit => x) from funext fun _ => mul_one _]
      exact q_pull hw hq (I.local_const L x) T
    rw [q_smul hw hq, hq.unit, add_zero, h] at lower
    simpa using lower
  · rintro rfl
    exact HeckeWeil.T.Soft.zero hq.soft _

private lemma q_mono [Fintype X] [Finite Y] {L : Layout S X} {M : Layout S Y} {T U}
    {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    q.val M U ≤ q.val L T := by
  rw [← add_zero (q.val M U), ← add_zero (q.val L T)]
  apply hq.lift
  intro Z _ N V
  rw [add_zero, add_zero, ← (normOut_strictMono hw).le_iff_le, book_val p hw, book_val p hw]
  -- Tensor the contraction with the identity.
  let e : (X × Z → K) →+ (Y × Z → K) := {
    toFun A yz := ∑ x, A (x, yz.2) * f (x, yz.1)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  }
  rw [show tmul U V = e (tmul T V) from funext fun (y, z) => by
    rw [tmul_apply, h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..]
  apply rate_map p hw e
  intro A
  have hl : ((M.prod N).prod L).Local (L.prod M) (fun t => (t.2, t.1.1)) :=
    fun _ _ _ h => ⟨h.2, h.1.1⟩
  exact p.val_le_of_pull_contract L (fun t => (t.2, t.1.2)) _
    (fun _ _ _ h => ⟨h.2, h.1.2⟩) (hf.pull hl) (fun _ => hi _) (fun _ => rfl)

private def minorant (hw : 0 < w) (hq : Minor (book p w) w q) : FlexPrice S v where
  val := q.val
  ultra := p.ultra
  val_eq_bot := q_eq_bot hw hq _ _
  val_tmul := hq.mul
  val_smul L c T := by simpa using q_smul hw hq L c T
  mono_kernel hf hi h := q_mono hw hq hf (fun ⟨x, y⟩ => ColumnBound.true_iff.mp (hi x) y) h

end

/--
For a given target tensor, there is a flexible price minorizing
the original price throughout, satisfying the soft sum inequality at
the given `w > 0` (with no condition on placement). The resulting
price of the target can be realized asymptotically via the original
prices on summands, with any strict loss.
-/
public theorem exists_minorant [Finite X] (L : Layout S X) (T : X → K)
    : ∃ m : FlexPrice S v,
      (∀ {Y : Type} [Finite Y] (M : Layout S Y) (U), m.val M U ≤ p.val M U)
        ∧ (∀ {Y I : Type} [Finite Y] [Fintype I] (M : Layout S Y) (U : I → Y → K),
          m.val M (∑ i, U i) ≤ soft w (fun i => m.val M (U i)))
        ∧ ∀ b : WithBot ℝ,
          m.val L T < b
            → ∀ᶠ n : ℕ in atTop,
              ∃ (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → K),
                ∑ i, U i = tpow T n ∧ soft w (fun i => p.val (L.pow n) (U i)) < n • b := by
  obtain ⟨q, hq, hpin⟩ := (shape p hw).exists_minor L T
  refine ⟨minorant hw hq, fun M U => q_le hw hq M U, hq.soft, fun b hb => ?_⟩
  filter_upwards [hpin b hb] with n hn
  rw [← (normOut_strictMono hw).lt_iff_lt, book_val p hw, rate, hull] at hn
  obtain ⟨_, ⟨I, _, U, hU, rfl⟩, h⟩ := exists_lt_of_csInf_lt (offers_nonempty ..) hn
  refine ⟨I, inferInstance, U, hU, ?_⟩
  rwa [← (normOut_strictMono hw).lt_iff_lt, normOut_soft hw]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
