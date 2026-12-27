/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Scaled
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsAdd

/-!
# An antipode on a reflected score grid

At each gap of the rounding grid, put the complement of the sampled
cut on the reflected gap. These are all the samples needed.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Book.Enc
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil AR Information Sheet

/-- Adjacent complementary cuts force the cone sum to have score zero. -/
private theorem reflected_sum_zero {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]
    (g h : Levels) (x y : X) (p : g.Supports x) (q : h.Supports y)
    (r : ∀ i : Fin g.n, ∃ j : Fin h.n, h j.castSucc = -g i.succ ∧ h j.succ = -g i.castSucc)
    (lo : h.lo = -g.hi) (hi : h.hi = -g.lo)
    (opp : ∀ i : Fin g.n, IsCompl (cut x (g i.succ)) (cut y (-g i.castSucc))) :
    cadd x y = 0 := by
  -- Ascend the complementary cuts, picking up one layer at a time.
  have lower (i : Fin (g.n + 1)) : cut y (-g i) ≤ cut (cadd x y) 0 := by
    induction i using Fin.induction with
    | zero =>
      rw [g.val_zero]
      simpa [p.lo le_rfl] using inf_le_cut_cadd x y g.lo (-g.lo)
    | succ i ih =>
      have l := antitone_cut y (neg_le_neg (g.lt_succ i).le)
      rw [← top_inf_eq (cut y (-g i.succ)), ← (opp i).symm.sup_eq_top, sup_inf_assoc_of_le _ l]
      exact sup_le ih (by simpa using inf_le_cut_cadd x y (g i.succ) (-g i.succ))
  apply cut_ext
  intro t
  rw [cut_zero]
  split_ifs with ht
  · have k := lower (Fin.last _)
    rw [g.val_last, ← lo, q.lo le_rfl] at k
    exact top_unique (k.trans (antitone_cut _ ht))
  -- At a positive score each intersection lies in a complementary pair.
  rw [p.cut_cadd]
  refine bot_unique (iSup_le fun i => ?_)
  cases i using Fin.cases with
  | zero => rw [g.val_zero, q.hi (by rw [hi]; linarith), inf_bot_eq]
  | succ i =>
    obtain ⟨j, l, u⟩ := r i
    refine le_trans (inf_le_inf_left _ ?_) (opp i).disjoint.le_bot
    rcases le_total (t - g i.succ) (-g i.castSucc) with a | a
    · rw [← u]
      exact (q.gap j (by rw [l]; linarith) (a.trans u.ge)).le
    exact antitone_cut _ a

public theorem antipode {W : Coh} [W.Metric] [BackAPI] {K : W.Book} [Laws K] {α γ : Type}
    (e : K.Enc α) (q : Param) {r : α → γ} (hr : Uniform r) (g : Levels) :
    ∃ y, W.TestF e.box y ∧
      (e.scaled q r).rnd g + y = (W.H e.box).anchor 0 := by
  obtain ⟨Y, m, k⟩ := e.compl_scaled q hr
  let X := W.H e.box
  let x := (e.scaled q r).valAt X
  let h : Levels := ⟨g.n, fun i => -g i.rev,
    fun _ _ l => neg_lt_neg (g.strictMono (Fin.rev_lt_rev.mpr l))⟩
  let f (i : Fin g.n) : NC X := ⟨Y (g i.rev.succ), le_sup_right.trans (k _).2.2.le⟩
  have a : Antitone f := fun _ _ l =>
    m (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr (Fin.rev_le_rev.mpr l)))
  let y : F (NC X) := h.flag f
  have s := h.supports_flag (X := F (NC X)) f
  have opp (i : Fin g.n) : IsCompl (cut (g.round x) (g i.succ)) (cut y (-g i.castSucc)) := by
    have d : h i.rev.succ = -g i.castSucc := by simp [h, Fin.rev_succ]
    rw [← d, h.cut_flag a, g.cut_round]
    have b := (k (g i.succ)).2
    rw [NFlag.cut_at X (e.host_scaled q r)] at b
    simp only [f, Fin.rev_rev]
    exact ⟨disjoint_iff.mpr (NC.ext b.1.eq_bot), codisjoint_iff.mpr (NC.ext b.2)⟩
  have eq := reflected_sum_zero g h _ _ (g.supports_round x) s
    (fun i => ⟨i.rev, by simp [h, Fin.rev_castSucc], by simp [h, Fin.rev_succ]⟩)
    (by simp [h, Levels.lo]) (by simp [h, Levels.hi]) opp
  -- The rounded flag is centered. Translate its opposite by the same amount in reverse.
  refine ⟨⟨X, shift y (len (g.round x))⟩, ⟨⟨rfl, fun t => ?_⟩, s.simple.shift _⟩, ?_⟩
  · change W.Free _ (cut (shift y _) t).val
    rw [cut_shift]
    have n := e.register.neutral
    refine s.cases_cut (P := fun u : NC X => W.Free e.box u.val) n.free_full n.free_bot ?_ _
    intro i
    rw [h.cut_flag a]
    exact (k _).1
  · have hx : (e.scaled q r).host = X := e.host_scaled q r
    flag_at X
    rw [NFlag.valAt_rnd hx, C14.Rounding.rnd, C14.Rounding.center, cadd_shift, eq,
      neg_add_cancel, shift_zero, anchor_zero]

end OAI.NumberTheory.BSD.RADCOM.Coh.Book.Enc
