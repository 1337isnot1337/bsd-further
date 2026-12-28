/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Cover

/-!
## Changes of normalization and adding a probe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Lab
open OAI.NumberTheory.HeckeWeil.AR Real

universe u
variable {p : Param} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L] (X : Lab p ι L)

/-- Add a probe. -/
def kick (t : ℝ) (P : Lab p ι L) : Lab p ι L where
  x l := cadd (X.x l) (dil t (P.x l))
  cap l := (X.cap l).cadd ((P.cap l).dil _)

/-- Change normalization by score shifts. -/
def move (r c : ℝ) : Lab p ι L where
  x l := shift (X.x l) (log c / α p l - r)
  cap l := (X.cap l).shift _

lemma move_kick (t : ℝ) (P : Lab p ι L) (r c : ℝ) :
    (X.move r c).kick t P = (X.kick t P).move r c := by
  ext l
  exact cadd_shift_left ..

variable {X} {P Y : Lab p ι L} {D D' : CompleteSublattice L}

lemma Supported.mono (h : X.Supported D) (hD : D ≤ D') : X.Supported D' :=
  fun l => (h l).mono hD

lemma Supported.kick (h : X.Supported D) (hP : P.Supported D) (t : ℝ) :
    (X.kick t P).Supported D :=
  fun l => (h l).cadd ((hP l).dil _)

lemma Supported.move (h : X.Supported D) (r c : ℝ) : (X.move r c).Supported D :=
  fun l => (h l).shift _

lemma Covers.move (h : Y.Covers X) (r c : ℝ) : (Y.move r c).Covers (X.move r c) where
  root := congrArg (fun z => shift z _) h.root
  dom i j := shift_mono _ (h.dom i j)

variable (X) [Fintype ι]

lemma rebase (r : ℝ) {c : ℝ} (hc : 0 < c) :
    X.game.Rebase (X.move r c).game r c := by
  have e (l) (I : Seg L) :
      I.d ((X.move r c).μ l) = c * exp (-r * α p l) * I.d (X.μ l) := by
    unfold μ move
    rw [d_mass_shift _ (X.cap l),
      show α p l * (log c / α p l - r) = log c + -r * α p l by
        rw [mul_sub, mul_div_cancel₀ _ (α_ne p l)]; ring,
      exp_add, exp_log hc]
  refine ⟨hc, fun I => ?_, fun I => ?_⟩
  · rw [game_a, game_a, e]
    simp [div_eq_mul_inv]
  · rw [d_b, d_b, Finset.mul_expect]
    simp [e, div_eq_mul_inv]

/-- Raising the scores can only decrease the objective increment on each segment.
The root mass increment is antitone and the outgoing mass increment is monotone. -/
lemma d_obj_anti (h : ∀ l, X.x l ≤ Y.x l) (I : Seg L) (z : ℝ) :
    I.d (Y.game.obj z) ≤ I.d (X.game.obj z) := by
  rw [Game.d_obj, Game.d_obj, game_a, game_a, d_b, d_b]
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left
      (d_mass_anti (α_neg p).le (X.cap _) (Y.cap _) (h none) I) (exp_pos _).le
  · exact avg_le fun i => d_mass_mono (α_pos p i).le (X.cap _) (Y.cap _) (h (some i)) I

/-- If the scores of `Y` lie between the shifts of `X` by `-e` and `e`,
the band from `s` to `t` for `X` widens to a band from `s - e` to `t + e` for `Y`. -/
lemma band_of_bounds {I : Seg L} {s t e : ℝ} (b : X.game.Band I s t)
    (lo : ∀ l, shift (X.x l) (-e) ≤ Y.x l)
    (hi : ∀ l, Y.x l ≤ shift (X.x l) e) :
    Y.game.Band I (s - e) (t + e) := by
  constructor
  -- Moving the origin by e shifts every score by -e when the mass factor is one.
  · have lower (l) : (X.move e 1).x l ≤ Y.x l := by
      simpa [move] using lo l
    have opt := (X.rebase e one_pos).opt b.low
    refine (Game.opt_snd _ _).mpr fun x hx => ?_
    exact ((X.move e 1).d_obj_anti lower _ _).trans ((Game.opt_snd _ _).mp opt x hx)
  · have upper (l) : Y.x l ≤ (X.move (-e) 1).x l := by
      simpa [move] using hi l
    have opt := (X.rebase (-e) one_pos).opt b.high
    rw [sub_neg_eq_add] at opt
    refine (Game.opt_fst _ _).mpr fun x hx => ?_
    exact ((Game.opt_fst _ _).mp opt x hx).trans (Y.d_obj_anti upper _ _)

lemma band_kick {I : Seg L} {s u t M : ℝ} (b : X.game.Band I s u)
    (ht : 0 ≤ t) (h : ∀ l, InCap (-M) M (P.x l)) :
    (X.kick t P).game.Band I (s - t * M) (u + t * M) := by
  refine X.band_of_bounds b (fun l => ?_) (fun l => ?_)
  · rw [← cadd_anchor, ← mul_neg]
    exact cadd_mono le_rfl ((h l).dil ht).1
  · rw [← cadd_anchor]
    exact cadd_mono le_rfl ((h l).dil ht).2

lemma exists_band [Nonempty ι] (I : Seg L) : ∃ e : ℝ, X.game.Band I (-e) e := by
  choose l u h using X.cap
  obtain ⟨e, he⟩ := (Set.finite_range (fun i => max (-l i) (u i))).bddAbove
  have hm (i) := max_le_iff.mp (he (Set.mem_range_self i))
  refine ⟨e, ?_⟩
  simpa using (0 : Lab p ι L).band_of_bounds (Y := X) (e := e) (zero_band I)
    (fun i => (anchor_mono (neg_le.mp (hm i).1)).trans (h i).1)
    (fun i => (h i).2.trans (anchor_mono (hm i).2))

end OAI.NumberTheory.ShaFiniteness.Thermal.Lab
