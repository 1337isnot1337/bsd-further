/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.SpectralSplit.Clean
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Optimizer

/-!
# Exhaustion for clean optimizers

A monotone valuation has nonnegative slopes but these need not be bounded
above. Selecting an interval between optimizers at a large strike n bounds
the slopes relevant to the quartet argument, and yields cleanliness with
bounded slopes as the only required input.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped Topology

variable {L : Type*} [RankLat L] {b d : Deg L ℝ} {s t : ℝ} {x y : L}

/--
The upper slope bound is needed only for increments from bottom and
to top.
-/
def Tame (b : Deg L ℝ) : Prop :=
  ∃ C : ℝ,
    0 ≤ C ∧ ∀ x, b.Reg x → b.deg x ≤ C * len x ∧ b.deg ⊤ - b.deg x ≤ C * (len (⊤ : L) - len x)

/-- Clamp the three members of a chain to a tame interval. Its optimizer
scores at most the ambient optimum, so only the three clamped scores need
to pass to the limit. -/
lemma clean_of_exhaust (h : d.Full) (hc : ContinuousOn d.deg {x | d.Reg x})
    {l u : ℕ → L} [hlu : ∀ i, Fact (l i ≤ u i)]
    (hl : ∀ i, d.Reg (l i)) (hu : ∀ i, d.Reg (u i))
    (tl : Tendsto l atTop (𝓝 ⊥)) (tu : Tendsto u atTop (𝓝 ⊤))
    (hs : ∀ i, Clean (d.interval (l i) (u i))) : Clean d := by
  intro t x y z hx hy hz hxy hyz
  let c i (w : L) : Icc (l i) (u i) :=
    ⟨(w ⊓ u i) ⊔ l i, le_sup_right, sup_le inf_le_right (hlu i).out⟩
  have tc (w : L) : Tendsto (fun i => (c i w).val) atTop (𝓝 w) := by
    simpa only [inf_top_eq, sup_bot_eq] using
      ((tendsto_const_nhds (x := w)).inf_nhds tu).sup_nhds tl
  have rc (i) {w} (hw : d.Reg w) : (d.interval (l i) (u i)).Reg (c i w) :=
    h.sup (h.inf hw (hu i)) (hl i)
  have mc i : Monotone (c i) := fun _ _ hab => sup_le_sup (inf_le_inf hab le_rfl) le_rfl
  have ts {w} (hw : d.Reg w) :
      Tendsto (fun i => d.score t (c i w)) atTop (𝓝 (d.score t w)) :=
    ((hc w hw).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tc w, .of_forall fun i => rc i hw⟩)).sub
        (tendsto_const_nhds.mul (tc w).len)
  refine le_of_tendsto' (((ts hx).sub (ts hy)).add (ts hz)) fun i => ?_
  have g := h.full_interval (hl i) (hu i)
  have he := hs i t (rc i hx) (rc i hy) (rc i hz) (mc i hxy) (mc i hyz)
  rw [← (g.hi_opt t).2, score_interval, score_interval, score_interval, score_interval,
    sub_sub_sub_cancel_right, ← add_sub_assoc, sub_le_sub_iff_right] at he
  exact he.trans (h.score_le_H t (g.hi_reg t))

/-- `x` maximizes at a large strike t, then `y` minimizes above `x` at
the same strike. The resulting interval has the bound t, and `y`
is close to top. -/
lemma Regular.exists_end (h : Regular b) (ht : 0 < t) (hx : b.Opt t x) :
    ∃ y, x ≤ y ∧ b.Reg y ∧ dist y ⊤ ≤ b.deg ⊤ / t ∧
      ∀ [Fact (x ≤ y)], Tame (b.interval x y) := by
  have : Fact (x ≤ ⊤) := ⟨le_top⟩
  have g := (h.full_twist false).full_interval hx.1 h.full.top
  let y := ((twist b false).interval x ⊤).hi (-t)
  have hy : b.Reg y := g.hi_reg _
  have hmin {z} (hz : b.Reg z) (hxz : x ≤ z) : b.score t y ≤ b.score t z := by
    have hm := (g.opt_iff.mp (g.hi_opt (-t))).2 ⟨z, hxz, le_top⟩ hz
    rwa [score_interval, score_interval, sub_le_sub_iff_right, score_neg, score_neg,
      neg_le_neg_iff] at hm
  refine ⟨y.val, y.property.1, hy, ?_, ?_⟩
  · have hm := hmin h.full.top le_top
    have hn := h.mono h.full.bot hy bot_le
    rw [h.full.deg_bot] at hn
    rw [dist_rank_of_le le_top, le_div_iff₀ ht]
    unfold Deg.score at hm
    linarith only [hm, hn]
  · intro inst
    refine ⟨t, ht.le, fun z hz => ⟨?_, ?_⟩⟩
    · rw [← sub_nonpos]
      change (b.interval x y).score t z ≤ 0
      rw [score_interval, sub_nonpos]
      exact (h.full.opt_iff.mp hx).2 _ hz
    · rw [mul_sub, ← sub_nonpos, sub_sub_sub_comm, sub_nonpos]
      change (b.interval x y).score t ⊤ ≤ (b.interval x y).score t z
      rw [score_interval, score_interval, sub_le_sub_iff_right]
      exact hmin hz z.property.1

/-- Reduction to intervals with the tame slope bound. -/
lemma Regular.of_tame (h : Regular b)
    (hs : ∀ {x y} [Fact (x ≤ y)], b.Reg x → b.Reg y →
      Tame (b.interval x y) → Sparkling (b.interval x y)) :
    Sparkling b := by
  have tn : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let l (n : ℕ) := b.hi (n+1)
  have hl n : b.Reg (l n) := h.full.hi_reg _
  have tl : Tendsto l atTop (𝓝 ⊥) := h.full.tendsto_hi.comp tn
  choose u hlu hu hd ht using fun n : ℕ => h.exists_end (by positivity) (h.full.hi_opt (n+1))
  have tu : Tendsto u atTop (𝓝 ⊤) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hd
      (tendsto_const_nhds.div_atTop tn))
  have (n : ℕ) : Fact (l n ≤ u n) := ⟨hlu n⟩
  have hg n := hs (hl n) (hu n) (ht n)
  refine ⟨h, clean_of_exhaust h.full h.continuous hl hu tl tu (fun n => (hg n).clean),
    clean_of_exhaust (h.full_twist false) (h.cont_twist false) hl hu tl tu ?_⟩
  intro n
  rw [← twist_interval]
  exact (hg n).clean_neg

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
