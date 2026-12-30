/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.SelectScore
import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Score
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Bipartite

/-!

# Dense frame selection

A product-weight argument meets the test requirements and moment
bounds uniform in the number of columns. For each stage we enumerate a
dense family of candidate columns inside the requested dense set. An
ultrafilter on the resulting countable set of pairs (stage, candidate)
lets us impose every real test, a finite family at a time.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ}

variable {l : ℕ}

section

variable {A : Arena κ}

namespace Arena

variable (A)

/-- Entry statistic (also accounts for the norm). -/
def stat (j) (v) := A.moment j v + ‖v‖ ^ 2

/-- Weight for a finite list of moment bounds. -/
def weight (a : ℕ → ℝ) (k : ℕ) (v) :=
  max (1 - ∑ j ∈ Finset.range k, a j * A.stat j v) 0

theorem weight_nn (a k v) : 0 ≤ A.weight a k v := le_max_right ..

variable [A.Valid]

theorem stat_nn (j v) : 0 ≤ A.stat j v := add_nonneg (moment_nonneg ..) (sq_nonneg _)

@[fun_prop] theorem ple_stat (j) : Pleasant (A.stat j) := by unfold stat; fun_prop

@[fun_prop] theorem cont_stat (j) : Continuous (A.stat j) :=
  (cont_moment _).add (by fun_prop)

@[fun_prop] theorem ple_weight (a k) : Pleasant (A.weight a k) := by unfold weight; fun_prop

@[fun_prop] theorem cont_weight (a k) : Continuous (A.weight a k) := by unfold weight; fun_prop

theorem weight_le {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (k v) : A.weight a k v ≤ 1 :=
  max_le (sub_le_self _ (Finset.sum_nonneg fun j _ =>
    mul_nonneg (ha j).le (A.stat_nn ..))) zero_le_one

theorem of_weight {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) {k v}
    (h : A.weight a k v ≠ 0) {j} (hj : j < k) :
    A.stat j v ≤ 1 / a j := by
  by_contra! hn
  apply h
  have hone : 1 ≤ a j * A.stat j v := by
    rw [mul_comm]; exact (div_le_iff₀ (ha j)).mp hn.le
  exact max_eq_right (sub_nonpos.mpr (hone.trans <|
    Finset.single_le_sum (f := fun i => a i * A.stat i v)
      (fun i _ => mul_nonneg (ha i).le (A.stat_nn ..)) (Finset.mem_range.mpr hj)))

end Arena

namespace Shape

variable {m : ℕ} (p : Shape A m)

/-- Product weight across entries. -/
def mass (a : ℕ → ℝ) (k : ℕ) (w : Col m l) :=
  ∏ x, ∏ y, A.weight a k (p.entry w x y)

@[fun_prop] theorem ple_entry (x y : Fin l) : Pleasant (fun w => p.entry w x y) := by
  unfold entry; fun_prop

@[fun_prop] theorem cont_entry (x y : Fin l) : Continuous (fun w => p.entry w x y) :=
  Fast.cont_bilin _ (by fun_prop) (by fun_prop)

variable [A.Valid]

@[fun_prop] theorem ple_mass (a k) : Pleasant (p.mass (l := l) a k) := by
  unfold mass; fun_prop

@[fun_prop] theorem cont_mass (a k) : Continuous (p.mass (l := l) a k) := by
  unfold mass; fun_prop

theorem mass_le {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (k) (w : Col m l) :
    p.mass a k w ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => A.weight_nn ..)
    (fun _ _ => Finset.prod_le_one₀ (fun _ _ => A.weight_nn ..) (fun _ _ => A.weight_le ha ..))

theorem of_mass {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) {k} {w : Col m l}
    (h : 0 < p.mass a k w) (x y) {j} (hj : j < k) :
    A.stat j (p.entry w x y) ≤ 1 / a j := by
  have := h.ne'
  simp only [mass, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at this
  exact A.of_weight ha (this x y) hj

theorem avg_mass (l : ℕ) {a : ℕ → ℝ} {k}
    (h : ∑ j ∈ Finset.range k, a j * (p.M j + p.S) ≤ 1/2) :
    (1/2 : ℝ)^(l*l) ≤ avg (gauss (Col m l)) (p.mass a k) := by
  have hl : 1/2 ≤ avg (gauss _) (fun z => A.weight a k (p.c z)) := by
    have hh := amono (gauss _) (fun z =>
      show 1 - (∑ j ∈ Finset.range k, a j * A.stat j (p.c z)) ≤ A.weight a k (p.c z)
        from le_max_left ..)
    simp only [Arena.stat, avg_pull] at hh
    unfold M S at h
    linarith
  exact (pow_le_pow_left₀ (by norm_num) hl _).trans
    (bipartite (by fun_prop) (fun z => A.weight_nn a k (p.c z)) l l)

end Shape

namespace Plan

variable {m : ℕ} (p : Plan A m)
  (α : ℝ) (a : ℕ → ℝ) (k : ℕ) (s : Finset (Test l))

/-- Positivity of reward is an open finite requirement. -/
def reward (w : Col m l) :=
  p.mass a k w - ((k : ℝ) + 1) * ∑ q ∈ s, p.cost α q w

theorem reward_send (w) :
    (Plan.init A p.h).reward α a k s (p.send w) = p.reward α a k s w := by
  simp only [reward, p.cost_send]
  rfl

variable [A.Valid]

@[fun_prop] theorem ple_reward : Pleasant (p.reward α a k s) := by
  unfold reward; fun_prop

@[fun_prop] theorem cont_reward : Continuous (p.reward α a k s) := by
  unfold reward; fun_prop

theorem select {f : ℕ → Col A.r l} (ht : DenseRange f)
    (h : 0 < avg (gauss _) (p.reward α a k s)) :
    ∃ j, 0 < (Plan.init A p.h).reward α a k s (f j) := by
  obtain ⟨w, hw⟩ : ∃ w, 0 < p.reward α a k s w := by
    by_contra! hn
    have hh := amono (gauss _) hn
    rw [avg_const] at hh
    exact h.not_ge hh
  exact ht.exists_mem_open
    (isOpen_lt continuous_const ((Plan.init A p.h).cont_reward α a k s))
    ⟨p.send w, by simpa only [Set.mem_ofPred_eq, p.reward_send] using hw⟩

variable {p α a k s}

omit [A.Valid] in
theorem mass_pos {w} (h : 0 < p.reward α a k s w) : 0 < p.mass a k w := by
  rw [reward, sub_pos] at h
  exact lt_of_le_of_lt (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => p.cost_nn ..)) h

theorem cost_le (ha : ∀ j, 0 < a j) {w} (h : 0 < p.reward α a k s w)
    {q} (hq : q ∈ s) :
    ((k : ℝ) + 1) * p.cost α q w ≤ 1 := by
  rw [reward, sub_pos] at h
  refine le_trans ?_ (h.le.trans (p.mass_le ha k w))
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => p.cost α j w)
      (fun _ _ => p.cost_nn ..) hq) (by positivity)

end Plan

end

variable {u : Line} {A : ℕ → Arena κ} [∀ n, (A n).Valid]
  {m : ℕ → ℕ} {p : Plans A m}

namespace Ready

variable (h : Ready u p)
include h

/-- Coefficients allowing finite selection. -/
theorem coefficients :
    ∃ a : ℕ → ℝ, (∀ j, 0 < a j) ∧
      ∀ (l k : ℕ) (s : Finset (Test l)), ∀ᶠ n in u.l,
        0 < avg (gauss _) ((p n).reward (p.alpha u) a k s) := by
  have hb (j : ℕ) : u.g (fun n => (p n).M j + (p n).S) ≼ 1 := by
    gtrop u [h.moment j, h.S]
  obtain ⟨a,ha,hm⟩ := u.weights hb (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨a,ha,fun l k s => ?_⟩
  have hc : u.g (fun n => ∑ q ∈ s, avg (gauss _) ((p n).cost (p.alpha u) q)) ≺ 1 := by
    rw [Line.g_sum]
    exact Line.sum_much fun q _ => h.cost q
  let b := (1/2 : ℝ)^(l*l)
  have hb : 0 < b := by unfold b; positivity
  have hw : ∀ᶠ n in u.l, b ≤ avg (gauss (Col (m n) l)) ((p n).mass a k) :=
    (hm k).mono fun n hn => (p n).avg_mass l hn
  apply u.lt_iff.mp
  unfold Plan.reward
  gtrop u [hb, hw, hc] with [avg_pull]

end Ready

/--
All finite test requirements can be imposed on a single sequence.
The ultrafilter on finite lists need not itself have countable support.
Push it forward along the code for the chosen stage and candidate, so the
output is again on ℕ.
-/
private theorem choose_line {ι : Type} (P : ℕ → ι → ℕ → ℕ → Prop)
    (sat : ∀ k (s : Finset ι), ∃ n ≥ k, ∃ j, ∀ r ≤ k, ∀ i ∈ s, P r i n j) :
    ∃ v : Line, ∀ r i, ∀ᶠ z in v.l, P r i z.unpair.1 z.unpair.2 := by
  classical
  let U := Ultrafilter.of (atTop : Filter (ℕ × Finset ι))
  choose n hn j hj using fun x : ℕ × Finset ι => sat x.1 x.2
  let code x := Nat.pair (n x) (j x)
  have above (r : ℕ) (s : Finset ι) : ∀ᶠ x in U, (r,s) ≤ x :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  have top : (U.map code : Filter ℕ) ≤ atTop := by
    rw [Ultrafilter.coe_map]
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [above r ∅] with x hx
    exact hx.1.trans ((hn x).trans (Nat.left_le_pair ..))
  refine ⟨⟨U.map code, top⟩, fun r i => ?_⟩
  change ∀ᶠ x in U, P r i (code x).unpair.1 (code x).unpair.2
  simp only [code, Nat.unpair_pair]
  filter_upwards [above r {i}] with x hx
  exact hj x r hx.1 i (hx.2 (Finset.mem_singleton_self _))

theorem Ready.select (h : Ready u p) :
    ∃ M : ℕ → ℝ,
      ∀ (l : ℕ) (T : (n : ℕ) → Set (Col (A n).r l)), (∀ n, Dense (T n)) →
      ∃ (v : Ultrafilter ℕ) (f : ℕ → ℕ), (v : Filter ℕ) ≤ atTop ∧
        ∃ (W : ∀ n, Col (A (f n)).r l), (∀ n, W n ∈ T (f n)) ∧
          Output v (A ∘ f) (p.alpha u) M (fun n => (p (f n)).h) W := by
  classical
  obtain ⟨a,ha,hpos⟩ := h.coefficients
  refine ⟨fun j => 1 / a j, fun l T hT => ?_⟩
  have hne (n) : Nonempty (T n) := (hT n).nonempty.to_subtype
  let w (n j : ℕ) := (TopologicalSpace.denseSeq (T n) j).1
  have hd (n) : DenseRange (w n) :=
    (hT n).denseRange_val.comp (TopologicalSpace.denseRange_denseSeq _) continuous_subtype_val
  let b (n) := Plan.init (A n) (p n).h
  let P (r : ℕ) (q : Test l) (n j : ℕ) :=
    ((r : ℝ) + 1) * (b n).cost (p.alpha u) q (w n j) ≤ 1 ∧
    ∀ x y, (A n).stat r ((b n).entry (w n j) x y) ≤ 1 / a r
  have sat (k : ℕ) (s : Finset (Test l)) :
      ∃ n ≥ k, ∃ j, ∀ r ≤ k, ∀ q ∈ s, P r q n j := by
    obtain ⟨n,hn,hp⟩ := (((eventually_ge_atTop k).filter_mono u.top).and
      (hpos l (k+1) s)).exists
    obtain ⟨j,hj⟩ := (p n).select _ _ _ _ (hd n) hp
    refine ⟨n, hn, j, fun r hr q hq => ⟨?_, fun x y =>
      (b n).of_mass ha (Plan.mass_pos hj) x y (Nat.lt_succ_of_le hr)⟩⟩
    refine le_trans ?_ (Plan.cost_le ha hj hq)
    exact mul_le_mul_of_nonneg_right
      (add_le_add (by exact_mod_cast Nat.le_succ_of_le hr) le_rfl) ((b n).cost_nn ..)
  obtain ⟨v,hv⟩ := choose_line P sat
  let f (z : ℕ) := z.unpair.1
  let W z := w (f z) z.unpair.2
  have small (q : Test l) : v.g (fun z => (b (f z)).cost (p.alpha u) q (W z)) ≺ 1 := by
    apply v.small (fun _ => Plan.cost_nn ..)
    rw [← v.c_zero, Line.c, v.ale_iff]
    intro ε hε
    obtain ⟨r, hr⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)).exists
    filter_upwards [hv r q] with z hz
    rw [zero_add]
    exact lt_of_le_of_lt ((le_div_iff₀' (by positivity)).mpr hz.1) hr
  have stat (r x y) : ∀ᶠ z in v.l, (A (f z)).stat r ((b (f z)).entry (W z) x y) ≤ 1 / a r :=
    (hv r (false,false,0,0)).mono fun _ hz => hz.2 x y
  have bound (s) : v.g (fun z => ‖(b (f z)).c (eval (W z) s)‖) ≼ 1 := by
    refine v.bdd_of_le (fun _ => norm_nonneg _) (fun z => (b (f z)).c_eval_le (W z) s) ?_
    rw [Line.g_sum]
    refine Line.sum_bound fun x _ => ?_
    rw [Line.g_sum]
    refine Line.sum_bound fun y _ => ?_
    gtrop v [stat 0 x y, fun z => moment_nonneg 0 ((b (f z)).entry (W z) x y)]
      with [Arena.stat]
  have cov (i j s t) :
      v.g (fun z => (b (f z)).H i j (eval (W z) s) (eval (W z) t)) ≈ᵢ
        v.c (targetCov κ (p.alpha u) i j s t) := by
    gtrop v [small (i,j,s,t)] with [Plan.cost]
  refine ⟨v.ul, f, v.top, W, fun z => (TopologicalSpace.denseSeq (T (f z)) z.unpair.2).2,
    fun s => v.upper (bound s), ?_, ?_, ?_, fun i j s t => v.limit_iff.mp (cov i j s t), ?_⟩
  · intro i s
    apply v.upper
    change v.g (fun z => ‖(b (f z)).g i (eval (W z) s)‖) ≼ 1
    gtrop v [bound s, cov i i s s] with [Plan.H, real_inner_self_eq_norm_sq]
  · exact fun r x y =>
      (stat r x y).mono fun _ hz => (le_add_of_nonneg_right (sq_nonneg _)).trans hz
  · intro i j s t
    apply v.much_iff.mp
    change v.g (fun z => (b (f z)).err i j (eval (W z) s) (eval (W z) t)) ≺ 1
    gtrop v [small (i,j,s,t)] with [Plan.cost]
  · intro i s
    apply v.much_iff.mp
    change v.g (fun z => dist ((b (f z)).G i (eval (W z) s))
      ((b (f z)).center i (eval (W z) s))) ≺ 1
    gtrop v [small (i,i,s,s)] with [Plan.cost]

end OAI.NumberTheory.BSD.RADCOM.Frames
