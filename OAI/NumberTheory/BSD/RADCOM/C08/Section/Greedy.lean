/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

public section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Greedy
open Sheet OAI.NumberTheory.HeckeWeil.AR Set Filter

variable {C : Sheet} [C.Length] {r : C.Cut → ℝ → Prop}

/-- Closing the price relation. -/
def Limit (r : C.Cut → ℝ → Prop) (x : C.Cut) (c : ℝ) : Prop :=
  (x, c) ∈ closure {t : C.Cut × ℝ | r t.1 t.2}

structure Setup (top : C.Cut) (r : C.Cut → ℝ → Prop) (Pass : C.Cut → Prop) (H : ℝ) : Prop where
  full {c} : 0 ≤ c → r top c
  meet {x y c d} : r x c → r y d → r (x ⊓ y) (c + d)
  le {x c} : r x c → x ≤ top
  nonneg {x c} : r x c → 0 ≤ c
  lower {x c} : r x c → H - c ≤ len x
  pass_bot : Pass ⊥
  pass_le {x} : Pass x → x ≤ top
  upper {x c} : Limit r x c → Pass x → len x ≤ H
  pass {u y} (k : ℝ)
    : 0 < k → u ≤ top → Pass y → (∀ ⦃x c⦄, r x c → gap u x ≤ k * (c + gap y x)) → Pass u

lemma closed : IsClosed {t : C.Cut × ℝ | Limit r t.1 t.2} := isClosed_closure

variable {x y : C.Cut} {c d : ℝ}

lemma Limit.of (h : r x c) : Limit r x c := subset_closure h

lemma Limit.ind {P : C.Cut → ℝ → Prop} (h : Limit r x c)
    (hc : IsClosed {t : C.Cut × ℝ | P t.1 t.2})
    (hs : ∀ ⦃x c⦄, r x c → P x c) :
    P x c :=
  closure_minimal (fun _ h => hs h) hc h

variable [C.Complete]

private lemma minimal {P : C.Cut → Prop} (hc : IsClosed {x | P x}) (hx : P x) :
    ∃ u, Minimal P u := by
  have aux (s : Set C.Cut) (hs : s ⊆ {x | P x}) (ch : IsChain (· ≥ ·) s)
      (y : C.Cut) (hy : y ∈ s) : ∃ z, P z ∧ ∀ x ∈ s, z ≤ x := by
    have : Nonempty s := ⟨⟨y,hy⟩⟩
    have : IsCodirectedOrder s := ⟨directedOn_iff_directed.mp ch.directedOn⟩
    have glb := isGLB_csInf (s := s) ⟨y,hy⟩ (OrderBot.bddBelow s)
    exact ⟨_, hc.mem_of_tendsto
      (InfConvergenceClass.tendsto_coe_atBot_isGLB _ _ glb)
      (Eventually.of_forall fun x => hs x.2), fun _ h => glb.1 h⟩
  obtain ⟨u,_,h⟩ := zorn_ge_nonempty₀ {x | P x} aux x hx
  exact ⟨u,h⟩

namespace Setup
variable {t : C.Cut} {P : C.Cut → Prop} {H : ℝ} (s : Setup t r P H)
include s

private lemma limit_le (hx : Limit r x c) : x ≤ t :=
  hx.ind (P := fun x _ => x ≤ t) (isClosed_le continuous_fst continuous_const)
    (fun _ _ => s.le)

section
omit [C.Complete]

private lemma limit_nonneg (hx : Limit r x c) : 0 ≤ c :=
  hx.ind (P := fun _ c => 0 ≤ c) (isClosed_le continuous_const continuous_snd)
    (fun _ _ => s.nonneg)

private lemma limit_lower (hx : Limit r x c) : H - c ≤ len x :=
  hx.ind (P := fun x c => H - c ≤ len x)
    (isClosed_le (continuous_const.sub continuous_snd) (by fun_prop))
    (fun _ _ => s.lower)

private lemma limit_meet (hx : Limit r x c) (hy : r y d) :
    Limit r (x ⊓ y) (c + d) :=
  hx.ind (P := fun u p => Limit r (u ⊓ y) (p + d))
    (closed.preimage ((continuous_fst.inf continuous_const).prodMk
      (continuous_snd.add continuous_const)))
    (fun _ _ h => Limit.of (s.meet h hy))

end

private lemma limit_mono (hx : Limit r x c) (l : c ≤ d) : Limit r x d := by
  simpa [inf_eq_left.mpr (s.limit_le hx)] using
    s.limit_meet hx (s.full (sub_nonneg.mpr l))

/-- A passing cut can be approximated from one side by a passing cut in the
closed price relation. The price and the one-sided gap share one budget. -/
private lemma approximate (hy : P y) {ε : ℝ} (hε : 0 < ε) :
    ∃ u p, P u ∧ Limit r u p ∧ gap y u + p < ε := by
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (len t)
  let b := fun u => δ * (len t - len u) - gap y u
  have hb : Continuous b := by fun_prop
  obtain ⟨u,hu,mini⟩ := minimal (P := fun u => Limit r u (b u))
    (closed.preimage (continuous_id.prodMk hb))
    (Limit.of (s.full (by simp [b, gap_of_le (s.pass_le hy)])))
  have pu : P u := by
    apply s.pass δ⁻¹ (inv_pos.mpr hδ) (s.limit_le hu) hy
    intro x c hx
    by_contra! h
    rw [inv_mul_lt_iff₀ hδ, gap_eq u x] at h
    have cheap : b u + c ≤ b (u ⊓ x) := by
      have g := gap_inf_le y y u x
      rw [inf_idem] at g
      dsimp [b]
      linarith
    have lux := s.limit_mono (s.limit_meet hu hx) cheap
    rw [le_antisymm inf_le_left (mini lux inf_le_left), sub_self, mul_zero] at h
    exact not_lt_of_ge (add_nonneg (s.nonneg hx) (gap_nonneg ..)) h
  refine ⟨u, b u, pu, hu, ?_⟩
  dsimp [b]
  linarith only [small, mul_nonneg hδ.le u.len_nonneg]

/-- Every passing cut loses at most the price of a test. -/
private lemma gap_le (hy : P y) (hx : r x c) : gap y x ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, p, pu, hu, small⟩ := s.approximate hy hε
  have loss : gap u x ≤ p + c := by
    rw [gap_eq]
    linarith only [s.upper hu pu, s.limit_lower (s.limit_meet hu hx)]
  exact (gap_triangle y u x).trans (by linarith only [small, loss])

/-- Passing cuts are directed under joins. Their common price bounds persist
at the supremum and certify that it passes too. -/
private lemma greatest : ∃ x, IsGreatest {y | P y} x := by
  let S := {y | P y}
  have : Nonempty S := ⟨⟨⊥, s.pass_bot⟩⟩
  have : IsDirectedOrder S := by
    apply DirectedOn.isDirectedOrder
    intro u hu v hv
    refine ⟨u ⊔ v, ?_, le_sup_left, le_sup_right⟩
    apply s.pass 1 one_pos (sup_le (s.pass_le hu) (s.pass_le hv)) hv
    intro x c hx
    simpa only [sup_idem, one_mul] using
      (gap_sup_le u v x x).trans (add_le_add_left (s.gap_le hu hx) _)
  have lub := Cut.isLUB_sSup_bdd (s := S) ⟨t, fun _ hy => s.pass_le hy⟩
  refine ⟨sSup S, ?_, lub.1⟩
  apply s.pass 1 one_pos (lub.2 fun _ hy => s.pass_le hy) s.pass_bot
  intro x c hx
  rw [gap_of_le bot_le, add_zero, one_mul]
  have lim := SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ lub
  exact le_of_tendsto (lim.gap tendsto_const_nhds) (.of_forall fun u => s.gap_le u.2 hx)

/-- Every passing approximant lies below the greatest passing cut.
Its one-sided gap is therefore the full distance. -/
private lemma exactLimit (h : IsGreatest {y | P y} x) : Limit r x 0 := by
  refine (closed (r := r)).closure_subset (a := (x, 0)) ?_
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨u, p, pu, hu, small⟩ := s.approximate h.1 hε
  refine ⟨(u, p), hu, ?_⟩
  change max (dist x u) (dist (0 : ℝ) p) < ε
  rw [Cut.dist_eq, d1_eq, gap_of_le (h.2 pu), add_zero, Real.dist_eq,
    zero_sub, abs_neg, abs_of_nonneg (s.limit_nonneg hu)]
  exact (max_le_add_of_nonneg (gap_nonneg x u) (s.limit_nonneg hu)).trans_lt small

lemma solve : ∃ x, P x ∧ (∀ y, P y → y ≤ x) ∧ len x = H ∧ Limit r x 0 ∧
    ∀ ⦃y c⦄, r y c → gap x y ≤ c := by
  obtain ⟨x, h⟩ := s.greatest
  have hx := s.exactLimit h
  refine ⟨x, h.1, fun _ hy => h.2 hy, ?_, hx, fun _ _ => s.gap_le h.1⟩
  exact le_antisymm (s.upper hx h.1) (by simpa using s.limit_lower hx)

end Setup
end OAI.NumberTheory.BSD.RADCOM.C08.Greedy
