/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Geometry
import OAI.NumberTheory.BSD.RADCOM.C10.Var.ConeDrop

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.PP
open Filter Topology

variable {I : Type} [Finite I] {P : Pins I}

/-- Edge relation adding pins and preserving desk positivity. -/
structure Edge (c d : Ctx P) : Prop where
  pos : d.P.base.PosDef
  witness
    : ∃ (J : Type) (_ : Fintype J) (R : Pins J) (α : R.J ↪ ℕ) (f : J ↪ c.I)
        (k : c.toDesk.Adds d.toDesk f R α),
      c.incl.trans k.toPinEmb = d.incl

/-- Invariant observable. -/
structure Invariant (F : Ctx P → ℝ) : Prop where
  iso {c d : Ctx P} (e : c.Iso d) : F d = F c
  prod
    {a : Desk} {c d : Ctx P} (k : Desk.Sum a c.toDesk d.toDesk)
    (h : c.incl.trans k.right.toPinEmb = d.incl) (ha : a.P.base.PosDef)
    : F d = F c
  anti {c d : Ctx P} (e : Edge c d) : F d ≤ F c

/-- Control by an LL observable of displayed covariance. -/
def Controlled (F : Ctx P → ℝ) : Prop :=
  ∃ g : HMat I → ℝ,
    LocallyLipschitz g ∧ ∀ c d, Edge c d → F c - F d ≤ g (c.seen c.incl.anc) - g (d.seen d.incl.anc)

/-- Descent to legal covariances (on weighing contexts). -/
def Reads (F : Ctx P → ℝ) (f : HMat I → ℝ) : Prop :=
  ∀ ⦃c : Ctx P⦄ ⦃X⦄, c.Weighs X → P.Legal X → F c = f X

theorem Edge.pos_left {c d : Ctx P} (e : Edge c d) : c.P.base.PosDef :=
  let ⟨_, _, _, _, _, k, _⟩ := e.witness
  k.base_pos e.pos

variable {F G : Ctx P → ℝ}

namespace Controlled

theorem of_le (h : Controlled G) (hle : ∀ c d, Edge c d → F c - F d ≤ G c - G d) : Controlled F :=
  let ⟨g, hl, hb⟩ := h
  ⟨g, hl, fun c d e => (hle c d e).trans (hb c d e)⟩

theorem summand {H : Ctx P → ℝ} (h : Controlled H) (he : ∀ c, F c + G c = H c) (hg : Invariant G)
    : Controlled F :=
  h.of_le fun c d e => by rw [← he, ← he]; linarith [hg.anti e]

theorem add (h : Controlled F) (h' : Controlled G) : Controlled (fun c => F c + G c) :=
  let ⟨f, hf, hf'⟩ := h
  let ⟨g, hg, hg'⟩ := h'
  ⟨
    fun X => f X + g X,
    hf.add hg,
    fun c d e => by
      rw [add_sub_add_comm, add_sub_add_comm (f _)]
      exact add_le_add (hf' c d e) (hg' c d e)
  ⟩

theorem mul {t : ℝ} (h : Controlled F) (ht : 0 ≤ t) (he : ∀ c, G c = F c * t) : Controlled G := by
  obtain ⟨f, hf, hf'⟩ := h
  refine ⟨fun X => f X * t, ((ContinuousLinearMap.id ℝ ℝ).smulRight t).lipschitzWith.locallyLipschitz.comp hf,
    fun c d e => ?_⟩
  rw [he, he, ← sub_mul, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (hf' c d e) ht

end Controlled

/-! ## Local Lipschitz continuity from comparable control -/

/-- On legal pairs, antitonicity identifies distance with the observable drop. -/
theorem locallyLipschitz_control
    {f g : HMat I → ℝ} (ha : AntitoneOn f {X | P.Legal X}) (hg : LocallyLipschitz g)
    (h : ∀ X Y, P.Legal X → X ≤ Y → f X - f Y ≤ g X - g Y)
    : LocallyLipschitzOn {X | P.Legal X} f := by
  refine LipAt.locallyLipschitzOn fun Z (hz : P.Legal Z) => ?_
  apply ConeDrop.lipAt_of_psd_drop (P.isOpen_legal.mem_nhds hz) hg.lipAt
  intro X hx Y hy hXY
  have hle : X ≤ Y := sub_nonneg.mp hXY
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ha hx hy hle))]
  exact h X Y hx hle

/-! ## Diamond criterion for uniqueness -/

/-- Two contexts with a common extension, at the covariance of the second. -/
def Join (c d : Ctx P) : Prop := ∃ z, Edge c z ∧ Edge d z ∧ z.seen z.incl.anc = d.seen d.incl.anc

theorem diamond_unique
    (hi : Invariant F) (hc : Controlled F)
    {c d : Ctx P} {X : HMat I} (h₁ : c.seen c.incl.anc = X) (h₂ : d.seen d.incl.anc = X)
    (h : ∀ Y : HMat I, (Y - X).PosDef → ∃ b : Ctx P, b.seen b.incl.anc = Y ∧ Join c b ∧ Join d b)
    : F c = F d := by
  obtain ⟨g, hl, hg⟩ := hc
  have aux
      {a b : Ctx P} (ha : a.seen a.incl.anc = X) {Y} (hb : b.seen b.incl.anc = Y) (j : Join a b)
      : F b ≤ F a ∧ F a - F b ≤ g X - g Y := by
    obtain ⟨z, ea, eb, hz⟩ := j
    have := hg _ _ eb
    rw [hz, sub_self] at this
    rw [le_antisymm (sub_nonpos.mp this) (hi.anti eb)]
    exact ⟨hi.anti ea, by simpa only [ha, hz, hb] using hg _ _ ea⟩
  let p (t : ℝ) := X + t • (1 : HMat I)
  have ht : Tendsto (fun t => g X - g (p t)) (𝓝[>] 0) (𝓝 0) := by
    have hp : Continuous p := by unfold p; fun_prop
    have hc' : Continuous fun t => g X - g (p t) := continuous_const.sub (hl.continuous.comp hp)
    simpa [ContinuousWithinAt, p] using hc'.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  suffices |F c - F d| ≤ 0 from sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hp : (p t - X).PosDef := by
    rw [show p t - X = t • (1 : HMat I) by simp [p]]
    exact HMat.posDef_one.smul ht
  obtain ⟨_, hb, j₁, j₂⟩ := h _ hp
  obtain ⟨l₁, r₁⟩ := aux h₁ hb j₁
  obtain ⟨l₂, r₂⟩ := aux h₂ hb j₂
  exact abs_sub_le_iff.mpr ⟨(sub_le_sub_left l₂ _).trans r₁, (sub_le_sub_left l₁ _).trans r₂⟩

end OAI.NumberTheory.BSD.RADCOM.C10.PP
