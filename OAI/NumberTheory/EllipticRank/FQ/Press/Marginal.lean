/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Scan
public import OAI.NumberTheory.EllipticRank.FQ.Press.Project

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow

variable {z : Input} (ω : Oracle.Eye) {c d : Stage z}

theorem Stage.Sound.project (h : c.Sound) (p : ★(∃ f, c.Project d f)) : d.Sound := by
  obtain ⟨s,a⟩ : hcard d.idx ≤ hcard c.idx ∧
      ∀ j, ∃ i, d.atSlot j = c.atSlot i := by
    standardize with p
    obtain ⟨_,i,a,_⟩ := p
    exact ⟨Nat.card_le_card_of_injective _ i.injective,fun _ => ⟨_,a _⟩⟩
  have := h.small
  refine ⟨Scale.small_of_card_le s,fun j => ?_⟩
  obtain ⟨i,e⟩ := a j; rw [e]; exact h.awake _

namespace Scan

@[internal] def Marginal (x : Scan c) (y : Scan d) :=
  ★(∃ f, c.Project d f ∧ ∀ a b, x a = x b ↔ y (f a) = y (f b))

/-- Marginal read has same entropy (independent factors don't matter). -/
theorem marginal (x : Scan c) (y : Scan d) (h : c.Sound) (m : x.Marginal y) :
    x.h ω = y.h ω := by
  obtain ⟨e,p,q,s⟩ :
      ∃ e : Stage z, ★(∃ f, c.Project d f) ∧ ★(∃ g, c.Project e g) ∧
        ★[u := x.one,v := y.one](u.block.Same (v.prod (.step e 0)).block) := by
    standardize with m
    obtain ⟨f,p,q⟩ := m
    obtain ⟨e,r,t⟩ := p.split
    refine ⟨_, ⟨_,p⟩,⟨_,(Ctx.Project.snd _ _).comp (.of_reindex r)⟩, ?_⟩
    exact (Block.Same.tap r 1 x (y.fn ∘ Prod.fst) (fun a b => by rw [q,t,t]; rfl)).trans
      (.tap_fst _ _ _)
  have t := (y.recOne ω (h.project p)).prod ((h.project q).zero ω _)
  simpa using (x.recOne ω h).same t (by standardize with s; exact s)

/-- With zero starts, two cold tests can be stitched at their original depths. -/
private theorem cold_add {W : Type} {α : W → Type} {c : Ctx α} {K : Clock}
    {p : Db α K} (h : p.LocalCore c) (t u : Test Clock.dry c.Ω) :
    p.fare none (.play c (t + u)) ≤ p.fare none (.play c t) + p.fare none (.play c u) := by
  have starts (v : Test Clock.dry c.Ω) :
      (0 : Tape c Clock.dry).scene ≤ (Tape.play c v).scene :=
    (Tape.step_scene c 0).le.trans Test.fst_le
  have left := (Tape.stitch_zero (Q := Clock.dry) (Tape.play c t)).up le_rfl (starts u)
  have right := (Tape.zero_stitch (Tape.play c u)).up (starts t) le_rfl
  apply h.merge
  apply (left.add right).down
  change c.reveals 0 + (t + u) ≤ (c.reveals 0 + t) + (c.reveals 0 + u)
  rw [← add_assoc]
  exact add_le_add le_rfl Test.snd_le

theorem pair_le (x y z' : Scan c) (hc : c.Sound)
    (e : ★(∀ a b, y a = y b → z' a = z' b → x a = x b)) :
    x.h ω ≤ y.h ω + z'.h ω := by
  refine (x.recOne ω hc).stitch (y.recOne ω hc) (z'.recOne ω hc) ?_
  fqstd with e
  intro w hw
  refine le_trans ?_ (cold_add hw.db.toLocalCore (Test.exact 1 y) (Test.exact 1 z'))
  apply (F.reader.blanket w).mono
  refine add_le_add le_rfl (Test.exact_le.mpr ?_)
  intro a b hab
  exact e a b (hab.eq Test.fst_le) (hab.eq Test.snd_le)

variable {I : Obj.{0}} [HFinite I] [z.G.Small I]

/-- Entropy subadditivity for small joint reads. -/
theorem many_le (x : Scan c) (y : I ⟶ᵢ scans c) (hc : c.Sound)
    (e : ★(∀ a b, (∀ i, y i a = y i b) → x a = x b)) :
    x.h ω ≤ Scale.sum (fun i => h ω (y i)) := by
  let r := opack fun i => (one (y i)).reader
  have t : ∀ i, Reads z ω (r i) (h ω (y i)) := fun i => by
    rw [show r i = (one (y i)).reader from by standardize; rfl]
    exact (recOne ω (y i) hc).reads
  refine (x.recOne ω hc).reads.le (reads_sum r t) hc.on ?_
  fqstd with e
  intro w hw
  let := Fintype.ofFinite I
  simp
  let cost (t : Test Clock.dry c.Ω) := (F.reader.table w).fare none (.play c t)
  let tests (i : I) := Test.exact (P := Clock.dry) 1 (y i)
  refine le_trans ?_ (Finset.le_sum_of_subadditive cost (hw.db.fare_zero none).le
    (cold_add hw.db.toLocalCore) Finset.univ tests)
  apply (F.reader.blanket w).mono
  refine add_le_add le_rfl (Test.exact_le.mpr ?_)
  intro a b hab
  exact e a b fun i => hab.eq (Test.le_total tests i)

abbrev hs (x : Scan c) (_ : Stage.Sound c) := x.h ω

@[legal] theorem legal_h : Legal (fun c => @hs z ω c) := by
  legal_intro P c hc x hx h hh
  exact plot_reads (r := fun i => (one (x i)).reader) (by legal) (fun i => (recOne ω _ (h i)).reads)
