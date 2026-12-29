/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Particle.Ledger
public import OAI.NumberTheory.EllipticRank.Oracle.Spec
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

open OAI.NumberTheory.RankCircuits.NSA.Oracle
namespace Tickets

/-
Familiar bounded reader space
(cf. OAI.NumberTheory.RankCircuits.Assembly.HSpan.Space; given inline to avoid the
dependencies) and fixed algebraic projection.
-/

def bounded : Submodule ℝ Reader where
  carrier := {f | ∃ b, ∀ w, |f w| ≤ b}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨a, h⟩ ⟨b, k⟩
    exact ⟨a + b, fun w => (abs_add_le ..).trans (add_le_add (h w) (k w))⟩
  smul_mem' := by
    rintro a f ⟨b, h⟩
    refine ⟨|a| * b, fun w => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h w) (abs_nonneg _)

def clamp : Reader →ₗ[ℝ] Reader := bounded.subtype.comp bounded.subtype.leftInverse

theorem clamp_bounded (f) : ∃ b, ∀ w, |clamp f w| ≤ b := (bounded.subtype.leftInverse f).property

theorem clamp_eq (f) (h : f ∈ bounded) : clamp f = f :=
  congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj bounded.ker_subtype ⟨f, h⟩)

variable (p : ℝ)

/-- World realization via clamped readings; LP coordinates are residuals. -/
def run (w : World) : Point Reader := fun f => p - clamp f w

def desk : Desk Reader where
  domain := Set.Icc (fun f => p - (clamp_bounded f).choose) (fun f => p + (clamp_bounded f).choose)
  compact := isCompact_Icc
  convex := convex_Icc _ _

theorem mem_domain (w) : run p w ∈ (desk p).domain := by
  constructor <;> intro f
  · exact sub_le_sub_left (le_of_abs_le ((clamp_bounded f).choose_spec w)) p
  · unfold run
    have := (clamp_bounded f).choose_spec w
    linarith [neg_abs_le (clamp f w)]

def filterCell (A : Set World) : Cell Reader where
  zone := closedConvexHull ℝ (run p '' A)
  closed := isClosed_closedConvexHull
  convex := convex_closedConvexHull

variable {A : Set World} {x : Point Reader}

theorem realizes (h : x ∈ (filterCell p A).zone)
    : ∃ σ : Form, Supports σ (· ∈ A) ∧ ∀ f, σ f = p - x f := by
  -- Undo the residual coordinates. Every closed convex constraint on the clamped
  -- evaluations survives, including membership in the space of linear forms.
  let R : Point Reader →ᵃ[ℝ] Point Reader :=
    AffineMap.const ℝ _ (fun _ => p) - AffineMap.id ℝ _
  have lift {S : Set (Point Reader)} (cv : Convex ℝ S) (cl : IsClosed S)
      (hw : ∀ w ∈ A, (fun f => clamp f w) ∈ S) : R x ∈ S := by
    have cr : Continuous R := continuous_const.sub continuous_id
    refine closedConvexHull_min ?_ (cv.affine_preimage R) (cl.preimage cr) h
    rintro _ ⟨w, hwA, rfl⟩
    change (fun f => p - (p - clamp f w)) ∈ S
    simpa only [sub_sub_cancel] using hw w hwA
  have cv : Convex ℝ (Set.range ((↑) : Form → Point Reader)) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a b _ _ _
    exact ⟨a • s + b • t, rfl⟩
  obtain ⟨σ, eq⟩ := lift cv (LinearMap.isClosed_range_coe Reader ℝ (RingHom.id ℝ))
    (fun w _ => ⟨(LinearMap.proj w).comp clamp, rfl⟩)
  let π (f : Reader) : Point Reader →ₗ[ℝ] ℝ := LinearMap.proj f
  refine ⟨σ, ⟨?_, ?_⟩, congrFun eq⟩
  · intro c
    let f : Reader := fun _ => c
    rw [congrFun eq]
    exact lift ((convex_singleton c).linear_preimage (π f))
      (isClosed_singleton.preimage (continuous_apply f))
      (fun w _ => congrFun (clamp_eq f ⟨|c|, fun _ => le_rfl⟩) w)
  · intro f b hb hp
    rw [congrFun eq]
    refine lift ((convex_Ici 0).linear_preimage (π f))
      (isClosed_Ici.preimage (continuous_apply f)) ?_
    intro w hw
    change 0 ≤ clamp f w
    rw [clamp_eq f ⟨b,hb⟩]
    exact hp w hw

variable (width : ℝ) (N : ℕ)

def holds (t : World) := filterCell p {w | (w.card : ℝ) ≤ width ∧ t ⊆ w}

/-- Base ledger: honors all small ticket batches. -/
def base : Ledger Reader := {c | ∃ t : World, t.card ≤ N ∧ c = holds p width t}

theorem honored {L} (b : base p width N ⊆ L) (t : World) (wt : t.card ≤ N)
    : (desk p).Ded L 1 (fun x =>
      ∃ σ : Form, Supports σ (fun w => (w.card : ℝ) ≤ width ∧ t ⊆ w) ∧ ∀ f, σ f = p - x f) :=
  (Desk.ax (b ⟨t, wt, rfl⟩)).implies (fun _ h => realizes p h)

theorem feasible {n : ℕ} (h : (n : ℝ) * N ≤ width) : (desk p).Viable (base p width N) n := by
  rintro ⟨s, sub, w, no⟩
  choose t wt ht using fun c : s => sub c.property
  let z := univ.biUnion t
  have wz : z.card ≤ n * N := by
    refine (card_biUnion_le_card_mul _ _ _ (fun c _ => wt c)).trans ?_
    rw [card_univ, Fintype.card_coe]
    gcongr
  refine no (run p z) ⟨mem_domain .., ?_⟩
  intro c hc
  rw [show c = holds p width (t ⟨c, hc⟩) from ht ⟨c, hc⟩]
  exact subset_closedConvexHull
    ⟨z, ⟨le_trans (by exact_mod_cast wz) h, subset_biUnion_of_mem _ (mem_univ _)⟩, rfl⟩
