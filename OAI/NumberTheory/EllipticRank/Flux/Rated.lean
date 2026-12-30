/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Flux.Slots
public import OAI.NumberTheory.EllipticRank.Flux.Security

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Seat

/-- Price cap and monotonicity (on safe cuts, through fee scale), with
  seat dimension moderate at pay scale. Holds through `Big` by packing and additivity. -/
structure Rated (a : p.Seat) : Prop where
  mass : payScale.Mod a.X.dim.val
  cap (j) : a.price j ⊤ ≤ (p.target j / 1000) * a.X.dim
  mono (j) {U V} : a.Safe U → a.Safe V → U ≤ V →
    (a.price j U).val ≤ₐ[feeScale.v] (a.price j V).val

/-- Each coordinate packed into the big deck inherits price monotonicity on safe cuts.
The projection makes the inclusion preserve both price and security. -/
theorem mono_of_packing {a : I → p.Seat} {f : row a ⟶ₕ (p.deck Big).X}
    (k : Packing a (p.deck Big) f) (i : I) (j : p.tests)
    {U V} (u : (a i).Safe U) (v : (a i).Safe V) (le : U ≤ V) :
    ((a i).price j U).val ≤ₐ[feeScale.v] ((a i).price j V).val := by
  obtain ⟨r, hr, _, back⟩ := k.projection i
  let g := f.comp (Hom.single (fun j => (a j).X) i)
  have price (W) : (p.deck Big).price j (g.image W) = (a i).price j W :=
    (score_price j).inject (k.single i) hr back W
  have sync {W} (w : (a i).Safe W) : p.Sync (g.image W) := by
    apply Safe.sync
    rw [Safe, neg_inj.mp (score_security.inject (k.single i) hr back W)]
    exact w
  rw [← price U, ← price V]
  exact p.ok.price_mono j (sync u) (sync v) (g.image_mono le)

theorem pow_price_top (a : p.Seat) (j : p.tests) :
    (a.pow I).price j ⊤ = z.G.res (hcard I) * a.price j ⊤ := by
  simpa only [HX.Obj.Sub.pow_top] using (score_price j).pow a ⊤ I

end Seat

theorem Seat.pow_mass (a : p.Seat) :
    (a.pow I).X.dim = z.G.res (hcard I) * a.X.dim := by
  simpa only [one_mul,HX.Obj.Sub.pow_top,HX.Obj.Sub.dim_top] using
    (Score.dim_rate 1).pow a ⊤ I

theorem base_rated (p : Job m) : p.base.Rated where
  mass := by change payScale.Mod p.V.dim.val; xrtrop
  cap j := by
    have h : (p.base.pow Big).price j ⊤ ≤ _ * (p.base.pow Big).X.dim := p.ok.price_top j
    rw [Seat.pow_price_top,Seat.pow_mass,mul_left_comm] at h
    exact le_of_mul_le_mul_left h (by rw [Big,hcard_hFin]; xrtrop)
  mono j {_ _} := by
    have h : 0 < EjN 12 := by exact_mod_cast (show (0 : ℝˢ) < EjN 12 by xrtrop)
    have ne : Nonempty Big := by unfold Big; standardize with h; exact ⟨⟨0,h⟩⟩
    exact Seat.mono_of_packing (Packing.pow p.base) ne.some j

theorem deck_rated (p : Job m) (hI : hcard I ≤ hcard Big) : (p.deck I).Rated where
  mass := by
    rw [deck,Seat.pow_mass]
    rw [Big,hcard_hFin] at hI
    xrtrop [p.base_rated.mass, show (hcard I : ℝˢ) ≤ EjN 12 by exact_mod_cast hI]
  cap j := by
    rw [deck,Seat.pow_price_top,Seat.pow_mass,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (p.base_rated.cap j) (by xrtrop [z.G.small_mod I])
  mono j {_ _} := by
    -- Pack one copy of the entire deck, including when I is empty.
    have card : hcard (fixed Unit) = 1 := by
      standardize
      simp
    have room : hcard (fixed Unit) * hcard I ≤ hcard Big := by
      rw [card, one_mul]
      exact hI
    obtain ⟨_, k⟩ := p.slots room
    exact Seat.mono_of_packing k (std ()) j
