/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Classic.Ear
public import OAI.NumberTheory.RankCircuits.XL.Classic.Period
public import OAI.NumberTheory.RankCircuits.XL.Classic.Music
public import OAI.NumberTheory.RankCircuits.XL.Auto.Symbol
public import OAI.NumberTheory.RankCircuits.XL.Auto.Localized

/-! Cusp integration into symbols. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

namespace Tone

def bars : Tone →ₗ[ℂ] Paths ℂ where
  toFun f := Paths.of (etudes f)
  map_add' f g := by ext; simp; abel
  map_smul' c f := by ext; simp [mul_sub]

theorem bars_apply (f : Tone) (x y : P) : bars f x y = etudes f y - etudes f x := rfl

theorem Cusp.bars_move {f : Tone} (hf : f.Cusp) (g : QG) :
    bars (g • f) = g • bars f := by
  ext x y
  rw [Paths.shift_apply, bars_apply, bars_apply, hf.etudes_eq, (hf.move g).etudes_eq,
    hf.edge_move, hf.edge_move _ x, inv_inv, add_sub_add_left_eq_sub]

open scoped OnePoint in
theorem Cusp.bars_detect {f : Tone} (hf : f.Cusp) (h : bars f = 0) : f = 0 := by
  apply hf.eq_zero; funext x
  simpa [bars_apply, hf.etudes_eq, hf.edge_infty] using congrFun (DFunLike.congr_fun h ∞) x

end Tone

namespace Music

theorem exists_periods : ∃ l : Music →ₗ[ℂ] Symb ℂ, ∀ f : Music, Cusp f →
    ∀ k, l f k = Tone.bars (f k) := by
  let l : cuspSpace →ₗ[ℂ] Symb ℂ := {
    toFun f := {
      toFun k := Tone.bars ((f:Music) k)
      equivariance g k := by
        rw [Sect.equiv, Tone.Cusp.bars_move (f.2 k)]
      smooth := (f:Music).smooth.mono fun _ h k => congrArg Tone.bars (h k)
    }
    map_add' f g := Sect.ext fun _ => map_add Tone.bars _ _
    map_smul' c f := Sect.ext fun _ => map_smul Tone.bars _ _ }
  obtain ⟨l',h⟩ := l.exists_extend
  exact ⟨l', fun f hf k => DFunLike.congr_fun (DFunLike.congr_fun h ⟨f,hf⟩) k⟩

/-- Cusp integration. Arbitrary linear extension. -/
def periods : Music →ₗ[ℂ] Symb ℂ := exists_periods.choose

namespace Cusp
variable {f : Music}

theorem periods_apply (hf : Cusp f) (k) : periods f k = Tone.bars (f k) :=
  exists_periods.choose_spec f hf k

theorem periods_move (hf : Cusp f) (k : GA) : periods (k • f) = k • periods f :=
  Sect.ext fun g => by rw [(hf.move k).periods_apply, Sect.shift_apply, Sect.shift_apply, hf.periods_apply]

theorem periods_detect (hf : Cusp f) (h : periods f = 0) : f = 0 :=
  Sect.ext fun k => (hf k).bars_detect (by rw [← hf.periods_apply, h]; rfl)

end Cusp
end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end

/-! Send cusp forms through a p-adic detector, obtaining torsion symbols. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
open North

namespace Music
variable {p q : Primes} {f : Music} (l : Ear p)

def echo : Music →+ Symb (Divs p) :=
  (Symb.push (listen l)).comp periods.toAddMonoidHom

theorem echo_tuning (a : ℤ_[p]) (f : Music) :
    echo l (tuning p a • f) = a • echo l f := by
  simp only [echo, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul]
  ext
  simp [listen_tuning]

namespace Cusp

theorem batch (hf : Cusp f) (b : Batch q) : Cusp (b.act f) := by
  rw [Batch.act_eq]; exact Cusp.sum _ fun _ _ => hf.move _

theorem hec (hf : Cusp f) (q : Primes) : Cusp (Hec q f) := hf.batch _

theorem echo_move (hf : Cusp f) (g : GA) : echo l (g • f) = g • echo l f := by
  simp [echo, hf.periods_move, Symb.push_shift]

theorem echo_batch (hf : Cusp f) (b : Batch q) : echo l (b.act f) = b.act (echo l f) := by
  simp only [Batch.act_eq, map_sum, echo_move l hf]

theorem echo_hec (hf : Cusp f) (q : Primes) : echo l (Hec q f) = Hec q (echo l f) :=
  echo_batch l hf _

theorem echo_center (hf : Cusp f) (c : Centered f) : Centered (echo l f) := by
  intro g hg
  rw [← echo_move l hf, c _ hg]

theorem echo_stable (hf : Cusp f) {U} (h : Stable q U f) : Stable q U (echo l f) := by
  intro g hg
  rw [← echo_move l hf, h _ hg]

theorem echo_fixed (hf : Cusp f) {L : Level} (h : Fixed L f) : Fixed L (echo l f) :=
  fun _ => hf.echo_stable l (h _)

theorem echo_new (hf : Cusp f) {n : ℕ} (h : New q n f) : New q n (echo l f) := by
  refine ⟨hf.echo_stable l h.stable, ?_, ?_⟩
  · unfold Lower
    rw [← hf.echo_batch, show (Hecke.lowerBatch q n).act f = 0 from h.left, map_zero]
  · unfold Lower
    rw [← hf.echo_move, ← (hf.move _).echo_batch,
      show (Hecke.lowerBatch q n).act (Wq q n • f) = 0 from h.right, map_zero]

end Cusp

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
