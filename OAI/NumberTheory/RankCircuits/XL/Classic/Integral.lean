/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Period
public import OAI.NumberTheory.RankCircuits.XL.Classic.Music
public import OAI.NumberTheory.RankCircuits.XL.Auto.Symbol

/-! Cusp integration into symbols. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Auto

namespace Tone

/-- For a cusp form the period from x to y is the difference of the primitive values. -/
def bars (f : Tone) : Paths ℂ := Paths.of (edge f)

theorem bars_apply (f : Tone) (x y : P) : bars f x y = edge f y - edge f x := rfl

namespace Cusp
open scoped OnePoint
variable {f t : Tone}

theorem bars_add (hf : f.Cusp) (ht : t.Cusp) : bars (f + t) = bars f + bars t := by
  ext x y
  simp only [Paths.add_apply, bars_apply, hf.edge_add ht, Pi.add_apply]
  exact add_sub_add_comm ..

theorem bars_smul (hf : f.Cusp) (c : ℂ) : bars (c • f) = c • bars f := by
  ext x y
  simp only [Paths.smul_apply, bars_apply, hf.edge_smul, Pi.smul_apply, smul_sub]

theorem bars_move (hf : f.Cusp) (g : QG) : bars (g • f) = g • bars f := by
  ext x y
  rw [Paths.shift_apply, bars_apply, bars_apply, hf.edge_move,
    hf.edge_move _ x, inv_inv, add_sub_add_left_eq_sub]

/-- The primitive vanishes at infinity, so paths from infinity recover its cusp values. -/
theorem bars_infty (hf : f.Cusp) (x : P) : bars f ∞ x = edge f x := by
  rw [bars_apply, hf.edge_infty, sub_zero]

theorem bars_detect (hf : f.Cusp) (h : bars f = 0) : f = 0 := by
  apply hf.eq_zero
  funext x
  rw [← hf.bars_infty, h, Paths.zero_apply, Pi.zero_apply]

end Cusp
end Tone

namespace Music

theorem exists_periods
    : ∃ l : Music →ₗ[ℂ] Symb ℂ, ∀ f : Music, Cusp f → ∀ k, l f k = Tone.bars (f k) := by
  let l : cuspSpace →ₗ[ℂ] Symb ℂ := {
    toFun f := {
      toFun k := Tone.bars ((f : Music) k)
      equivariance g k := by rw [Sect.equiv, Tone.Cusp.bars_move (f.2 k)]
      smooth := (f : Music).smooth.mono fun _ h k => congrArg Tone.bars (h k)
    }
    map_add' f g := Sect.ext fun k => Tone.Cusp.bars_add (f.2 k) (g.2 k)
    map_smul' c f := Sect.ext fun k => Tone.Cusp.bars_smul (f.2 k) c
  }
  obtain ⟨l', h⟩ := l.exists_extend
  exact ⟨l', fun f hf k => DFunLike.congr_fun (DFunLike.congr_fun h ⟨f, hf⟩) k⟩

/-- Cusp integration. Arbitrary linear extension. -/
def periods : Music →ₗ[ℂ] Symb ℂ := exists_periods.choose

namespace Cusp
variable {f : Music}

theorem periods_apply (hf : Cusp f) (k) : periods f k = Tone.bars (f k) :=
  exists_periods.choose_spec f hf k

theorem periods_move (hf : Cusp f) (k : GA) : periods (k • f) = k • periods f :=
  Sect.ext fun g => by
    rw [(hf.move k).periods_apply, Sect.shift_apply, Sect.shift_apply, hf.periods_apply]

theorem periods_detect (hf : Cusp f) (h : periods f = 0) : f = 0 :=
  Sect.ext fun k => (hf k).bars_detect (by rw [← hf.periods_apply, h]; rfl)

end Cusp
end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
