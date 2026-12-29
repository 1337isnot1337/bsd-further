/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.DFan.Sheet
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.MonoScale
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet

/-!
# Transporting increasing packets

A mono respecting packets is automatically strict on each.
If each fan of a family specializes to a fan, the family specializes
to a fan family, and its rectangles specialize exactly.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Ob Arr Coh OAI.NumberTheory.HeckeWeil.AR

variable {Λ ι : Type*}

section
variable {C : Sheet} {X Y : C.Ob} {f : C.Arr}

/-- If a mono respects both summands, inclusion is strict. -/
theorem Sheet.Arr.On.strict_pair (hf : f :ₒ X ⟶ Y) (hm : f.Mono) {a b c d : C.Cut}
    (hx : IsComplOn ⊥ X.full a b) (hy : IsComplOn ⊥ Y.full c d)
    (ha : f.map a ≤ c) (hb : f.map b ≤ d) :
    f.comap c = a := by
  have split : SplitMap X Y f a b c d := ⟨hf, hx, hy, ha, hb⟩
  rw [split.comap, hm.ker, bot_sup_eq]

variable {P Q : Λ → ℝ → C.Cut} {a : ℝ}

private theorem IsDFan.perp (hp : IsDFan X.full a P) :
    IsFan ⊥ X.back.full a (fun g t => X.perp (P g t)) :=
  hp.dual.map X.latMapOn_perp.dual (fun _ _ => rfl)

variable [Nontrivial Λ]

theorem IsDFan.comap (hp : IsDFan X.full a P) (hq : IsDFan Y.full a Q)
    (hf : f :ₒ X ⟶ Y) (hm : f.Mono) (map : ∀ g t, f.map (P g t) ≤ Q g t) (g t) :
    f.comap (Q g t) = P g t := by
  -- The dual arrow is epic, so it maps the perpendicular packets onto one another.
  have dualMap := FanMap.mk hf.back hq.perp hp.perp
    (fun i s => (hf.back_map_le_iff ..).mpr (map i s))
  rw [← orth_perp (hq.le g t), ← hf.orth_map, dualMap.map_of_epi (f.epi_back.mpr hm),
    orth_perp (hp.le g t)]

theorem IsDFan.map_iso (hp : IsDFan X.full a P) (hq : IsDFan Y.full a Q)
    (hf : f :ₒ X ⟶ Y) (hi : f.Iso) (map : ∀ g t, f.map (P g t) ≤ Q g t) (g t) :
    f.map (P g t) = Q g t := by
  rw [← hp.comap hq hf hi.mono map]
  exact hi.epi.map_comap (by rw [hf.tgt]; apply hq.le)
end

variable {W : Coh} [W.Strict] {v : W.Place} {A : W.C.Ob} {h : ℝ}

theorem Coh.Place.strictOn_bred (v : W.Place) (hh : 0 ≤ h) (A : W.C.Ob) :
    IsStrictOn ⊥ (v.bred h A).full W.bmass := by
  have hs : StrictMonoOn W.bmass (Set.Icc ⊥ (v.bred h A).full) :=
    fun _ hx _ hy => v.strict_bred hh A hx.2 hy.2
  exact ⟨⟨bot_le, hs.monotoneOn, fun _ _ => W.bmass.val ..⟩, hs⟩

-- On the full interval, specialization scales length by the same factor for every cut.
private theorem monoScaleOn_bar (e : v.Extended) (hh : 0 ≤ h) (ha : W.Bundle A) :
    MonoScaleOn ⊥ (W.H A).full len ⊥ (v.bred h A).full W.bmass (v.bar h A) (v.weight * h) where
  lo := v.bar_bot hh ha
  hi := v.bar_full hh ha
  mono _ _ _ hy hxy := e.bar_mono hh ⟨ha, hy.2⟩ hxy
  scale hx := by
    rw [W.bmass.zero, Cut.len_bot, sub_zero, sub_zero]
    exact e.bmass_bar hh ⟨ha, hx.2⟩

variable [Infinite Λ] {a : ℝ} {P : Λ → ℝ → W.G.Back.Cut}

theorem IsDFan.bar_stable (hp : IsDFan (W.H A).full a P) (e : v.Extended) (hh : 0 ≤ h)
    (ha : W.Bundle A)
    (hq : IsDFan (v.bred h A).full a (fun g t => v.bar h A (P g t)))
    {U} (hu : DFanStable (W.H A).full a P U) :
    DFanStable (v.bred h A).full a (fun g t => v.bar h A (P g t)) (v.bar h A U) :=
  (monoScaleOn_bar e hh ha).dual.fanStable (IsValOn.ofLen bot_le).dual
    (v.strictOn_bred hh A).dual hp.dual hq.dual (fun _ _ => rfl) hu.dual

namespace IsDFanFam
variable {C : Set ι} {w : ι → ℝ} {F : ι → Λ → ℝ → W.G.Back.Cut}

theorem bar (hp : IsDFanFam (W.H A).full C w F) (e : v.Extended) (hh : 0 ≤ h)
    (ha : W.Bundle A)
    (hq : ∀ i ∈ C, IsDFan (v.bred h A).full (w i) (fun g t => v.bar h A (F i g t))) :
    IsDFanFam (v.bred h A).full C w (fun i g t => v.bar h A (F i g t)) :=
  ⟨le_top, fun hi => hq _ hi, fun hi hj hn g t =>
    (hp.fan hi).bar_stable e hh ha (hq _ hi) (hp.stable hi hj hn g t)⟩

theorem bar_rect (hp : IsDFanFam (W.H A).full C w F) (e : v.Extended) (hh : 0 ≤ h)
    (ha : W.Bundle A)
    (hq : IsDFanFam (v.bred h A).full C w (fun i g t => v.bar h A (F i g t)))
    {s : Finset ι} (hs : ↑s ⊆ C) (g : ι → Λ) (d : ι → ℝ) :
    v.bar h A (fmeet (W.H A).full s (fun i => F i (g i) (d i))) =
      fmeet (v.bred h A).full s (fun i => v.bar h A (F i (g i) (d i))) := by
  rw [← v.bar_full hh ha]
  exact (monoScaleOn_bar e hh ha).dual.map_packetRect (IsValOn.ofLen bot_le).dual
    (v.strictOn_bred hh A).dual hp.dual (fun i hi => (hq.fan hi).dual)
    (fun _ _ _ _ => rfl) hp.stable_hi.dual hs g d

end IsDFanFam
end OAI.NumberTheory.BSD.RADCOM
