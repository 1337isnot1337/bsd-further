/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Panel
public import OAI.NumberTheory.HeckeWeil.T.Gets.Sum
public import OAI.NumberTheory.HeckeWeil.T.Width.Hub
public import OAI.NumberTheory.HeckeWeil.T.Score.Joint
public import OAI.NumberTheory.HeckeWeil.T.Volume.Sum
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Endpoint

/-!
# Panel theorem

Use the constructed panel on a canonical enlarged alphabet;
transport by relabeling.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sep
open OAI.NumberTheory.HeckeWeil T QBox Filter Real
open scoped Topology

noncomputable section

namespace Panel

variable {E F : Type}

private def rename (p : Panel E) (e : E ≃ F) : Panel F where
  i := p.i
  P := p.P.relabel e
  good := p.good.relabel _
  S := p.S
  invol := p.invol

variable {H : Hall}

private def back (s : Scene H F) (e : E ≃ F) : Scene H E where
  pt i x := s.pt i (x.relabel e)

variable [Fintype E] [Fintype F] {p : Panel E} {e : E ≃ F} {f : Fare}

private lemma scene {s : Scene H F} (h : s.Renders (rename p e)) :
    (back s e).Renders p where
  mono hx hy a := h.mono (hx.relabel e) (hy.relabel e)
    (le_of_columns fun c => (column_le a c).relabel e)
  units i := h.valued.zero i (x := (units i E).relabel e)
    ⟨(range_units i E).dull, (spreads_units i E).relabel e⟩
  perm i j d _ hx := h.perm i j d (hx.relabel e)
  mix i g _ hx := h.mix i g (hx.relabel e)
  stack k i _ hx := h.stack k i (fun a => (hx a).relabel e)
  shift i u _ hx := h.shift i u (hx.relabel e)
  apart := h.apart

private lemma works_rename {q : Request} (h : p.Works q f) (e : E ≃ F) :
    (p.rename e).Works q f where
  gain := by
    filter_upwards [h.gain] with m hm J hJ
    have hp : p.P.Iso (p.rename e).P (.refl _) e := p.P.iso_relabel e
    have hq : p.Q.Iso (p.rename e).Q (.refl _) e := p.Q.iso_relabel e
    rw [← f.w_iso hp, ← f.w_iso ((hp.power (.refl J)).concat (hq.power (.refl J)))]
    exact hm J hJ
  segment hs := h.segment (scene hs)

end Panel

public theorem panelAPI : PanelAPI where
  panels := by
    have low (p : ℕ) : ∀ᶠ n : ℕ in atTop, height n ≤ min (eps p) 0.00001 := by
      have t := (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      exact (t.const_div_atTop 1).eventually (ge_mem_nhds (by unfold eps; positivity))
    choose N h using fun p => Filter.eventually_atTop.1 (low p)
    refine ⟨N, fun q hq E _ he => ?_⟩
    obtain ⟨n, hd, hs⟩ := q.shape
    obtain ⟨p, hp⟩ := WordPanel.endpoints (q := q) hd hs (h _ _ hq)
    have w : q.width = q.D * 2 ^ (n / 10 ^ 14) := by
      simp only [Request.width, hd, Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
    rw [w] at he
    let e := Fintype.equivOfCardEq (show Fintype.card (Fin q.D × Fin (2 ^ (n / 10 ^ 14))) =
      Fintype.card E by simp [he])
    refine ⟨p.rename e, fun f hf => Panel.works_rename ?_ e⟩
    rw [w] at hf
    exact ⟨(hp f hf).1, (hp f hf).2⟩

end
end OAI.NumberTheory.BSD.RADCOM.Sep
