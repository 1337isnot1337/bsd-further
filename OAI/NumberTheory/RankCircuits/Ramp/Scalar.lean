/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
-- OAI.NumberTheory.EllipticRank: sparse, discrete.
public import OAI.NumberTheory.RankCircuits.NSA.RSum

public import OAI.NumberTheory.RankCircuits.Ramp.Calibrating
public import OAI.NumberTheory.RankCircuits.Ramp.Profile
public import OAI.NumberTheory.RankCircuits.Ramp.Bill

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous

open Arena.Pt
variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Sample
variable {s : Sample V}

theorem Calibrating.profile (h : Calibrating s) :
    ∃ p : Profile, ∀ z, 0 ≤ z → z ≤ reach →
      s.jump 0 z ^ 2 =ₐ[Q 790] p.sq z := by
  have := Scale.small_hFin (show g.Mod (((count+1:ℕˢ)):ℝˢ) by
    rw [hnatCast_add,hnatCast_one]; trop [s.big])
  have l : Legal (fun i : HFin (count+1) => ((s.curve 0).d (s.path (hval i)))^2) := by legal
  obtain ⟨u,a⟩ := l.approxRes
  let f := opack fun z => u (pickTick z)
  refine ⟨Profile.fromClip _ h.normalized f, ?_⟩
  intro z p b
  have k : f z =ₐ[g.v] s.jump 0 z ^ 2 := by
    rw [show f z = u (pickTick z) by standardize; rfl,jump,h.pick p b]
    exact a (pickTick z)
  rw [Profile.fromClip_sq, abs_of_nonneg p]
  trop [s.big, h.bound p b]

theorem Calibrating.bill (h : Calibrating s)
    (far : Bill (s.curve 0) (s.curve reach) reach)
    {z} (p : 0 ≤ z) (b : z ≤ reach) :
    Bill (s.curve 0) (s.curve z) (z + (Q 790)⁻¹) := by
  obtain ⟨hi, ht, -⟩ := pick_eq p b
  rw [h.pick p b]
  generalize hval (pickTick z) = n at hi ht ⊢
  have hn := s.steps_mod hi
  have hc := s.steps_mod (i := count) le_rfl
  have bd : (0 : ℝˢ) ≤ n ∧ (n : ℝˢ) ≤ count := ⟨by cash, by cash⟩
  have dt := Polygon.deviation _ s.legal_path _ hc s.fault_pos s.path_bound hi
  rw [s.path_zero, s.path_count] at dt
  -- The picked tick is at or before z. The fixed allowance covers its chord error.
  unfold tick at ht
  have cn : 0 < g.res count := by rtrop
  refine (far.chord (t := g.res n / g.res count)
    (div_nonneg (by rtrop) cn.le)
    ((div_le_one cn).mpr (by rtrop)) ?_ (by trop)).trans ?_
  · rtrop [s.big]
  · exact Bill.symm (Bill.of_tiny (by rtrop [s.big]))

end Sample

end OAI.NumberTheory.RankCircuits.Ramp
