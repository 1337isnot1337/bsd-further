/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.ANG.Polyhedron

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Set

variable {ι : Type} [Fintype ι]

variable {x y z : Sector ι}

/-- Normalize an inequality violated at (0, -1) to obtain a linear lower bound. -/
private lemma PolyCone.price {s : Set (Mom ι × ℝ)} (hs : PolyCone s)
    (out : ((0 : Mom ι), -1) ∉ s) :
    ∃ f : Face ι, ∀ (p : Mom ι) (t : ℝ), (p, t) ∈ s → f p ≤ t := by
  obtain ⟨T, m⟩ := hs
  rw [m] at out
  push Not at out
  obtain ⟨g, hg, pos⟩ := out
  let f := (g (0, -1))⁻¹ • g.comp (ContinuousLinearMap.inl ℝ (Mom ι) ℝ)
  refine ⟨f, fun p t w => ?_⟩
  have j := (m _).mp w _ hg
  have decomp : (p, t) = (p, 0) - t • ((0 : Mom ι), -1) := by
    ext <;> simp
  rw [decomp, map_sub, map_smul, smul_eq_mul, mul_comm] at j
  exact (inv_mul_le_iff₀ pos).mpr (sub_nonpos.mp j)

/-- A price inequality for sums gives a single linear price on all three cones. -/
theorem balance_cone {a b c : Face ι}
    (h : ∀ p ∈ x.cone, ∀ q ∈ y.cone, p + q ∈ z.cone → c (p + q) ≤ a p + b q) :
    ∃ f : Face ι, (∀ p ∈ x.cone, f p ≤ a p) ∧ (∀ q ∈ y.cone, f q ≤ b q) ∧
      ∀ r ∈ z.cone, c r ≤ f r := by
  -- An output r contributes momentum -r and costs at least -c r.
  have output : PolyCone {w : Mom ι × ℝ | -w.1 ∈ z.cone ∧ c w.1 ≤ w.2} := by
    let p := ContinuousLinearMap.fst ℝ (Mom ι) ℝ
    let t := ContinuousLinearMap.snd ℝ (Mom ι) ℝ
    convert ((PolyCone.sector z).preimage (-p)).inter (.half (c.comp p - t)) using 1
    ext
    simp [p, t, sub_nonpos]
  -- Add the graphs of the two input prices. Zero net momentum rules out negative cost.
  let graph (d : Face ι) := (ContinuousLinearMap.id ℝ (Mom ι)).prod d
  have costs := (output.add_image (.sector y) (graph b)).add_image (.sector x) (graph a)
  obtain ⟨f, low⟩ := costs.price (by
    rintro ⟨p, hp, q, hq, hr, e⟩
    change -(0 - p - q) ∈ z.cone at hr
    change c (0 - p - q) ≤ -1 - a p - b q at e
    rw [sub_sub, zero_sub, neg_neg] at hr
    rw [sub_sub, zero_sub, map_neg] at e
    linarith only [h p hp q hq hr, e])
  refine ⟨f, ?_, ?_, ?_⟩
  · intro p hp
    exact low p (a p) ⟨p, hp, 0, y.zero_mem_cone, by simp [graph], by simp [graph]⟩
  · intro q hq
    exact low q (b q) ⟨0, x.zero_mem_cone, q, hq, by simp [graph], by simp [graph]⟩
  · intro r hr
    simpa using low (-r) (c (-r))
      ⟨0, x.zero_mem_cone, 0, y.zero_mem_cone, by simpa, by simp⟩

/-- Forward price certificate. -/
theorem balance
    {a b c : Face ι}
    (h : ∀ p ∈ x.cone, ∀ q ∈ y.cone, p + q ∈ z.cone → (p + q) none = 1 → c (p + q) ≤ a p + b q)
    : ∃ f : Face ι,
      (∀ s ∈ x, f (dir s) ≤ a (dir s)) ∧ (∀ s ∈ y, f (dir s) ≤ b (dir s))
        ∧ (∀ s ∈ z, c (dir s) ≤ f (dir s)) := by
  -- Normalize a nonzero sum to vertical coordinate one.
  have price (p) (hp : p ∈ x.cone) (q) (hq : q ∈ y.cone) (r : p + q ∈ z.cone) :
      c (p + q) ≤ a p + b q := by
    have p0 := Sector.nonneg hp
    have q0 := Sector.nonneg hq
    rcases (add_nonneg p0 q0).eq_or_lt with w | w
    · obtain ⟨ep, eq⟩ := (add_eq_zero_iff_of_nonneg p0 q0).mp w.symm
      rw [Sector.eq_zero hp ep, Sector.eq_zero hq eq]
      simp
    have v := inv_pos.mpr w
    have g := h _ (Sector.smul v.le hp) _ (Sector.smul v.le hq)
      (by
        rw [← smul_add]
        exact Sector.smul v.le r)
      (by
        rw [← smul_add]
        exact inv_mul_cancel₀ w.ne')
    rw [← smul_add, map_smul, map_smul, map_smul, ← smul_add] at g
    exact le_of_mul_le_mul_left g v
  obtain ⟨f, left, right, high⟩ := balance_cone price
  exact ⟨f, fun s m => left _ ((Sector.dir_mem_cone s).mpr m),
    fun s m => right _ ((Sector.dir_mem_cone s).mpr m),
    fun s m => high _ ((Sector.dir_mem_cone s).mpr m)⟩

theorem across (dis : Disjoint (x : Set (Slope ι)) (y : Set (Slope ι))) (a b : Face ι)
    : ∃ f : Face ι, (∀ s ∈ x, f (dir s) ≤ a (dir s)) ∧ (∀ s ∈ y, b (dir s) ≤ f (dir s)) := by
  obtain ⟨f, h, _, j⟩ :=
    balance (a := a) (b := a) (c := b) (x := x) (y := x) (z := y) (fun p hp q hq r e => by
      have pos := e.symm ▸ zero_lt_one (α := ℝ)
      exact (Set.disjoint_left.mp dis ((Sector.cone_iff pos).mp (Sector.add hp hq))
        ((Sector.cone_iff pos).mp r)).elim)
  exact ⟨_, h, j⟩

end OAI.NumberTheory.EllipticRank.ANG
