/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Signature
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Frame

/-!
# First page coordinates

Initial page ('source') and residual pages ('target') with chosen elliptic frames.
The target's multiplicity and axis degrees give exactly the relative volume density.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster.Scene

open Jet FA OAI.NumberTheory.HeckeWeil Tape Filter Topology

variable (s : Scene)

lemma Rpos : 0 < (s.p.R : ℝ) := Nat.cast_pos.mpr s.p.Rpos
lemma Wpos : 0 < (s.p.W : ℝ) := Nat.cast_pos.mpr s.p.Wpos

lemma copies_pos (n) : 0 < s.copies n :=
  Nat.pos_of_mul_pos_left (s.weight n 0 ▸ (s.T n).M.pos 0)

section Common

variable (n : ℕ) {shape : Shape (Fin s.p.g)}

lemma ratio_limit {b : ℕ} (hv : shape.Valid) (ha : ∀ i, shape.aux i = b * s.copies n) :
    Tendsto (shape.ratio (s.T n).M) limFilter
      (𝓝 (s.p.scale * b / absDeg (s.T n).K * ∏ i, shape.span i)) := by
  refine shape.tendsto_ratio ?_ hv.tendsto
  refine tendsto_const_nhds.congr fun i => ?_
  unfold Shape.slack
  rw [s.weight, ha]
  simp only [Triple.scale, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
  rw [← absDeg]
  field_simp [(absDeg_pos (s.T n).K).ne', (n_pos_real i).ne',
    (Nat.cast_pos (α := ℝ) |>.mpr (s.copies_pos n)).ne', s.Rpos.ne', s.Wpos.ne']

lemma toBd {b : ℕ} (hv : shape.Valid) (ha : ∀ i, shape.aux i = b * s.copies n) :
    shape.Bd (s.T n).M :=
  shape.bd_of_tendsto (s.ratio_limit n hv ha)

lemma density (page : Page (s.T n) s.E (Fin s.p.g)) {b : ℕ} (hv : page.Valid)
    (ha : ∀ i, page.aux i = b * s.copies n) :
    page.rho = s.p.scale * b * ∏ i, page.span i := by
  unfold Page.rho First.factor
  rw [page.rack.dim_ratio (s.ratio_limit n hv.toValid ha)]
  field_simp [(absDeg_pos (s.T n).K).ne']

end Common
section Source

def sourceShape (n : ℕ) : Shape (Fin s.p.g) where
  span _ := s.p.R
  deg i _ := Tape.n i * s.p.R
  aux _ := s.copies n

lemma sourceShape_valid (n) : (s.sourceShape n).Valid where
  pos _ := s.Rpos
  tendsto _ := tendsto_const_nhds.congr fun i => by
    simp [sourceShape, mul_div_cancel_left₀, (n_pos_real i).ne']

def source : s.Pages := fun n =>
  ⟨s.sourceShape n, s.toBd n (s.sourceShape_valid n) (b := 1) (fun _ => (one_mul _).symm)⟩

lemma source_valid (n) : (s.source n).Valid := ⟨s.sourceShape_valid n⟩

lemma source_span (n i) : (s.source n).span i = s.p.R := rfl

lemma source_rho (n) : (s.source n).rho = (s.p.W : ℝ)⁻¹ := by
  rw [s.density n _ (s.source_valid n) (b := 1) (fun _ => (one_mul _).symm)]
  simp [source_span, Triple.scale]
  field_simp [s.Rpos.ne']

lemma initial (n) : (s.source n).Initial s.p.W s.p.R (s.stage n) :=
  ⟨s.source_valid n, s.source_span n, s.source_rho n, s.field n, s.Rpos, s.Wpos⟩

end Source
section Target

def targetShape (r : Frame s.p.g) (m n : ℕ) : Shape (Fin s.p.g) where
  span := r.a
  deg i j := ⌊Tape.n i * r.a j⌋₊ - 8 * m
  aux _ := r.b * s.copies n

variable {r : Frame s.p.g}

lemma targetShape_valid (hr : r.Valid) (m n) : (s.targetShape r m n).Valid where
  pos := hr.apos
  tendsto j := by
    have hfloor := (tendsto_nat_floor_mul_div_atTop (hr.apos j).le).comp tendsto_n_real
    have ht := hfloor.sub (tendsto_const_div_n (↑(8 * m : ℕ)))
    rw [sub_zero] at ht
    -- Eventually the floor is at least the fixed deduction, so subtraction is exact in ℕ.
    have hgrows := tendsto_nat_floor_atTop.comp (tendsto_n_real.atTop_mul_const (hr.apos j))
    refine ht.congr' ?_
    filter_upwards [hgrows.eventually (eventually_ge_atTop (8 * m))] with i hi
    dsimp only [Function.comp_apply, targetShape] at hi ⊢
    rw [Nat.cast_sub hi, sub_div, mul_comm (r.a j)]

def target (hr : r.Valid) (m : ℕ) : s.Pages := fun n =>
  ⟨s.targetShape r m n, s.toBd n (s.targetShape_valid hr m n) (fun _ => rfl)⟩

lemma target_valid (hr : r.Valid) (m n) : (s.target hr m n).Valid :=
  ⟨s.targetShape_valid hr m n⟩

lemma target_rho (hr : r.Valid) (m n) :
    (s.target hr m n).rho = s.p.scale * r.b * ∏ i, r.a i :=
  s.density _ _ (s.target_valid hr m n) (fun _ => rfl)

end Target
end OAI.NumberTheory.BSD.RADCOM.C04.Raster.Scene
