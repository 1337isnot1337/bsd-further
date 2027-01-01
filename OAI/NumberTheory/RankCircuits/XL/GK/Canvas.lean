/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.GK.Tack
public import OAI.NumberTheory.RankCircuits.XL.GK.UFD
public import OAI.NumberTheory.RankCircuits.XL.GK.Room
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Kummer
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Proper

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

/--
Series G encodes class w: G^p expands a representative at width N.
Not requiring exact-level membership makes transport easy.
-/
def Mark (N : ℕ) [NeZero N] {p : Primes} (w : V p) (G : ℂ⟦X⟧) : Prop :=
  ∃ f, Rep p.val w f ∧ qxp f = (puff N G) ^ p.val

/-- A particularly well-behaved name for a class. -/
structure Fine (L : Subfield ℂ) (N : ℕ) [NeZero N] {p : Primes} (w : V p) (G : ℂ⟦X⟧) : Prop where
  ink_mem : G ∈ ink L.toSubring
  integral : ∀ i, IsIntegral ℤ (coeff i (G ^ p.val))
  witness : ∃ f, Rep p.val w f ∧ qxp f = (puff N G) ^ p.val ∧ Horiz (fiber N L) p.val f

variable {N : ℕ} [NeZero N] {p : Primes} {w : V p} {G : ℂ⟦X⟧} {L : Subfield ℂ}

lemma Fine.mark (h : Fine L N w G) : Mark N w G :=
  let ⟨f,hf,e,_⟩ := h.witness
  ⟨f,hf,e⟩

lemma Mark.ne (h : Mark N w G) : G ≠ 0 := by
  obtain ⟨f,hf,e⟩ := h
  rintro rfl
  rw [map_zero,zero_pow p.prop.ne_zero] at e
  exact (map_ne_zero qxp).mpr hf.ne e

lemma Mark.kill (h : Mark N w G) : p.val • w = 0 :=
  let ⟨_,hf,_⟩ := h
  hf.kill

private lemma constant_apart [NumberField L] {q}
    {P : (stock L q)⟦X⟧} (hP : Prime P) (hs : slanted P)
    {c : ℂ} (hc : c ∈ L) : qxp (constX c) ∈ apart (port N (stock L q)) hP := by
  -- A nonzero integer clears the constant and is a unit at every slanted prime.
  obtain ⟨d, hd, h⟩ := primitive_denominator (.const c) (constX_mem_based.mpr hc)
  have hi := h 0
  rw [qxp_constX, HahnSeries.C_apply, HahnSeries.coeff_single_same] at hi
  have hm : (d : ℂ) * c ∈ stock L q :=
    mem_stock.mpr ⟨mul_mem (intCast_mem ..) hc, atP_of hi⟩
  refine ⟨C ⟨_, hm⟩, C (d : stock L q), hs _ (by exact_mod_cast hd), ?_⟩
  rw [qxp_constX, port, RingHom.comp_apply, map_C, RingHom.comp_apply, map_C,
    puff_C, puff_C, ← map_mul, map_intCast]
  exact congrArg HahnSeries.C (mul_comm c (d : ℂ))

lemma Fine.fleck_of_numberField [NumberField L] (h : Fine L N w G) (q : Primes) :
    ∃ b, Fleck (stock L q) p.val 1 (G^p.val) b := by
  have : G^p.val ∈ ink (stock L q) :=
    mem_ink.mpr fun i => mem_stock.mpr
      ⟨mem_ink.mp (pow_mem h.ink_mem _) i, atP_of (h.integral i)⟩
  obtain ⟨A,ha⟩ := this
  have hn : A ≠ 0 := fun e => pow_ne_zero p.val h.mark.ne (by rw [← ha,e,map_zero])
  rw [← ha]
  refine origin_fleck hn ?_
  obtain ⟨f,_,e,hf⟩ := h.witness
  let y : fiber N L := ⟨f,hf.mem⟩
  let j := qxp.toRingHom.comp (fiber N L).subtype
  have fr (z) : fraction (port N (stock L q)) (j z) :=
    qxp_fraction q z.property
  intro P hP hs
  obtain ⟨z,nz,hz,hz'⟩ := Horiz.val_ring_of_trivial
    (apartVal port_inj hP fr) (fun _ hc => constant_apart hP hs hc) y hf
  change j (_⁻¹) ∈ apart _ hP at hz'
  rw [map_inv₀] at hz'
  refine dvd_multiplicity_of_apart port_inj hP hn (fr z) hz hz' ?_
  rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ nz),
    port, RingHom.comp_apply, ha, map_pow, ← e]
  rfl

lemma Fine.fleck [NumberField L] (h : Fine L N w G)
    (hL : HasRoots L N) (q : Primes) :
    ∃ b, Fleck (stock L q) p.val 1 (G^p.val) b :=
  let _ := hL
  h.fleck_of_numberField q

lemma stock_mono {E : Subfield ℂ} (q) (hle : L ≤ E) : stock L q ≤ stock E q :=
  fun _ h => mem_stock.mpr ⟨hle (mem_stock.mp h).1,(mem_stock.mp h).2⟩

lemma Mark.zero (h : Mark N (0 : V p) G) : ∃ g, qxp g = puff N G := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,rfl⟩ := hf.of_zero
  have hg' : qxp g ^ p.val ≠ 0 := by
    rw [← map_pow]; exact (map_ne_zero _).mpr hf.ne
  rw [map_pow] at e
  have he : (puff N G / qxp g) ^ p.val = 1 := by
    rw [div_pow,← e,div_self hg']
  have : NeZero p.val := ⟨p.prop.ne_zero⟩
  have hp := (Complex.isPrimitiveRoot_exp p.val p.prop.ne_zero).map_of_injective
    (qxp.toRingHom.comp constX).injective
  obtain ⟨i,_,ei⟩ := hp.eq_pow_of_pow_eq_one he
  refine ⟨(constX (Complex.exp (2 * Real.pi * Complex.I / p.val)))^i*g, ?_⟩
  rw [map_mul,map_pow]
  exact ((div_eq_iff (fun e => hg' (by rw [e, zero_pow p.prop.ne_zero]))).mp ei.symm).symm

lemma Mark.clean [NumberField L] (h : Mark N (0 : V p) G)
    (hg : G ∈ ink L.toSubring) (hpow : G^p.val ∈ ink (stock L p)) :
    G ∈ ink (stock L p) := by
  obtain ⟨g,e⟩ := h.zero
  obtain ⟨m,hm,hgm⟩ := full_cover g
  -- Use a common level while keeping the coefficient field L fixed.
  let d : ℕ+ := ⟨m, hm⟩
  have hgm' : g ∈ fiber (N*d) L :=
    ⟨full_mono (dvd_mul_left m N) hgm, puff_based hg e⟩
  have ht : expand d.val d.pos.ne' G ∈ ink (stock L p) := by
    apply ink_of_fraction_root (puff_inj (N:=N*d)) p.prop.ne_zero
    · rw [puff_expand, ← e]
      exact qxp_fraction p hgm'
    · rw [← map_pow]
      exact ink_expand hpow _ _
  refine mem_ink.mpr fun i => ?_
  have hi := mem_ink.mp ht (d.val*i)
  rwa [coeff_expand, ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ d.pos] at hi

end OAI.NumberTheory.RankCircuits.XL.GK
