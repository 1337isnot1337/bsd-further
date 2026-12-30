/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Ledger
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Response
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Approximation
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Pass
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Binary
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Condition
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Shear
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LedgerProof
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Mark
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Rotation
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Objective
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.RunsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic

/-!
# Finite optimization

Here we build the finite witnesses. After optimizing an objective with strictly
convex term on test values,
we can invoke conditioning and concentration, giving approximate product laws.
Then apply flatness. Use shear symmetry throughout.

## Notation

* Fixed head (first two atoms) and score test on it.
* Record of observables: score and profile (testing first atom).
* Core ground slot = head plus further atoms (prefix up to the tail).
* Reliable witness: cannot improve the objective by much even testing
  other systems on core alone.
* Healthy family obtained from core + extra slots by freezing the core;
  then atoms exhibit the common profile.
* Tail = b slots following core. Applying health there, we get the product
  estimate on it and the required flatness. Transfer product estimate from
  tail to desired first b by shear.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05
open Couple Grid

variable {k : Kinds} {L R : Slot k} {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
variable {p : Finset ℕ} {Y : PadGrid T C}

open Filter Topology

/-- A balanced score bounded below forces a uniform volume gap.
Normalize the counterexamples before taking their common ultralimit.
The same finite tests transfer both the volume lower bounds and the score. -/
theorem detect {s : Shape k} {S : ScoreTest} (v : S.Balanced s)
    {ε : ℝ} (he : 0 < ε)
    : ∃ δ > (0 : ℝ), ∀ ⦃W : Grid T C⦄ ⦃m⦄,
      W.IsGrid s false m → 0 < m → ε ≤ S.eval W m → W.ratio s m ∅ s.I ≤ 1 - δ := by
  by_contra! h
  obtain ⟨u, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose W m w hm high full using fun i => h _ (pos i)
  choose X rk using fun i => Ambient.scales (C := C) (m i)⁻¹ (inv_nonneg.mpr (hm i).le)
  let V i := (W i).tensorRight (X i)
  have g (i) : (V i).IsGrid s false 1 := by
    simpa only [rk, mul_inv_cancel₀ (hm i).ne'] using (w i).tensorRight (X i)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
  have p : Passes U V s false 0 := {
    valid := .zero
    regular i := (g i).toRegular
    cuts i := (g i).cuts
    rk f a := tendsto_const_nhds.congr (fun i => by rw [(g i).rk f a, add_zero, one_mul])
  }
  have a := s.valid_self false
  have eq : (passed U V 0).vol s ∅ s.I = 1 := by
    have ub := p.isGrid.vol_le s.face_empty a
    rw [s.cap_empty_self, one_mul] at ub
    obtain ⟨q⟩ := Exhaust.sequence s.face_empty
    refine le_antisymm ub (ge_of_tendsto (q.tendsto p.isGrid a) ?_)
    filter_upwards [eventually_ge_atTop (q.threshold s.I)] with n hn
    have l := p.len_shift (q.valid n) a
    rw [add_zero] at l
    have hb : Tendsto (fun i => 1 - u i) U (𝓝 1) := by
      simpa only [sub_zero] using (lim.const_sub 1).mono_left (Ultrafilter.of_le _)
    refine le_of_tendsto_of_tendsto' hb l (fun i => le_trans ?_ (q.lower (g i) a hn))
    rw [show V i = _ from rfl, (w i).vol_tensorRight _ s.face_empty a, rk, ← div_eq_mul_inv]
    simpa only [ratio, s.cap_empty_self, mul_one] using (full i).le
  have l := p.len_shift v.valid v.width
  rw [add_zero] at l
  have sc := (l.const_mul S.scale).add_const S.offset
  have z := v.zero p.isGrid (fun _ => p.isGrid.full_of_unit eq)
  rw [ScoreTest.eval, div_one] at z
  rw [z] at sc
  refine he.not_ge (ge_of_tendsto' sc (fun i => ?_))
  rw [show V i = _ from rfl, v.valid.len_tensorRight (w i).typed v.width, rk, ← div_eq_mul_inv]
  exact high i

namespace PadGrid.Runs

variable {W : PadGrid T C}

theorem after (g : W.Runs p Y (L + R)) : (W.after L).Runs p Y R :=
  ⟨g.toSound.after, g.pos⟩

theorem after_right (g : W.Runs p Y (L + R)) : (W.after R).Runs p Y L := after (add_comm L R ▸ g)

end PadGrid.Runs

namespace Couple
namespace Optimize

structure Head (k : Kinds) where
  a : AtomPair k
  b : AtomPair k
  test : ScoreTest
  good : test.Balanced (a.slot 1 + b.slot 1).shape

@[ext (iff := false)]
structure Report where
  profile : ℚ → ℝ
  score : ℝ

def Report.obj (x : Report) (r : Round) (S : ℝ) : ℝ := r.obj S x.score x.profile

namespace Head

variable (H : Head k)

def slot : Slot k := H.a.slot 1 + H.b.slot 1

def report (W : Grid T C) (R : Slot k) : Report where
  profile t := W.response (H.a.slot t) (H.b.slot 1 + R)
  score := W.scoreAt H.test H.slot R

omit [T.Laws] in
theorem report_after (W : Grid T C) (L R : Slot k)
    : H.report (W.after R) L = H.report W (L + R) := by
  apply Report.ext
  · funext t
    simp only [report, Grid.response_after]
    rw [add_comm R, add_assoc]
  · simp only [report, Grid.scoreAt, Grid.after_after]
    rw [add_comm R]

variable {W : Grid T C} (gw : W.Runs (H.slot + R))

include gw

omit [T.Laws] in
theorem atom_run (t) : W.Runs (H.a.slot t + (H.b.slot 1 + R)) := by
  rw [← add_assoc]
  exact gw.change (((H.a.same 1 t).add_right _).add_right _)

theorem report_change (he : R.Same L) : H.report W R = H.report W L :=
  Report.ext
    (funext fun t => (Grid.responses W k).spectator (H.atom_run gw t) (he.add_left _))
    (gw.score_spectator H.good he)

theorem profile : Profile (H.report W R).profile := by
  have ind := (H.atom_run gw 1).ind.left
  have le {s t : ℚ} (hs : 0 < s) (hle : s ≤ t) : (H.a.slot s).width ≤ (H.a.slot t).width := by
    rw [H.a.slot_width hs, H.a.slot_width (hs.trans_le hle)]
    rw [← show s + (t - s) = t by abel]
    rw [H.a.width_add]
    exact le_add_of_nonneg_right (H.a.grade_nonneg (sub_nonneg.mpr hle))
  have rsp := Grid.responses W k
  refine ⟨
    fun _ => (rsp.bounds (H.atom_run gw _)).1,
    fun _ => (rsp.bounds (H.atom_run gw _)).2,
    fun hs hle => rsp.mono (H.atom_run gw _) (H.a.same _ _) (le hs hle),
    ?_
  ⟩
  intro s t hs hle
  rw [gap, gap, height, height, ← mul_one_sub, ← mul_one_sub]
  apply (mul_le_mul_of_nonneg_left (rsp.deficit (H.atom_run gw _) (H.a.same _ _) (le hs hle))
    (by exact_mod_cast hs.le)).trans_eq
  rw [← mul_assoc, ← H.a.area ind hs, ← H.a.area ind (hs.trans_le hle)]
  exact congrArg (fun z => z * _) ((H.a.same 1 s).shape.relDelta _).symm

/-- Detection combines with this to bound the profile away from 1. -/
theorem lower : 2 * (H.report W R).profile 1 - 1 ≤ W.response H.slot R := by
  have eq := ShearProof.swap H.a H.b (Z := 0) (R := R) (Grid.responses W k) one_pos
    (by simpa only [zero_add] using! gw)
  simp only [zero_add] at eq
  have h := (Grid.responses W k).split_lower (L := H.a.slot 1) (M := H.b.slot 1) gw
  rw [← eq, ← two_mul] at h
  exact h

omit gw in
/-- Observe profile at a further atom. Here A may be all further spectators. -/
theorem via
    (A : Slot k) (z : AtomPair k)
    {t : ℚ} (ht : 0 < t) (g : W.Runs (H.slot + (A + z.slot t)))
    : W.response (z.slot t) (H.slot + A) = (H.report W (A + z.slot t)).profile t := by
  have g₁ : W.Runs (0 + H.a.slot t + z.slot 1 + (H.b.slot 1 + A)) := by
    rw [zero_add, add_right_comm, ← add_assoc _ _ A, add_assoc _ A]
    exact g.change (((H.a.same 1 t).add_right _).add ((z.same t 1).add_left _))
  have resp := Grid.responses W k
  have e := ShearProof.swap H.a z resp ht g₁
  simp only [zero_add] at e
  rw [slot, add_assoc, ← e, add_comm (z.slot 1), add_assoc]
  exact (resp.spectator (H.atom_run g t) (((z.same t 1).add_left _).add_left _)).symm

end Head

section Reliable

variable (p Y) (H : Head k) (A : Slot k) (x : Report)

/-- Witness objective is nearly optimal on core. -/
structure Reliable (r : Round) (S : ℝ) : Prop where
  nonneg : 0 ≤ S
  profile : Profile x.profile
  opt (V : PadGrid T C) (hv : V.Runs p Y (H.slot + A))
    : (H.report V.ground A).obj r S ≤ x.obj r S + r.err ^ 2

/-- Family obtained by freezing the core. -/
def Family (W : Grid T C) (L : Slot k) : Prop :=
  ∃ V : PadGrid T C,
    V.Runs p Y (H.slot + (A + L)) ∧ H.report V.ground (A + L) = x ∧ V.ground.after (H.slot + A) = W

variable {p Y H A x} {W : Grid T C} {r : Round} {S : ℝ}

theorem Family.runs (hf : Family p Y H A x W L) : W.Runs L := by
  obtain ⟨V, hv, _, rfl⟩ := hf
  rw [← add_assoc] at hv
  exact hv.after.ground

theorem Reliable.opt_more
    (h : Reliable p Y H A x r S) (V : PadGrid T C) (hv : V.Runs p Y (H.slot + (A + L)))
    : (H.report V.ground (A + L)).obj r S ≤ x.obj r S + r.err ^ 2 := by
  rw [← add_assoc] at hv
  rw [← H.report_after, ← PadGrid.ground_after]
  exact h.opt (V.after L) hv.after_right

/-- Concentrate the profile on the first factor of a mixture. -/
theorem Reliable.concentrate
    (h : Reliable p Y H A x r S)
    {W₁ W₂ : PadGrid T C} {a b}
    (he : H.report W (A + L) = x) (mix : Mix W W₁.ground W₂.ground (H.slot + (A + L)) a b)
    (h₁ : 0 < a → W₁.Runs p Y (H.slot + (A + L))) (h₂ : 0 < b → W₂.Runs p Y (H.slot + (A + L)))
    {t} (ht : t ∈ r.tests)
    : |a * (H.report W₁.ground (A+L)).profile t - a * x.profile t| ≤ r.err := by
  subst x
  let y := H.report W₁.ground (A + L)
  let z := H.report W₂.ground (A + L)
  refine r.concentrate (h₁ := y.profile) (J₁ := y.score) (h₂ := z.profile) (J₂ := z.score)
    (J := (H.report W (A + L)).score) mix.left mix.right mix.sum h.nonneg h.profile ?_ ?_
    (fun ha => h.opt_more W₁ (h₁ ha))
    (fun hb => h.opt_more W₂ (h₂ hb))
    ht
  · intro q _
    apply mix.response (U := H.a.slot q) (V := H.b.slot 1 + (A + L))
    rw [← add_assoc (H.a.slot q)]
    exact ((H.a.same 1 q).add_right _).add_right _
  · exact mix.score (U := H.slot) (V := A + L) (.refl _) H.good

theorem Reliable.piece
    (h : Reliable p Y H A x r S)
    (z : AtomPair k)
    {t} (ht : t ∈ r.tests) (hf : Family p Y H A x W (L + z.slot t))
    {D : Duo T} (hd : D.Fits L)
    : |W.portion L (z.slot t) D - (W.after (z.slot t)).fraction L D * x.profile t| ≤ r.err := by
  obtain ⟨V, hv, eq, rfl⟩ := hf
  rw [← add_assoc, add_comm] at hv
  obtain ⟨W₁, W₂, a, b, mix, h₁, h₂, hfrac, hpiece⟩ := condition hv hd
  have reshape : z.slot t + (H.slot + A) = H.slot + (A + z.slot t) := by rw [add_comm, add_assoc]
  rw [reshape] at mix h₁ h₂
  have he : H.report (V.ground.after L) (A + z.slot t) = x := by
    rw [H.report_after, add_assoc, add_comm (z.slot t), eq]
  rw [hfrac, hpiece]
  rcases mix.left.eq_or_lt with ha | ha
  · simpa [← ha] using r.err_pos.le
  rw [H.via A z (r.pos ht) (h₁ ha).ground]
  exact h.concentrate he mix h₁ h₂ ht

theorem Reliable.healthy (h : Reliable p Y H A x r S) : Healthy (Family p Y H A x) r x.profile where
  runs hf := hf.runs
  change hf he := by
    obtain ⟨V, hv, eq, rfl⟩ := hf
    exact ⟨
      V,
      hv.change ((he.add_left _).add_left _),
      (H.report_change hv.ground (he.add_left _)).symm.trans eq,
      rfl
    ⟩
  after {W L R} hf := by
    obtain ⟨V, hv, eq, rfl⟩ := hf
    rw [add_comm L, ← add_assoc A, ← add_assoc] at hv
    refine ⟨V.after L, hv.after_right, ?_, ?_⟩
    · rw [PadGrid.ground_after, H.report_after, add_assoc, add_comm R, eq]
    · rw [PadGrid.ground_after, Grid.after_comm]
  atom z _ ht hf := by
    obtain ⟨V, hv, eq, rfl⟩ := hf
    exact (H.via A z ht hv.ground).trans (by rw [eq])
  piece z _ ht hf _ hd := h.piece z ht hf hd
  prod z _ ht hf := by
    obtain ⟨D, hd, hp, hf'⟩ := hf.runs.unit
    rw [← hp, ← hf']
    exact h.piece z ht hf hd

end Reliable

/-! ## Product estimate and transfer -/

section Product

variable
  {P : Grid T C → Slot k → Prop} {r : Round} {h : ℚ → ℝ} (hp : Profile h) (hf : Healthy P r h)
include hp hf

omit [T.Laws] in
theorem prod_est
    {ι : Type} (a : ι → AtomPair k) (t : ι → ℚ) (ht : ∀ i, t i ∈ r.tests) (I : Finset ι)
    {W : Grid T C} (hw : P W (∑ i ∈ I, (a i).slot (t i)))
    : |W.dens (∑ i ∈ I, (a i).slot (t i)) - ∏ i ∈ I, h (t i)| ≤ I.card * r.err := by
  classical
  induction I using Finset.induction_on generalizing W with
  | empty =>
    rw [Finset.sum_empty] at *
    rw [(hf.runs hw).dens_full Slot.pair_zero]
    simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi] at hw ⊢
    have prev := ih (hf.after hw)
    rw [add_comm] at hw ⊢
    rw [Finset.prod_insert hi, mul_comm, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_comm _ 1, add_mul, one_mul]
    apply (abs_sub_le _ _ _).trans
    refine add_le_add (hf.prod (a i) (ht i) hw) ?_
    have pos := r.pos (ht i)
    rw [← sub_mul, abs_mul, abs_of_nonneg (hp.nonneg pos)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hp.le_one pos)).trans prev

theorem transfer
    {b : ℕ} {E : Slot k} {W : Grid T C} (gw : W.Runs (L + R + E)) (g : P (W.after (L + E)) R)
    (z : Fin b → AtomPair k) (hz : R = ∑ i, (z i).slot 1) (a : Fin b → AtomPair k)
    (ha : L.Same (∑ i, (a i).slot 1)) (t : Fin b → ℚ) (ht : ∀ i, t i ∈ r.tests)
    : |(W.after (R+E)).dens (∑ i, (a i).slot (t i)) - ∏ i, h (t i)| ≤ b * r.err := by
  subst R
  have hz' : (∑ i, (z i).slot 1).Same (∑ i, (z i).slot (t i)) :=
    Slot.Same.sum fun i _ => (z i).same _ _
  have resp := Grid.responses W k
  have ha' := ha.trans (Slot.Same.sum fun i _ => (a i).same 1 (t i))
  have eq := ShearProof.block (Z := 0) (R := E) resp a z t (fun i => r.pos (ht i)) Finset.univ
    (by rw [zero_add]; exact gw.change ((ha'.add_right _).add_right _))
  simp only [zero_add] at eq
  rw [← Grid.response, eq]
  have gz : W.Runs ((∑ i, (z i).slot (t i)) + (L + E)) := by
    rw [← add_assoc, add_comm _ L]
    exact gw.change ((hz'.add_left _).add_right _)
  rw [← resp.spectator gz (ha.add_right E), Grid.response]
  simpa only [Finset.card_univ, Fintype.card_fin] using prod_est hp hf z t ht _ (hf.change g hz')

end Product

/-! ## Initial examples -/

variable {q : Pairs} {pool : Set ℕ}

theorem run_two (q : Pairs) (k : Kinds) (i)
    : q.run k i 2 = (q.atom k i).slot 1 + (q.atom k (i + 1)).slot 1 := by
  rw [q.run_succ _ _ 1, q.run_one]

theorem run_split (q : Pairs) (k : Kinds) (i n)
    : q.run k 0 (i + n) = q.run k 0 i + q.run k i n := by
  rw [q.run_add, zero_add]

theorem suffix_shape (hp : q.Valid k pool) (i n)
    : (q.run k i n).shape = k.coord (q.axes (i + n) \ q.axes i) := by
  have e := hp.run_shape (i + n)
  rw [run_split, Slot.shape_add, hp.run_shape] at e
  have g : k.coord (q.axes (i + n)) = k.coord (q.axes i) + k.coord (q.axes (i + n) \ q.axes i) := by
    rw [← k.coord_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (q.axes_mono (Nat.le_add_right ..))]
  have e' := congrArg Shape.I (e.trans g)
  rw [Shape.I_add, Shape.I_add] at e'
  exact Shape.I_injective (add_left_cancel e')

theorem initial
    (hp : q.Valid k pool) (hy : Y.Trailing k q.pad) (hz : GridOutput k q Y)
    : ∃ H : Head k,
      H.slot = q.run k 0 2
        ∧ ∃ S > (0 : ℝ), ∀ r : Round, ∀ m, ∃ n ≥ m, ∃ V : PadGrid T C,
          V.Runs q.pad Y (H.slot + q.run k 2 n)
            ∧ 0 ≤ (H.report V.ground (q.run k 2 n)).obj r S := by
  obtain ⟨test, ht, S, hS, get⟩ := hz
  let H : Head k := ⟨q.atom k 0, q.atom k 1, test, by rw [← run_two q k 0, hp.run_shape]; exact ht⟩
  have head : H.slot = q.run k 0 2 := (run_two ..).symm
  refine ⟨H, head, S, hS, ?_⟩
  intro r m
  obtain ⟨i, hi, V, g, paid⟩ := get (2 + m)
  obtain ⟨n, rfl⟩ : ∃ n, i = 2 + n := ⟨i - 2, by omega⟩
  let R := q.run k 2 n
  have sl : q.run k 0 (2 + n) = H.slot + R := by rw [run_split, head]
  rw [← hp.run_shape, ← hp.run_pair, sl] at g
  have ind : (H.slot + R).Independent := sl ▸ hp.run_independent _
  have apart : (H.slot + R).shape.Apart (k.coord q.pad) := by
    rw [← sl, hp.run_shape]
    exact k.apart_coord (hp.disjoint_axes_pad _)
  have runs := g.runs ind apart hy one_pos
  have mass := g.good_ground.massAt ind
  refine ⟨n, by omega, V, runs, r.obj_nonneg ?_⟩
  have split : H.a.slot 1 + (H.b.slot 1 + R) = H.slot + R := (add_assoc ..).symm
  have g' : V.ground.Runs (H.a.slot 1 + (H.b.slot 1 + R)) := split.symm ▸ runs.ground
  have same := H.a.same 1 r.stress
  rw [gap, height, ← mul_one_sub, ← H.a.area g'.ind.left r.stress_pos]
  refine le_trans (add_le_add_left (g'.deficit_std same) 2) ?_
  have suffix : H.b.slot 1 + R = q.run k 1 (1 + n) := by rw [q.run_add, q.run_one]
  change _ ≤ S * V.ground.scoreAt H.test H.slot R
  rw [runs.ground.score_std H.good, split, mass, ← sl, hp.run_shape, suffix, suffix_shape hp,
    suffix_shape hp 2 n, ← add_assoc]
  apply paid
  rw [← hp.run_shape, sl, ← split]
  exact same.valid_width.mono (Shape.fits_add_left ..)

/-! ## Reliable tail and conclusion -/

theorem flat_tail
    {P : Grid T C → Slot k → Prop} {r h} (hf : Healthy P r h)
    (hp : q.Valid k pool)
    {col : Color} (hc : ∀ i ∈ pool, k i = true → color i = col)
    {i b} (hb : 2 ≤ b)
    {W : Grid T C} (hw : P W (q.run k i b))
    : r.Flat h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [q.run_add, add_comm] at hw
  have g := hf.after hw
  rw [run_two] at g
  refine flatness hf _ _ g (col := col) (p := q.axes (i + 2)) ?_ ?_
  · rw [← run_two, ← hp.run_shape, run_split, Slot.shape_add]
    exact Shape.fits_add_right ..
  · exact fun _ hj => hc _ (hp.axes_sub _ hj)

end Optimize
end Couple
end OAI.NumberTheory.BSD.RADCOM.C05

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple
open Optimize Grid

/-- Extract bounded witnesses for every round with a uniform gap from one. -/
public theorem finiteWitness
    {T : Tower} [T.Laws]
    {C : Sheet} [Ambient C]
    {k pool} {q : Pairs} (hp : q.Valid k pool)
    {col : Color} (hc : ∀ i ∈ pool, k i = true → color i = col)
    {Y : PadGrid T C} (hy : Y.Trailing k q.pad) (hz : GridOutput k q Y)
    {b : ℕ} (hb : 2 ≤ b)
    : ∃ (M : ℝ), ∃ η > (0 : ℝ), ∀ r : Round, ∃ (W : PadGrid T C) (h : ℚ → ℝ),
      W.Runs q.pad Y (q.run k 0 b) ∧ Profile h ∧ r.Flat h ∧ gap h r.stress ≤ M ∧ h 1 ≤ 1 - η
        ∧ ∀ a : Fin b → AtomPair k,
          (q.run k 0 b).Same (∑ i, (a i).slot 1)
            → ∀ t : Fin b → ℚ,
              (∀ i, t i ∈ r.tests)
                → |W.ground.dens (∑ i, (a i).slot (t i)) - ∏ i, h (t i)| ≤ b * r.err := by
  obtain ⟨H, head, S, hS, start⟩ := initial hp hy hz
  have good : H.test.Balanced H.slot.shape := H.good
  let M := H.test.bound H.slot.shape
  have bound {W : Grid T C} {R : Slot k} (g : W.Runs (H.slot + R))
      : W.scoreAt H.test H.slot R ≤ M :=
    (le_abs_self _).trans (good.abs_eval_le g.flip.after.toIsGrid)
  obtain ⟨δ, hδ, gap_bound⟩ := detect (T := T) (C := C) good (one_div_pos.mpr hS)
  refine ⟨S * M, δ / 2, by positivity, ?_⟩
  intro r
  -- Optimize. Core extras A, tail R of b atoms.
  obtain ⟨n, hn, V, hv, hnn, opt⟩ :=
    r.exists_reliable (α := PadGrid T C)
      (fun n W => W.Runs q.pad Y (H.slot + q.run k 2 n))
      (fun n W => (H.report W.ground (q.run k 2 n)).obj r S)
      (start r) (r.weight * (S * M))
      (fun n W gw =>
        r.obj_bdd (J := (H.report W.ground (q.run k 2 n)).score) (H.profile gw.ground) hS.le
          (bound gw.ground))
      b b
  let A := q.run k 2 n
  let R := q.run k (2 + n) b
  have add : q.run k 2 (n + b) = A + R := q.run_add ..
  rw [add] at hv hnn opt
  let x := H.report V.ground (A + R)
  have rel : Reliable q.pad Y H A x r S := ⟨hS.le, H.profile hv.ground, opt⟩
  -- The objective bounds the gap and keeps the profile away from one.
  have bd := bound hv.ground
  have obj : gap x.profile r.stress ≤ S * M ∧ 1 / S ≤ x.score :=
    r.of_obj_nonneg rel.profile hS bd hnn
  have away : x.profile 1 ≤ 1 - δ / 2 := by
    have g : 2 * x.profile 1 - 1 ≤ 1 - δ := by
      apply (H.lower hv.ground).trans
      rw [response, dens_ratio]
      exact gap_bound hv.ground.flip.after.toIsGrid hv.ground.flip.after.pos obj.2
    linarith only [g]
  -- Core contains desired first b pairs as prefix.
  obtain ⟨d, hd⟩ : ∃ d, 2 + n = b + d := Nat.exists_eq_add_of_le (by omega)
  let L := q.run k 0 b
  let E := q.run k b d
  have core : H.slot + A = L + E := by
    change H.slot + q.run k 2 n = _
    rw [head, ← run_split, hd, run_split]
  have member : Family q.pad Y H A x (V.ground.after (L + E)) R := ⟨V, hv, rfl, by rw [core]⟩
  have healthy := rel.healthy
  have flat := flat_tail healthy hp hc hb member
  -- Return padded system after freezing E and R.
  rw [← add_assoc, core, add_right_comm] at hv
  have hv' := hv
  rw [add_assoc] at hv'
  refine ⟨V.after (R + E), x.profile, hv'.after_right, rel.profile, flat, obj.1, away, ?_⟩
  intro a ha t ht
  rw [PadGrid.ground_after]
  exact transfer rel.profile healthy hv.ground member _ (q.run_fin ..) a ha t ht

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
