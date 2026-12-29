/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Mesh
import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Literal
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Clipper

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.BSD.RADCOM.C02

open SlotsLA
open scoped Classical

variable (H : Hall) {i d : Slots}

lemma pack_shift (k i : Slots) (x : k → H.Pt i) (t : ℝ) :
    shift (H.pack k i x) t = H.pack k i (fun a => shift (x a) t) :=
  (H.stack_shift k i x t).symm

lemma pack_sups (k i : Slots) {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (x : α → k → H.Pt i) :
    H.pack k i (fun a => s.sup' hs (fun j => x j a)) =
      s.sup' hs (fun j => H.pack k i (x j)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons _ _ _ h ih => rw [Finset.sup'_cons h, ← ih, ← pack_sup]; simp_rw [Finset.sup'_cons h]

lemma pack_capped (k i : Slots) {x : k → H.Pt i} (hx : ∀ a, Capped (x a)) :
    Capped (H.pack k i x) := by
  choose l u h using hx
  exact ⟨Finset.univ.inf' Finset.univ_nonempty l, Finset.univ.sup' Finset.univ_nonempty u, H.pack_cap _ _ (fun a => InCap.mono (h a)
    (Finset.inf'_le l (Finset.mem_univ a)) (Finset.le_sup' u (Finset.mem_univ a)))⟩

/-- Swap active indices on selected blocks after repetition. -/
abbrev twist (k d i : Slots) (on : k → Bool) : Equiv.Perm (d.prod (k.prod (d.prod i))) where
  toFun p := if on p.2.1 then (p.2.2.1, p.2.1, p.1, p.2.2.2) else p
  invFun p := if on p.2.1 then (p.2.2.1, p.2.1, p.1, p.2.2.2) else p
  left_inv := by intro p; by_cases h : on p.2.1 <;> simp [h]
  right_inv := by intro p; by_cases h : on p.2.1 <;> simp [h]

abbrev blow (k d i : Slots) (on : k → Bool) (x : H.Pt (k.prod (d.prod i))) :=
  H.perm (twist k d i on) (H.rep d x)

lemma blowRow (k d i : Slots) (on : k → Bool) :
    RowMap (H.blow k d i on) :=
  (H.permRow _).comp (H.repRow _)

abbrev flipIf (d i : Slots) (b : Bool) : Equiv.Perm (d.prod (d.prod i)) :=
  if b then swapOut d d i else .refl _

lemma blow_pack (k d i : Slots) (on : k → Bool) (x : k → H.Pt (d.prod i)) :
    H.blow k d i on (H.pack k _ x) =
      H.bp k (fun c => if on c then H.flip (H.rep d (x c)) else H.rep d (x c)) := by
  have sel (c) : (if on c then H.flip (H.rep d (x c)) else H.rep d (x c)) =
      H.perm (flipIf d i (on c)) (H.rep d (x c)) := by
    unfold flipIf
    split
    · rfl
    · exact (H.faces _).ext ((H.faces _).perm _) (fun _ _ => Iff.rfl)
  simp_rw [sel]
  apply (((Face.pack _ _ (fun _ => H.faces _)).rep _).perm _).ext
    ((Face.pack _ _ (fun _ => ((H.faces _).rep _).perm _)).perm _)
  intro n u
  refine forall_comm.trans (forall_congr' (fun c => forall_congr' (fun a => ?_)))
  by_cases hc : on c <;> simp [twist, flipIf, hc, swapOut]

lemma rep_pack (k d i : Slots) (x : k → H.Pt i) :
    H.rep d (H.pack k i x) = H.bp k (fun c => H.rep d (x c)) :=
  ((Face.pack _ _ (fun _ => H.faces _)).rep d).ext
    ((Face.pack _ _ (fun _ => (H.faces _).rep d)).perm _) (fun _ _ => forall_comm)

variable {H}

namespace Segment

variable {q : Request} (s : Segment H q) (G : Gauge q.p)
local notation "dQ" => fins q.D

abbrev blocks (_s : Segment H q) (G : Gauge q.p) := paired G.Nodes
abbrev ids (_s : Segment H q) (G : Gauge q.p) := Slots.of (Option G.Nodes)
abbrev inner := (s.blocks G).prod ((dQ).prod s.i)

/-- Store the meet in each auxiliary block. Every shear used below fixes
the resulting stack because its source lies below the primary block. -/
def base : s.blocks G → H.Pt ((dQ).prod s.i)
  | (true, _) => s.a
  | (false, j) => s.a ⊓ shift s.b (- G.u j)

lemma base_capped (c) : Capped (s.base G c) := by
  rcases c with ⟨_ | _, j⟩
  · exact s.capA.inf (s.capB.shift _)
  · exact s.capA

/-- Every line uses the same speeds. -/
def moving (t : ℝ) (c : s.blocks G) :=
  shift (s.base G c) (t * if c.1 then -20 else G.u c.2)

/-- Use one bare stack and one simultaneous shear per cyclic offset.
Every primary row receives each auxiliary row exactly once. -/
def mixBy : s.ids G → (s.blocks G).GLQ
  | none => LinearEquiv.refl ..
  | some k => shear (Equiv.addRight k)

abbrev y := H.pack _ _ (s.base G)

def line (w : s.ids G) (t : ℝ) :=
  H.act _ (s.mixBy G w) (H.pack _ _ (s.moving G t))

lemma line_literal (w) : H.Literal _ (s.line G w) :=
  (literal_stack _ _ (s.base G) (fun c => if c.1 then -20 else G.u c.2)).mix _

lemma line_bounds (w) {t : ℝ} (ht : 0 ≤ t) :
    shift (s.y G) (-20*t) ≤ s.line G w t ∧ s.line G w t ≤ shift (s.y G) (20*t) := by
  have e : H.act _ (s.mixBy G w) (s.y G) = s.y G := by
    cases w with
    | none => exact H.act_refl _
    | some k =>
      refine eq_of_len_eq ?_ ((H.actRow _ _).len_eq _)
      rw [← sup_eq_right, mixBy, y, shear_pack]
      congr 1
      funext ⟨b, j⟩
      cases b <;> simp [joined, base]
  rw [line, ← e, ← (H.actRow _ _).shift_eq, ← (H.actRow _ _).shift_eq,
    y, pack_shift, pack_shift, mul_comm (-20) t, mul_comm 20 t]
  have h (c : s.blocks G) : -20 ≤ (if c.1 then -20 else G.u c.2) ∧
      (if c.1 then -20 else G.u c.2) ≤ 20 := by
    split
    · norm_num
    · exact G.limits _
  exact ⟨(H.actRow _ _).mono (H.pack_le _ _ fun c =>
    monotone_shift _ (mul_le_mul_of_nonneg_left (h c).1 ht)),
    (H.actRow _ _).mono (H.pack_le _ _ fun c =>
    monotone_shift _ (mul_le_mul_of_nonneg_left (h c).2 ht))⟩

def target (t : ℝ) (c : s.blocks G) :=
  if c.1 then s.interpolant G t else s.moving G t c

lemma line_sup (t) :
    Finset.univ.sup' Finset.univ_nonempty (fun w => s.line G w t) =
      H.pack _ _ (s.target G t) := by
  let F (k : G.Nodes) := joined (Equiv.addRight k) (s.moving G t)
  have corners (k : G.Nodes) : H.pack _ _ (F k) = s.line G (some k) t ⊔ s.line G none t := by
    rw [line, line, mixBy, mixBy, act_refl]
    exact (shear_pack ..).symm
  have eq : s.target G t = fun c => Finset.univ.sup' Finset.univ_nonempty (fun k => F k c) := by
    funext ⟨b, j⟩
    cases b
    · simp [target, F, joined]
    refine eq_of_forall_ge_iff fun z => ?_
    change s.interpolant G t ≤ z ↔ _
    rw [s.interpolant_le G, Finset.sup'_le_iff]
    constructor
    · intro h k _
      exact sup_le ((Mesh.first s.close.1 t).symm.le.trans (h 0)) (h (j + k))
    · intro h l
      have m := (sup_le_iff.mp (h (l - j) (Finset.mem_univ _))).2
      change s.moving G t (false, l) ≤ z
      simpa using m
  rw [eq, pack_sups]
  simp_rw [corners]
  refine eq_of_forall_ge_iff fun z => ?_
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left, sup_le_iff]
  refine ⟨fun h k => ⟨h _, h _⟩, fun h w => ?_⟩
  cases w with
  | none => exact (h 0).2
  | some k => exact (h k).1

abbrev up : H.Pt (s.inner G) → H.Pt ((dQ).prod (s.inner G)) := H.blow _ _ _ Prod.fst

lemma up_start : s.up G (s.y G) = H.rep dQ (s.y G) := by
  rw [up, y, blow_pack, rep_pack]
  congr 1
  funext c
  rcases c with ⟨_ | _, j⟩
  · rfl
  · exact s.passive

lemma dp_up (k : Slots) (g : (k.prod dQ).GLQ) (t : ℝ) :
    H.dp k dQ _ g (s.up G (H.pack _ _ (s.target G t))) =
      H.dp k dQ _ g (s.interpolant G t) / Real.sqrt 2 := by
  let x (c : s.blocks G) :=
    if c.1 then H.flip (H.rep dQ (s.target G t c)) else H.rep dQ (s.target G t c)
  let f (c : Bool × G.Nodes) := H.dp k dQ _ g (x c)
  let D := H.dp k dQ _ g (s.interpolant G t)
  have prim (j) : f (true, j) = D :=
    H.dp_bp_const k dQ g (s.interpolant G t)
  have aux (j) : f (false, j) = 0 :=
    (H.passive_rep dQ (s.target G t (false, j))).dp ..
  apply (sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg (by positivity))).mp
  rw [up, blow_pack, H.dp_bp, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  change (∑ c, f c ^ 2) / Fintype.card (Bool × G.Nodes) = D ^ 2 / 2
  rw [Fintype.sum_prod_type]
  simp [prim, aux]
  field_simp

abbrev ray (w : s.ids G) (t : ℝ) := s.up G (s.line G w t)

lemma ray_literal (w) : H.Literal _ (s.ray G w) :=
  ((s.line_literal G w).rep dQ).perm _

lemma ray_bounds (w) {t : ℝ} (ht : 0 ≤ t) :
    shift (H.rep dQ (s.y G)) (-20*t) ≤ s.ray G w t ∧
      s.ray G w t ≤ shift (H.rep dQ (s.y G)) (20*t) := by
  have r : RowMap (s.up G) := H.blowRow ..
  obtain ⟨h, k⟩ := s.line_bounds G w ht
  rw [← s.up_start G, ← r.shift_eq, ← r.shift_eq]
  exact ⟨r.mono h, r.mono k⟩

lemma ray_zero (w) : s.ray G w 0 = H.rep dQ (s.y G) := by
  have h := s.ray_bounds G w (t := 0) le_rfl
  rw [mul_zero, mul_zero, shift_zero] at h
  exact le_antisymm h.2 h.1

lemma separates_ray :
    H.Separates q (s.inner G)
      (fun t => Finset.univ.sup' Finset.univ_nonempty (fun w => s.ray G w t)) := by
  intro t ht ht'
  have r : RowMap (s.up G) := H.blowRow ..
  simp_rw [ray, ← r.sup_nonempty, s.line_sup G, s.dp_up]
  exact s.interpolant_meets G ⟨t, ht.le, ht'⟩ ht

def witness : H.Witness q where
  i := s.inner G
  y := s.y G
  capped := H.pack_capped _ _ (s.base_capped G)
  rays := s.ids G
  z := s.ray G
  zero := s.ray_zero G
  literal := s.ray_literal G
  bound w t ht := by rw [s.ray_zero]; exact s.ray_bounds G w ht
  separates := s.separates_ray G

end Segment

/-- One ray for the bare stack, plus one per node of the uniform mesh. -/
public theorem segment_witness {H : Hall} {q : Request} (s : H.Segment q) :
    ∃ w : H.Witness q, Fintype.card w.rays = 40000000000 + 160 * (q.p + 1) + 2 := by
  refine ⟨s.witness (Gauge.standard q.p), ?_⟩
  change Fintype.card (Option (Fin ((Gauge.standard q.p).n + 1))) = _
  rw [Fintype.card_option, Fintype.card_fin]
  rfl

public theorem segment_api : SegmentAPI where
  segment h := h.elim fun s => (segment_witness s).nonempty

end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
