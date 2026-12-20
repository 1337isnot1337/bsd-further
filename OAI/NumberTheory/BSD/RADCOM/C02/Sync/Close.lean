/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.HeckeWeil.AR.Fold
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Shear
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Song

/-!
# Completion and isometry

A halving argument supplies chord closure; the same argument
proves that synchronized valuations imply synchronized distances.

-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {F : Frame} {A B : F}
variable {J : Type} [Fintype J] [Nonempty J] {W : J → Web F} [∀ j, Lat (W j)]
variable {T : Pool (band W)}

variable [Copies F] [∀ j, Blocks (W j)] [∀ j, Conic (W j)]
variable {P : Pool (band W)}

section

structure Floor (P : Pool (band W)) : Prop extends Dance P where
  closed (A : F) : IsClosed (P A)
  tight {A : F} {x : band W A} : x ∈ P A → Tight x
  sync {A : F} {x : band W A} : x ∈ P A → ∀ j, len (coord j x) = len x

namespace Floor
variable (p : Floor P) (j : J) {x y : band W A}
include p

/-- Folding preserves the squared-distance discrepancy, which vanishes
when both endpoints converge to the same midpoint. -/
lemma midpoint (hx : x ∈ P A) (hy : y ∈ P A) :
    halfChord x y ∈ P A ∧ dist (coord j x) (coord j y) = dist x y := by
  let gap (q : band W A × band W A) :=
    dist q.1 q.2 ^ 2 - dist (coord j q.1) (coord j q.2) ^ 2
  have hc := (coord_lipschitz (W := W) (A := A) j).continuous
  have hg : Continuous gap :=
    ((continuous_fst.dist continuous_snd).pow _).sub
      (((hc.comp continuous_fst).dist (hc.comp continuous_snd)).pow _)
  have step (l : List ℝ) :
      Fold.run l (x, y) ∈ (P A ×ˢ P A) ∩ {q | gap q = gap (x, y)} := by
    induction l with
    | nil => exact ⟨⟨hx, hy⟩, rfl⟩
    | cons r l ih =>
      obtain ⟨⟨ha, hb⟩, e⟩ := ih
      have a := p.shifts ha r
      have b := p.shifts hb (-r)
      refine ⟨⟨p.meet a b, p.join a b⟩, Eq.trans ?_ e⟩
      simp only [gap, Fold.run, Fold.step, coord_inf, coord_sup, dist_inf_sup,
        coord_shift, dist_sq_shift_both, p.sync ha, p.sync hb, Lat.rate_one]
      ring
  have h := closure_minimal (Set.range_subset_iff.mpr step)
    (((p.closed _).prod (p.closed _)).inter (isClosed_eq hg continuous_const))
    (Fold.limit (p.tight hx) (p.tight hy))
  refine ⟨h.1.1, ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp ?_)).symm⟩
  simpa [gap] using Eq.symm h.2

lemma cadd_mem (hx : x ∈ P A) (hy : y ∈ P A) : cadd x y ∈ P A :=
  p.scales _ (p.midpoint Classical.ofNonempty hx hy).1

lemma isometric (hx : x ∈ P A) (hy : y ∈ P A) :
    dist (coord j x) (coord j y) = dist x y :=
  (p.midpoint j hx hy).2

lemma chord_mem (hx : x ∈ P A) (hy : y ∈ P A) (t : unitInterval) : chord x y t ∈ P A := by
  rw [chord_eq_cadd]
  exact p.cadd_mem (p.scales _ hx) (p.scales _ hy)

lemma tensor_mem (hx : x ∈ P A) {z} (hz : z ∈ P B) : x ⊗ᵍ z ∈ P _ := by
  have h := p.acts (F.swap ..) (p.pad hz A)
  rw [Web.act_swap] at h
  have e := p.cadd_mem (p.pad hx B) h
  rwa [← ten_cadd, cadd_zero, zero_cadd] at e

end Floor
end

omit [Copies F] [∀ j, Blocks (W j)] [∀ j, Conic (W j)] in
lemma band_tight {x : band W A} (h : ∀ j, Tight (coord j x)) : Tight x :=
  have t : Tendsto (fun t => clip x (-t) t) atTop (𝓝 x) := band_tendsto (fun j => (h j).tendsto_clip)
  isClosed_tight.mem_of_tendsto t (.of_forall (fun _ => (capped_clip ..).tight))

lemma step_floor (t : Tests T) (b : P ≤ good T) (p : Dance P) :
    Floor (fun A => closure (P A)) where
  acts g _ hx := map_mem_closure ((band W).continuous_act _) hx (fun _ => p.acts g)
  mixes I g _ hx := map_mem_closure (continuous_mix ..) hx (fun _ => p.mixes I g)
  layers := by
    intro A I x hx
    apply map_mem_closure (s := Set.univ.pi (fun _ => P A)) (continuous_stack I)
    · rw [closure_pi_set]
      exact fun i _ => hx i
    · exact fun y hy => p.layers I (fun i => hy i trivial)
  scales s _ hx := map_mem_closure (f := dil s) (by fun_prop) hx (fun _ => p.scales s)
  shifts hx s := map_mem_closure (f := (shift · s)) (by fun_prop) hx (fun _ hy => p.shifts hy s)
  pad hx B := map_mem_closure (f := (· ⊗ᵍ _)) (Isometry.continuous (Isometry.of_dist_eq fun _ _ => Web.dist_ten_r ..)) hx (fun _ hy => p.pad hy B)
  scalar A s := subset_closure (p.scalar A s)
  meet hx hy := map_mem_closure₂ continuous_inf hx hy (fun _ a _ b => p.meet a b)
  join hx hy := map_mem_closure₂ continuous_sup hx hy (fun _ a _ b => p.join a b)
  closed _ := isClosed_closure
  tight hx := closure_minimal (fun _ hy => band_tight (Good.tight (b _ hy))) isClosed_tight hx
  sync hx j := closure_minimal (fun _ hy => Good.length (b _ hy) (t.scalar ..) j)
    (isClosed_eq (continuous_len.comp (coord_lipschitz j).continuous) continuous_len) hx

section

variable {Y : Web F} [Lat Y] [Blocks Y]

/-- Test points are cue values. -/
def notesT (Y : Web F) [Lat Y] [Blocks Y] : Pool Y :=
  fun A => {x | ∃ m : Cue A, m.run Y 1 = x}

lemma scalar_T : Scalars (notesT Y) := fun A t => ⟨.anchor _ t, by simp [Cue.run]⟩

lemma tests_T : Tests (notesT Y) where
  scalar := scalar_T
  zero A := by simpa using scalar_T (Y := Y) A 0
  ten := by
    rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨.ten m n, by rw [Cue.run]⟩
  acts := by
    rintro _ _ g _ ⟨m, rfl⟩
    exact ⟨.act g m, by rw [Cue.run]⟩
  mixes := by
    rintro _ I g _ ⟨m, rfl⟩
    exact ⟨.mix I g m, by rw [Cue.run]⟩
  layers := by
    intro A I x hx
    choose m hm using hx
    exact ⟨.stack I m, by rw [Cue.run, funext hm]⟩

lemma ok_T (m : Cue A) : Tight (m.run Y 1) ∧ Center (dev (m.run Y 1)) := by
  induction m with
  | anchor _ _ =>
    rw [Cue.run]
    refine ⟨tight_anchor _, ?_⟩
    rw [anchor, dev_shift, dev_zero]
    exact center_zero
  | act g _ ih =>
    rw [Cue.run, center_act_dev]
    exact ⟨ih.1.gact g, ih.2⟩
  | ten _ _ ih ik =>
    rw [Cue.run, dev_ten]
    exact ⟨ih.1.gten ik.1, ih.2.ten ik.2⟩
  | stack I _ ih =>
    rw [Cue.run]
    exact ⟨tight_stack I (fun i => (ih i).1), center_dev_stack I (fun i => (ih i).2)⟩
  | mix I g _ ih =>
    rw [Cue.run, dev_mix, center_mix]
    exact ⟨tight_mix I g ih.1, ih.2⟩

variable [Conic Y]

lemma dil_T (m : Cue A) {t : ℝ} (ht : 0 ≤ t) :
    dil t (m.run Y 1) ∈ notesT Y _ := by
  induction m with
  | anchor _ _ => rw [Cue.run, dil_anchor ht]; exact scalar_T ..
  | act g _ ih => rw [Cue.run, ← act_dil]; exact tests_T.acts g ih
  | ten _ _ ih ik => rw [Cue.run, ← ten_dil]; exact tests_T.ten ih ik
  | stack I _ ih => rw [Cue.run, ← stack_dil]; exact tests_T.layers I ih
  | mix I g _ ih => rw [Cue.run, ← mix_dil]; exact tests_T.mixes I g ih

variable {S : Signals F} {v : Voice S Y}

def notes (v : Voice S Y) : Pool Y := fun _ => {x | ∃ z, note v z = x}

lemma notes_var (x : S.Var A) : v x ∈ notes v A :=
  ⟨.var x 1 one_pos, by simp [note]⟩

lemma notes_T : notesT Y ≤ notes v := by
  rintro _ _ ⟨m, rfl⟩
  exact ⟨.cue m, by rw [note]⟩

lemma notes_ten {x y} (hx : x ∈ notes v A) (hy : y ∈ notes v B) :
    x ⊗ᵍ y ∈ notes v _ := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨.ten z w, by rw [note]⟩

lemma notes_scales : Scales (notes v) := by
  rintro _ t _ ⟨z, rfl⟩
  rcases le_or_gt t 0 with d|d
  · rw [dil_nonpos d]
    exact notes_T _ (tests_T.zero _)
  induction z with
  | cue m => rw [note]; exact notes_T _ (dil_T m d.le)
  | ten _ _ ih ik => rw [note, ← ten_dil]; exact notes_ten ih ik
  | var x s hs =>
    exact ⟨.var x (t*s) (mul_pos d hs), by rw [note, note, dil_dil d.le hs.le]⟩

end

variable {S : Signals F} {s : J → Singer S}

abbrev music (s : J → Singer S) : Web F := band (fun j => (s j).W)
def voices (s : J → Singer S) : Voice S (music s) := fun x => assemble (fun j => (s j).v x)


omit [∀ j, Conic (W j)] in
@[simp] lemma coord_cue (j : J) (m : Cue A) (t : ℝ) :
    coord j (m.run (band W) t) = m.run (W j) t := by
  induction m <;> simp [Cue.run, *]

lemma coord_note (j : J) (z : Broadcast S A) :
    coord j (note (voices s) z) = note (s j).v z := by
  induction z with
  | var x _ _ => simp [note, voices]
  | cue m => rw [note, note, coord_cue]
  | ten _ _ ih ik => rw [note, note, coord_ten, ih, ik]

omit [Fintype J] [Nonempty J] in
lemma ok_note (h : Harmony s) (j : J) (z : Broadcast S A) :
    Tight (note (s j).v z) ∧ Center (dev (note (s j).v z)) := by
  induction z with
  | cue m => rw [note]; exact ok_T m
  | ten _ _ ih ik =>
    rw [note, dev_ten]
    exact ⟨ih.1.gten ik.1, ih.2.ten ik.2⟩
  | var x r _ =>
    rw [note, dev_dil]
    exact ⟨(h.tight j x).dil _, (h.center j x).dil _⟩

lemma notes_fine (h : Harmony s) : notes (voices s) ≤ fine (notesT (music s)) := by
  rintro A _ ⟨z, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    rw [coord_note]
    exact (ok_note h j z).1
  · rintro _ ⟨m, rfl⟩ j k
    rw [coord_note, coord_note, coord_cue, coord_cue]
    exact h.pair ..
  · intro j
    rw [coord_note]
    exact (ok_note h j z).2

lemma of_floor {Q : Pool (music s)} (p : Floor Q)
    (v : ∀ {A} (x : S.Var A), voices s x ∈ Q A) : Nonempty (Song s) := by
  have inst (A) : Region.Pointed (Q A) := ⟨by simpa using p.scalar A 0⟩
  have : Subweb Q := ⟨p.acts, fun hx hy => p.tensor_mem hx hy⟩
  have inst (A) : Region.Geo (Q A) := ⟨p.closed _, fun _ hx _ hy => p.chord_mem hx hy⟩
  have inst (A) : Region.Lat (Q A) := ⟨p.meet, p.join⟩
  have inst (A) : Region.ShiftClosed (Q A) := ⟨p.shifts⟩
  have inst (A) : Region.DilClosed (Q A) := ⟨fun hx t => p.scales t hx⟩
  have inst (A) : Region.NoTail (Q A) := ⟨p.tight⟩
  have : Subweb.ArrayClosed Q := ⟨fun I _ _ => p.layers I, fun I _ g => p.mixes I g⟩
  let play (j) : Emb ((music s).sub Q) (s j).W :=
    { map := fun x => coord j x.val
      zero := fun _ => rfl
      dist := fun x y => p.isometric j x.mem y.mem
      ten := fun _ _ => rfl
      act := fun _ _ => rfl }
  exact ⟨{
    W := (music s).sub Q
    v := fun x => ⟨_, v x⟩
    play := play
    law := fun _ => ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
    var := fun _ _ _ => rfl }⟩

/-- Synchronized cone subweb exists under pairing agreement. -/
public theorem Harmony.song (h : Harmony s) : Nonempty (Song s) := by
  obtain ⟨Q, sq, qg, q⟩ := dance tests_T notes_T (notes_fine h) notes_scales notes_ten
  exact of_floor (step_floor tests_T qg q) (fun x => subset_closure (sq _ (notes_var x)))

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
