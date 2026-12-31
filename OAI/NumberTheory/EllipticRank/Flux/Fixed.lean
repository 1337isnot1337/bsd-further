/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Flux.Wheel
import OAI.NumberTheory.EllipticRank.HX.Tail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

namespace Wheel

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G}
  {Ω I : NSA.Obj.{0}} {D : ℕˢ} {X Y V Z : C.Obj} [G.Small I]

abbrev OddStock (X : C.Obj) := (Hom.id X + Hom.id X).Injective

open HX.Obj

/-- If doubling injective, can halve within every cut (dimension). -/
theorem half (h : OddStock X) (U : X.Sub) (x : X.El s) (hx : x+x ∈ₕ U) : x ∈ₕ U := by
  have e : (Hom.id X + Hom.id X).image U = U := by
    refine Sub.eq_of_le_of_dim_ge ?_ (h.dim_image U).ge
    rw [Hom.image_le]
    intro t y hy
    simpa using U.add_mem hy hy
  rw [← h.apply_mem_image,e]
  simpa using hx

theorem odd_power (h : OddStock V) : OddStock (V.pow I) := by
  rw [OddStock,Hom.injective_iff_top]
  intro x y e
  ext i
  apply h
  simpa using congrArg (fun z => El.eval z i) e

abbrev Stays (U : X.Sub) (f : X ⟶ₕ X) := f.image U ≤ U

theorem Stays.mem {U : X.Sub} {f : X ⟶ₕ X} (p : Stays U f)
    {x : X.El s} (hx : x ∈ₕ U) : f x ∈ₕ U :=
  p (f.mem_image_of_mem hx)

/-- Factor a stable cut in a product along a sign flip. -/
theorem halve (h : OddStock X) (W : (X ×ₕ Y).Sub)
    (flip : Stays W ((-Hom.id X).prod (Hom.id Y))) :
    W = ((Hom.fst X Y).image W).prod ((Hom.snd X Y).image W) := by
  have cut (z : (X ×ₕ Y).El ⊤) (hz : z ∈ₕ W) : z.fst.pair 0 ∈ₕ W := by
    let T := ((Hom.id X).pair (0 : X ⟶ₕ Y)).preimage W
    have m : z.fst ∈ₕ T := by
      apply half h
      unfold T
      rw [Hom.mem_preimage]
      convert W.sub_mem hz (flip.mem hz) using 2
      ext <;> simp
    simpa [T] using m
  ext z
  rw [Sub.mem_prod,Hom.mem_image,Hom.mem_image]
  constructor
  · exact fun hz => ⟨⟨z,hz,by simp⟩,⟨z,hz,by simp⟩⟩
  · simp only [Hom.fst_apply,Hom.snd_apply]
    rintro ⟨⟨a,ha,e⟩,⟨b,hb,d⟩⟩
    convert W.add_mem (cut a ha) (W.sub_mem hb (cut b hb)) using 2
    ext <;> simp [e,d]

theorem Stays.push {U : X.Sub} {f : X ⟶ₕ X} (p : Stays U f) {g : Y ⟶ₕ Y} {q : X ⟶ₕ Y}
    (e : g.comp q = q.comp f) : Stays (q.image U) g := by
  rw [Stays,← Hom.image_comp,e,Hom.image_comp]
  exact q.image_mono p

variable (w : Wheel Ω I D) (b : fixed Bool) {W : (V.pow I).Sub}

/-- Clearing a different slot preserves the possible values at `i`.
Subtract the sign change that negates `i` and fixes `j`. This preserves the
zeros on `p` and doubles the value at `i`, which we can halve in the image. -/
private theorem clear_slot (h : OddStock V) (q : ∀ a, Stays W (w.row V b a))
    (p : IPred I) {i j : I} (hne : i ≠ j) :
    (Hom.eval _ i).image (W.tail p) ≤ (Hom.eval _ i).image (W.tail (IPred.plus j p)) := by
  obtain ⟨a, src, hi, hj⟩ : ∃ a, (∀ k, w.src a k = k) ∧ w.mute b a i ∧ ¬ w.mute b a j := by
    standardize with hne
    exact w.separate b i j hne
  rw [Hom.image_le_iff]
  intro x hx
  rw [Sub.mem_tail] at hx
  obtain ⟨hx, zero⟩ := hx
  apply half h
  refine Hom.mem_image.mpr ⟨x - w.row V b a x, ?_, ?_⟩
  · rw [Sub.mem_tail]
    refine ⟨W.sub_mem hx ((q a).mem hx), ?_⟩
    intro k hk
    rw [El.eval_sub, eval_row, src]
    rcases IPred.mem_plus.mp hk with rfl | hk
    · simp [hj]
    · simp [zero k hk]
  · simp [eval_row, src, hi]

/-- The slots in `p` other than `i`. -/
@[internal] private def offSlot (i : I) (p : IPred I) : IPred I := ★(fun j => j ≠ i ∧ p j)

/-- Telescope the projected dimension as we clear all slots except `i`.
The remaining vectors are supported at `i` and realize its entire image. -/
theorem stays_cell (h : OddStock V) (q : ∀ a, Stays W (w.row V b a)) (i : I) :
    (Hom.single (fun _ => V) i).image ((Hom.eval _ i).image W) ≤ W := by
  have step (p : IPred I) (j : I) :
      (Hom.eval _ i).image (W.tail (offSlot i p)) ≤
        (Hom.eval _ i).image (W.tail (offSlot i (IPred.plus j p))) := by
    by_cases e : i = j
    · have same : offSlot i (IPred.plus j p) = offSlot i p := by
        standardize with e
        ext
        grind
      rw [same]
    · have add : offSlot i (IPred.plus j p) = IPred.plus j (offSlot i p) := by
        standardize with e
        ext
        grind
      rw [add]
      exact w.clear_slot b h q _ e
  have d := ipred_telescope (fun p => -((Hom.eval _ i).image (W.tail (offSlot i p))).dim)
    (fun p j _ => neg_le_neg (Sub.dim_mono (step p j)))
  have start : offSlot i IPred.emptyP = IPred.emptyP := by
    standardize
    ext
    simp
  rw [start, W.tail_emptyP, neg_le_neg_iff] at d
  have same := Sub.eq_of_le_of_dim_ge ((Hom.eval _ i).image_mono (W.tail_le _)) d
  rw [← same, ← Hom.image_comp, Hom.image_le_iff]
  intro x hx
  rw [Sub.mem_tail] at hx
  obtain ⟨hx, zero⟩ := hx
  suffices Hom.single (fun _ => V) i (x.eval i) = x by
    rwa [Hom.comp_apply, Hom.eval_apply, this]
  ext j
  by_cases e : j = i
  · subst j
    rw [Hom.eval_single_self]
  · have hj : j ∈ offSlot i IPred.fullP := by
      standardize with e
      simp [e]
    rw [Hom.eval_single_of_ne e, zero j hj]

/-- Stability under slot projectors gives product form;
  transitivity makes components equal. -/
theorem uniform [Nonempty I] (h : OddStock V)
    (q : ∀ a, Stays W (w.row V b a)) :
    ∃ U : V.Sub, W = U.pow I := by
  have e (i j : I) : (Hom.eval _ j).image W ≤ (Hom.eval _ i).image W := by
    obtain ⟨a,r⟩ : ∃ a, w.src a i = j := by standardize; exact w.transit i j
    rw [Hom.image_le]
    intro s x hx
    rw [Hom.mem_preimage,Hom.eval_apply]
    have t := (Hom.eval _ i).mem_image_of_mem ((q a).mem hx)
    rw [Hom.eval_apply,eval_row,r] at t
    split at t <;> simpa using t
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨(Hom.eval _ i).image W,le_antisymm ?_ ?_⟩
  · rw [Sub.le_iff]
    intro x hx
    rw [Sub.mem_pi]
    exact fun j => (e i j) (Hom.mem_image.mpr ⟨x,hx,by simp⟩)
  · rw [Sub.pow, Sub.pi_eq_join]
    exact Sub.join_le (fun j => ((Hom.single _ j).image_mono (e j i)).trans (w.stays_cell b h q j))

theorem isolate :
    ∃ a, (w.row V b a = -Hom.id _) ∧ ∀ c, c ≠ b → w.row V c a = Hom.id _ := by
  obtain ⟨a,l,r⟩ : ∃ a, (∀ i, w.src a i = i) ∧ ∀ c i, w.mute c a i ↔ c = b := by
    standardize; exact w.isolate b
  refine ⟨a,?_,fun c hc => ?_⟩
  · ext x i; simp [eval_row,r,l]
  · ext x i; simp [eval_row,r,hc,l]

theorem peel [Nonempty I] (h : OddStock V) (s : Ω → (Z ⟶ₕ Z))
    {T : (V.pow I ×ₕ Z).Sub}
    (q : ∀ a, Stays T ((w.row V b a).prod (s a)))
    (e : ∃ a, w.row V b a = -Hom.id _ ∧ s a = Hom.id _) :
    ∃ U : V.Sub, ∃ R : Z.Sub, T = (U.pow I).prod R ∧ ∀ a, Stays R (s a) := by
  obtain ⟨a,f,r⟩ := e
  have sp := halve (odd_power h) T (by simpa [f,r] using q a)
  obtain ⟨U,u⟩ := w.uniform b h (W := (Hom.fst _ _).image T) (fun g =>
    (q g).push (by apply Hom.ext; intro x; simp))
  rw [u] at sp
  exact ⟨U,_,sp,fun g => (q g).push (by apply Hom.ext; intro x; simp)⟩

/-- Every symmetric cut has diagonal form. -/
theorem unfold_swing [Nonempty I] (h : OddStock V)
    {T : (V.pow I ×ₕ (V.pow I ×ₕ Z)).Sub}
    (q : ∀ a, (w.swing V Z a).image T = T) :
    ∃ U S : V.Sub, ∃ R : Z.Sub, T = (U.pow I).prod ((S.pow I).prod R) := by
  obtain ⟨a,f,d⟩ := w.isolate (V := V) (std false)
  obtain ⟨U,L,t,k⟩ := w.peel (std false) h
    (fun g => (w.row V (std true) g).prod (Hom.id Z)) (T := T) (fun g => (q g).le)
    ⟨a,f,by
      rw [d _ (by standardize; decide)]
      apply Hom.ext; intro x; simp⟩
  obtain ⟨g,r,_⟩ := w.isolate (V := V) (std true)
  obtain ⟨S,R,l,_⟩ := w.peel (std true) h (fun _ => Hom.id Z) k ⟨g,r,rfl⟩
  exact ⟨U,S,R,by rw [t,l]⟩
