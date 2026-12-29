/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.ShelfQueue
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Filter

/-- Root of horizon. -/
def tinyHorizon : ℕˢ := ★[i := idx](rootCount i)

theorem le_tinyHorizon (n : ℕˢ) (h : ★[i := idx, H := horizonN](n^(i+1) ≤ H)) :
    n ≤ tinyHorizon := by
  unfold horizonN at h
  unfold tinyHorizon
  standardize with h; exact le_rootCount h

theorem tinyHorizon_le : tinyHorizon ≤ horizonN := by
  unfold horizonN tinyHorizon
  standardize
  exact le_trans (Nat.le_self_pow (by omega : _ + 1 ≠ (0 : ℕ)) _) (root_pow _)

private theorem repr_root : Rep .first tinyHorizon (fun s => rootCount s.idx) := by
  have r := repr_idx
  unfold tinyHorizon; transfer_rep

private theorem sat_nat (P : Requests → Hy (Set ℕ)) (h : ∀ a : Finset Requests,
    ∃ x : ℕˢ, x < tinyHorizon ∧ ∀ k ∈ a, ★[p := P k](x ∈ p)) :
    ∃ x : ℕˢ, x < tinyHorizon ∧ ∀ k, ★[p := P k](x ∈ p) := by
  classical
  choose J A rep using fun k => exists_rep_hy (P k)
  let cond (w : World) k := A k (trim (J k) w)
  let R (k : Requests) (w : World) (v : ℕ) := v < rootCount w.idx ∧ v ∈ cond w k
  have finite (a : Finset Requests) : ∀ᶠ w in full, ∃ v, ∀ k ∈ a, R k w v := by
    obtain ⟨x,l,u⟩ := h a
    obtain ⟨jx,b,r⟩ := exists_rep_hy x
    have conc : ∀ᶠ w in full, ∀ k' ∈ a, b (trim jx w) ∈ cond w k' := by
      refine (eventually_all_finite a.finite_toSet).mpr fun k' g => ?_
      apply (test₂ r (rep k') (· ∈ ·)).mp
      have z' := u k' g
      standardize with z'; exact z'
    filter_upwards [(test₂ r repr_root (· < ·)).mp (by standardize with l; exact l), conc]
    exact fun w h g => ⟨_, fun k hk => ⟨h, g k hk⟩⟩
  obtain ⟨v, hv⟩ := world_good.solve R finite
  -- A stage needs the bound everywhere. Each request already enforces it almost everywhere.
  let z (w : World) := if v w < rootCount w.idx then v w else 0
  have sz (w) : z w < rootCount w.idx := by
    unfold z
    split
    · assumption
    · exact rootCount_pos _
  let j : Stage := ⟨.first, z, fun _ => 1, fun w => by simpa using sz w⟩
  refine ⟨germ j Sample.z, ?_, fun k => ?_⟩
  · have := (test₂ (rep_germ j Sample.z) repr_root (· < ·)).mpr (.of_forall sz)
    standardize with this; exact this
  · have := (test₂ (rep_germ j Sample.z) (rep k) (· ∈ ·)).mpr (by
      filter_upwards [hv k] with w hw
      change z w ∈ cond w k
      simpa only [z, ite_eq_left hw.1] using hw.2)
    standardize with this; exact this

@[internal] private def memSet (p : Hy (Set ℕ)) (x : ℕˢ) : Prop := ★(x ∈ p)

/-- Saturation at continuum-many internal predicates on small domains.
The outer good ultrafilter solves the finite requests simultaneously
on representatives (see `sat_nat`). No assumption on the continuum is needed. -/
theorem strong_sat {I : Obj} (hf : HFinite I) (hc : hcard I ≤ tinyHorizon)
    (P : (ℕ → ℕ) → IPred I) (h : ∀ a : Finset (ℕ → ℕ), ∃ i, ∀ k ∈ a, i ∈ P k) :
    ∃ i, ∀ k, i ∈ P k := by
  obtain ⟨i₀,-⟩ := h ∅
  obtain ⟨f,hf⟩ : ∃ f : fixed ℕ ⟶ᵢ I, ∀ i, ∃ n < tinyHorizon, f n = i := by
    revert i₀
    standardize with hf hc
    intro i
    let := Fintype.ofFinite I
    rw [Nat.card_eq_fintype_card] at hc
    let e := (Fintype.equivFin I).symm
    exact ⟨fun n => if h : n < _ then e ⟨n,h⟩ else i,
      fun j => ⟨_,(e.symm j).isLt.trans_le hc, by simp⟩⟩
  let Q k : Hy (Set ℕ) := ★[p := P k]({n | p (f n)})
  have e k x : memSet (Q k) x ↔ f x ∈ P k := by
    unfold Q; standardize; rfl
  obtain ⟨n,_,hn⟩ := sat_nat Q (fun a => by
    obtain ⟨i,hi⟩ := h a
    obtain ⟨n,l,rfl⟩ := hf i
    exact ⟨n,l,fun k g => (e _ _).mpr (hi k g)⟩)
  exact ⟨_,fun k => (e _ _).mp (hn k)⟩

theorem testable_of_tiny {I : Obj} (hf : HFinite I) (hc : hcard I ≤ tinyHorizon) : Testable I := by
  refine ⟨hf,1,?_⟩
  have h := hc.trans tinyHorizon_le
  standardize with h; simpa

abbrev ShelfGrid := HFin horizonN ×ᵢ HFin horizonN

theorem shelf_cover : ∃ f : (ℕ → ℕ) → ShelfGrid ⟶ᵢ fixed Letter, ∀ x, ∃ k i, f k i = x := by
  suffices aux : ∀ k : Plane.Stage, ∃ f : ShelfGrid ⟶ᵢ fixed Letter,
      ∀ x : Hy Letter, ★[l := queue k](x ∈ l.flatten) → ∃ i, f i = x by
    choose f h using aux
    exact ⟨f, fun x => let ⟨k,g⟩ := queue_hits x; ⟨k,h k x g⟩⟩
  intro k
  have g : capacity ≤ idx := by
    have h := capacity_small id
    standardize with h; exact h
  have c : capacity ≤ horizonN := g.trans (by unfold horizonN; standardize; exact le_max_left ..)
  have h := queue_short k
  have b := queue_bound k
  generalize queue k = q at *
  standardize with h b c
  let default : Letter := ⟨0,(0 : ℕ)⟩
  refine ⟨fun p => (((q[p.1.val]?).getD [])[p.2.val]?).getD default, fun x hx => ?_⟩
  obtain ⟨m,hm,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨i,hi,ri⟩ := List.getElem_of_mem hm
  obtain ⟨j,hj,rj⟩ := List.getElem_of_mem hx
  exact ⟨⟨⟨i,hi.trans_le (h.trans c)⟩,⟨j,hj.trans_le (b m hm)⟩⟩,
    by simp [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,ri,rj]⟩

universe u

/-- Each standard datum in one short book (for briefs). -/
theorem standard_book {α : Type u} [Nonempty α] (e : α ↪ Letter) :
    ∃ l : Hy (List α), ★[c := capacity](l.length ≤ c) ∧
      ∀ x : α, ★(x ∈ l) := by
  let decode (b : Scroll) :=
    Function.invFun e (b.head?.getD (e Classical.ofNonempty))
  let j := Stage.bare Plane.Stage.first.next
  let l (s : Sample) := s.head.tape.flatten.map decode
  refine ⟨germ j l, ?_, ?_⟩
  · have := (test₂ (rep_germ j l) repr_capacity (fun l c => l.length ≤ c)).mpr
      (by
        filter_upwards [plane Plane.short] with w h
        simp only [l,List.length_map]
        exact (Plane.trim_prefix _ w.head).length_le.trans h)
    standardize with this; exact this
  intro x
  have := (test₂ (rep_germ j l) repr_capacity (fun l _ => x ∈ l)).mpr
    (by
      filter_upwards [plane (Plane.capture .first (fun _ => [e x]))] with w g
      exact List.mem_map.mpr ⟨_,g,Function.leftInverse_invFun e.injective x⟩)
  standardize with this; exact this

end OAI.NumberTheory.RankCircuits.NSA
