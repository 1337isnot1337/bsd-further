/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.FW.Board
public import OAI.NumberTheory.EllipticRank.Geo.Tuning

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW

open Geo Hue
namespace Board

variable (p : Stage)

theorem third (i j : Hue) : ∃ k, k ≠ i ∧ k ≠ j ∧ k ≠ fog := by
  decide +revert

/-- Leave fog and the two indicated colors empty. Either color can itself
be fog, in which case its label is ignored. -/
def vertex (i j : Hue) (g : Hue → Glyph)
    (h : i ≠ j → Compat i (g i) j (g j)) : Board p where
  n k := if k = i ∨ k = j ∨ k = fog then 0 else p.full k
  le k := by
    split
    · exact Nat.zero_le _
    · exact le_rfl
  hit := by
    obtain ⟨k, x, y, z⟩ := third i j
    exact ⟨k, z, by simp [x, y, z]⟩
  glyph k := if (k = i ∨ k = j) ∧ k ≠ fog then g k else default
  blank k e := by
    split
    · next hk =>
        have pending : k = i ∨ k = j ∨ k = fog := by grind
        rw [ite_eq_left pending] at e
        exact ((p.full_pos k).ne e).elim
    · rfl
  grey := by simp
  compat := by
    intro k l hk hl ne
    by_cases kf : k = fog
    · subst k
      exact Compat.fog_left ne
    by_cases lf : l = fog
    · subst l
      exact Compat.fog_right ne
    have alt : (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
      grind
    rcases alt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [kf, lf] using h ne
    · simpa [kf, lf] using (h ne.symm).symm

/-- Pending i, also fog as usual. Allows i=fog, giving terminal. -/
def one (i : Hue) (a : Glyph) : Board p :=
  vertex p i fog (fun k => if k = i then a else default) Compat.fog_right

/-- All colors complete except fog (empty). -/
def terminal : Board p := one p fog default

theorem vertex_swap (i j g h) :
    vertex p i j g h = vertex p j i g (fun ne => (h ne.symm).symm) := by
  apply ext
  · intro k
    simp only [vertex, or_left_comm]
  · intro k _
    simp only [vertex, or_comm]

/-- Completing one of two distinct colors leaves just the other and fog pending. -/
theorem vertex_push {i j g h} (nf : i ≠ fog) (ne : i ≠ j) :
    (vertex p i j g h).push i (p.full i) = one p j (g j) := by
  apply ext
  · intro k
    by_cases e : k = i
    · simp [e, one, vertex, nf, ne]
    · simp [e, one, vertex]
  · intro k hk
    have e : k ≠ i := by
      rintro rfl
      simp at hk
    rw [push_glyph _ _ _ _ hk]
    by_cases f : k = fog
    · simp [f, one, vertex]
    by_cases t : k = j
    · simp [t, one, vertex]
    · simp [e, f, t, one, vertex]

theorem one_push (i) (nf : i ≠ fog) (a) : (one p i a).push i (p.full i) = terminal p := by
  rw [one, vertex_push p nf nf, ite_eq_right nf.symm, terminal]

/-- Reset two compatible colors. Fog stays empty and has the default glyph. -/
def pair {i a j b} (h : Compat i a j b) : Board p :=
  vertex p i j (fun k => if k = i then a else b) (by
    intro ne
    simpa [ne.symm] using h)

theorem pair_push {i a j b} (ni : i ≠ fog) (nj : j ≠ fog) (h : Compat i a j b) :
    (pair p h).push i (p.full i) = one p j b ∧
    (pair p h).push j (p.full j) = one p i a := by
  unfold pair
  constructor
  · rw [vertex_push p ni h.ne, ite_eq_right h.ne.symm]
  · rw [vertex_swap, vertex_push p nj h.ne.symm, ite_eq_left rfl]

theorem count_terminal : (terminal p).count = 48 := by
  simp [terminal, one, vertex, Shape.count, Stage.full, p.cast_w, p.cast_marker]
  field_simp [p.N_pos.ne']
  ring

theorem count_mark (s : Board p) (h : s.n mark = 0) : s.count = 1 := by simp [Shape.count, h]

theorem count_rb (s : Board p) (r : s.n red = 0) (b : s.n blue = 0) (m : s.n mark = p.marker)
    : s.count = 0 := by
  simp [Shape.count, r, b, m, p.cast_w, p.cast_marker, p.N_pos.ne']

end Board
end OAI.NumberTheory.EllipticRank.FW
