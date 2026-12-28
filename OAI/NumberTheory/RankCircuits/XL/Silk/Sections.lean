/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Adj

/-! # Two charts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

/-- The factor 1 allows every degree up to n in the nth power. -/
private lemma adj_bounded (L : Span F) (x : F) :
    adj L x = ⨆ n : ℕ, (⌜x⌝ + 1) ^ n * L := by
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · rw [adj_iSup]
    refine iSup_mono fun n => ?_
    rw [atom_pow]
    exact mul_le_mul_left (pow_le_pow_left₀ bot_le le_sup_left n) _
  · silk [le_adj L x, shift_adj L x]

private lemma bounded_mono (L : Span F) (x : F) :
    Monotone fun n : ℕ => (⌜x⌝ + 1) ^ n * L :=
  fun _ _ le => mul_le_mul_left (pow_le_pow_right₀ le_sup_right le) _

private lemma bounded_succ (L : Span F) (x : F) (n : ℕ) :
    (⌜x⌝ + 1) ^ (n + 1) * L = L + ⌜x⌝ * ((⌜x⌝ + 1) ^ n * L) := by
  rw [Span.expand, one_pow, add_mul, one_mul, mul_assoc, add_comm]

private lemma FG.bounded (h : FG R L) (x : F) (n : ℕ) :
    FG R ((⌜x⌝ + 1) ^ n * L) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [bounded_succ, mul_comm ⌜x⌝]
    exact h.add (ih.mul_atom x)

/-- Bounded degree for sections: two tails, one in each direction. -/
lemma sections_bound (r : Box R) (h : Noeth R L) (x : F) :
    ∃ k : ℕ, adj L x ⊓ adj L x⁻¹ ≤ (⌜x⌝ + 1) ^ k * L := by
  let A := adj L x
  let B := ⌜x⌝ * A
  have a : L ≤ A := le_adj ..
  have b : B ≤ A := shift_adj ..
  have oa : Over R A := by silk [le_adj R x, h.over.adj x]
  -- Bound the degrees needed to express the constant terms in xA.
  have g := h.small (show Over R (L ⊓ B) by silk) inf_le_left
  have cover : L ⊓ B ≤ adj (⌜x⌝ * L) x := by
    rw [adj, mul_assoc]
    exact inf_le_right
  rw [adj_bounded] at cover
  have shifted : FG R (⌜x⌝ * L) := by
    rw [mul_comm]
    exact h.fg.mul_atom x
  obtain ⟨k, e⟩ := g.compact r (bounded_mono (⌜x⌝ * L) x).directed_le
    (fun n => (shifted.bounded x n).over r) cover
  rw [mul_left_comm] at e
  let C := (⌜x⌝ + 1) ^ k * L
  have hi : C ≤ A := by
    unfold A
    rw [adj_bounded]
    exact le_iSup (fun n : ℕ => (⌜x⌝ + 1) ^ n * L) k
  -- A multiple of x in C can be shifted down without leaving C.
  have down : C ⊓ B ≤ ⌜x⌝ * C := by
    have step : C ≤ ⌜x⌝ * C + L := by
      rw [add_comm]
      exact (bounded_mono L x (Nat.le_succ k)).trans (bounded_succ L x k).le
    have sub : ⌜x⌝ * C ≤ B := mul_le_mul_right hi _
    exact (Span.slide B (inf_le_left.trans step) inf_le_right sub).trans (sup_le le_rfl e)
  -- Strip the constant term on the inverse chart, then shift the tail back.
  have bound (n : ℕ) : A ⊓ ((⌜x⁻¹⌝ + 1) ^ n * L) ≤ C := by
    induction n with
    | zero => silk
    | succ n ih =>
      rw [bounded_succ, inf_comm, Span.modular a]
      silk
  refine ⟨k, fun y hy => ?_⟩
  obtain ⟨hy, tail⟩ := Span.mem_inf.mp hy
  rw [adj_bounded, Span.directed_mem_iSup (bounded_mono _ _).directed_le] at tail
  obtain ⟨n, hn⟩ := tail
  exact bound n (Span.mem_inf.mpr ⟨hy, hn⟩)

/-- Finite generation of the intersection; no overlap hypotheses required. -/
lemma FG.sections (r : Box R) (h : Noeth R R) (f : FG (Silk.adj R x) M)
    (g : FG (Silk.adj R x⁻¹) N) : FG R (M ⊓ N) := by
  obtain ⟨U,u,hU⟩ := (fg_adj_iff r).mp f
  obtain ⟨V,v,hV⟩ := (fg_adj_iff r).mp g
  obtain ⟨k,e⟩ := sections_bound r (h.of_fg r (u.add v)) x
  refine (h.of_fg r ((u.add v).bounded x k)).small ?_ (le_trans ?_ e)
  · silk [f.over (r.box_adj _), g.over (r.box_adj _), le_adj R x, le_adj R x⁻¹]
  · rw [← hU, ← hV]
    exact inf_le_inf (adj_mono le_sup_left _) (adj_mono le_sup_right _)

end OAI.NumberTheory.RankCircuits.XL.Silk
