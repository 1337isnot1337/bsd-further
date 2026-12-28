/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Active

/-!
# Permanence of literal rays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

variable {H : Hall} {i j k : Slots}

lemma RowMap.ray {f : H.Pt i → H.Pt j} (hf : RowMap f)
    {x} (hx : IsRay x) : IsRay (fun t => f (x t)) := by
  intro s t hs ht
  rw [hf.dist_eq, hf.dist_eq]
  exact hx hs ht

namespace Literal
variable {x : ℝ → H.Pt i}

lemma perm (hx : H.Literal i x) (e : i ≃ j) :
    H.Literal j (fun t => H.perm e (x t)) := by
  obtain ⟨ray, y, hy, C, h⟩ := hx
  exact ⟨(H.permRow e).ray ray, _, .perm e hy, C,
    fun t ht => (H.dist_perm ..).trans_le (h t ht)⟩

lemma rep (hx : H.Literal i x) (k : Slots) :
    H.Literal (k.prod i) (fun t => H.rep k (x t)) := by
  obtain ⟨ray, y, hy, C, h⟩ := hx
  exact ⟨(H.repRow k).ray ray, _, .stack k i (x := fun _ => y) (fun _ => hy), C,
    fun t ht => ((H.repRow k).dist_eq ..).trans_le (h t ht)⟩

lemma mix (hx : H.Literal i x) (g : i.GLQ) :
    H.Literal i (fun t => H.mix g (x t)) := by
  obtain ⟨ray, y, hy, C, h⟩ := hx
  exact ⟨(H.mixRow g).ray ray, _, .mix g hy, C,
    fun t ht => (H.dist_mix ..).trans_le (h t ht)⟩

end Literal

lemma literal_stack (k i : Slots) (x : k → H.Pt i) (u : k → ℝ) :
    H.Literal _ (fun t => H.pack k i (fun a => shift (x a) (t*u a))) := by
  let M := dist (H.pack k i x) (H.pack k i (fun _ => 0))
  refine ⟨?_, _, .stack k i (x := fun a t => anchor (t*u a)) (fun a => .scalar i (u a)),
    M, fun t _ => ?_⟩
  · intro s t hs ht
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    rw [mul_pow, sq_abs, pack, H.dist_stack, H.dist_stack,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [dist_shift_self, mul_pow, sq_abs]
    ring
  · apply le_of_sq_le_sq _ dist_nonneg
    simp [anchor, pack, H.dist_stack, dist_shift]

end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
