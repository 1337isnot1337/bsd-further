/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Cut
import Mathlib.Tactic.Linarith

/-!
# Rank on input cuts, and finite lattice calculations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

variable {R : Type*} [Ring R] [Lab R] {U V W : Cut R} {f g : R}

/-- Output rank on an input cut. -/
def out (f : R) (U : Cut R) := mass (U.map f)

namespace out

@[simp]
theorem im_eq (f g : R) : out f (im g) = rk (f * g) := by simp [out]

theorem mono (f : R) : Monotone (out f) := mass_mono.comp (Cut.map_mono _)
theorem nn (f : R) (U : Cut R) : 0 ≤ out f U := mass_nn _
theorem le (f : R) (U : Cut R) : out f U ≤ mass U := U.mass_map_le _
theorem le_rk (f : R) (U : Cut R) : out f U ≤ rk f :=
  (mass_mono (Cut.map_le_im f U)).trans_eq (mass_im _)

theorem mul (f g : R) (U : Cut R) : out (f * g) U = out f (U.map g) := by rw [out, out, Cut.map_map]

theorem mul_le (f g : R) (U : Cut R) : out (f * g) U ≤ out g U := by
  rw [mul]
  exact le _ _

theorem triangle (f g h : R) (U : Cut R) : out (f - h) U ≤ out (f - g) U + out (g - h) U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  simp only [im_eq, sub_mul]
  exact rk_triangle ..

theorem symmetry (f g : R) (U : Cut R) : out (f - g) U = out (g - f) U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  simp only [im_eq, sub_mul]
  exact rk_sub_comm ..

theorem congr (h : ∀ x ∈ U, f * x = g * x) : out f U = out g U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  rw [im_eq, im_eq, h _ (mem_im_self _)]

theorem nullity (f : R) (U : Cut R) : mass (U ⊓ ker f) + out f U = mass U :=
  U.mass_inf_ker f

/-- Bound output rank by loss to any annihilated subcut. -/
theorem vanishes (h : V ≤ U) (hk : V ≤ ker f) : out f U ≤ mass U - mass V :=
  le_sub_iff_add_le'.mpr <| (add_le_add (mass_mono (le_inf h hk)) le_rfl).trans (nullity _ _).le

/-- Cancel left factor at cost of kernel loss. -/
theorem cancel (f : R) (h : U.map g ≤ W) : out g U ≤ mass (W ⊓ ker f) + out (f * g) U := by
  rw [mul]
  unfold out
  exact (nullity f _).ge.trans (add_le_add (mass_mono (inf_le_inf_right _ h)) le_rfl)

theorem lipschitz (f : R) (h : U ≤ V) : out f V ≤ out f U + (mass V - mass U) := by
  linarith only [nullity f U, nullity f V, mass_mono (inf_le_inf_right (ker f) h)]

theorem local_mul {s t : Set ℕ} (hU : U.Local s) (hf : On t f) (hd : Disjoint t s)
    : out f U = rk f * mass U :=
  hU.rk_map hf hd

@[simp]
theorem move (σ : Equiv.Perm ℕ) (f : R) (U : Cut R) : out (ren σ f) (U.move σ) = out f U := by
  rw [out, out, ← Cut.move_map, Cut.mass_move]

end out

namespace Cut
variable {I : Type*} {w : Finset I} {F : I → Cut R} {x : R}

@[simp]
theorem mem_inf_finset : x ∈ w.inf F ↔ ∀ i ∈ w, x ∈ F i := by
  rw [← im_le, Finset.le_inf_iff]
  simp only [im_le]

omit [Lab R] in
theorem sum_mem {g : I → R} (h : ∀ i ∈ w, g i ∈ U) : ∑ i ∈ w, g i ∈ U :=
  Finset.sum_induction _ (· ∈ U) (fun _ _ => add_mem) (zero_mem _) h

theorem map_sup_finset (f : R) (w : Finset I) (F : I → Cut R)
    : map f (w.sup F) = w.sup fun i => map f (F i) :=
  map_finset_sup (⟨⟨map f, map_sup f⟩, map_bot f⟩ : SupBotHom (Cut R) (Cut R)) w F

theorem local_inf_finset {s : Set ℕ} (hs : s.Nonempty) (h : ∀ i ∈ w, (F i).Local s)
    : (w.inf F).Local s :=
  Finset.inf_induction (p := fun U : Cut R => U.Local s) local_top (fun _ hU _ hV => hU.inf hV hs) h

theorem mass_sup_finset_le (w : Finset I) (F : I → Cut R) : mass (w.sup F) ≤ ∑ i ∈ w, mass (F i) :=
  w.apply_sup_le_sum mass_bot (mass_sup_le ..)

/-- Impose the kernels one at a time. The cut `B i` records the preceding
constraints, so the same decomposition works for every input cut. -/
theorem mass_kernel_decomposition (w : Finset I) (a : I → R) :
    ∃ B : I → Cut R, ∀ U : Cut R,
      mass (U ⊓ w.inf (fun i => ker (a i))) + ∑ i ∈ w, out (a i) (U ⊓ B i) = mass U := by
  classical
  induction w using Finset.induction_on with
  | empty => exact ⟨fun _ => ⊤, by simp⟩
  | @insert i w hi ih =>
    obtain ⟨B, total⟩ := ih
    let K := w.inf fun j => ker (a j)
    refine ⟨Function.update B i K, fun U => ?_⟩
    rw [Finset.inf_insert, inf_comm (ker (a i)), ← inf_assoc,
      Finset.sum_insert hi, Function.update_self, ← add_assoc, out.nullity]
    refine Eq.trans ?_ (total U)
    refine congrArg (mass (U ⊓ K) + ·) ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

/-- Simultaneous kernel constraints, rank union bound. -/
theorem mass_inf_kers (U : Cut R) (w : Finset I) (a : I → R)
    : mass U ≤ mass (U ⊓ w.inf (fun i => ker (a i))) + ∑ i ∈ w, out (a i) U := by
  obtain ⟨B, total⟩ := mass_kernel_decomposition w a
  exact (total U).ge.trans (add_le_add le_rfl (Finset.sum_le_sum fun _ _ => out.mono _ inf_le_left))

/-- Directness via selectors. -/
def Direct (F : I → Cut R) : Prop := ∀ i, ∃ p, (F i).Fixed p ∧ ∀ j, j ≠ i → F j ≤ ker p

theorem Direct.mono {G : I → Cut R} (h : Direct F) (hg : ∀ i, G i ≤ F i) : Direct G := by
  intro i
  obtain ⟨p, hi, hk⟩ := h i
  exact ⟨p, fun _ hx => hi (hg i hx), fun j ne => (hg j).trans (hk j ne)⟩

theorem Direct.mass_sup (h : Direct F) (w : Finset I) : mass (w.sup F) = ∑ i ∈ w, mass (F i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    obtain ⟨p, hfix, hk⟩ := h i
    have hk' : w.sup F ≤ ker p := Finset.sup_le fun j hj => hk j (by rintro rfl; contradiction)
    have he : F i ⊓ w.sup F = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      exact mem_bot.mpr ((hfix hx.1).symm.trans (mem_ker.mp (hk' hx.2)))
    simpa [he, ih] using mass_inf_sup (F i) (w.sup F)

theorem direct_im {a : I → R} (ha : OrthogonalIdempotents a) : Direct (fun i => im (a i)) := by
  intro i
  exact ⟨a i, fixed_im.mpr (ha.idem i), fun j ne => im_le.mpr (mem_ker.mpr (ha.ortho ne.symm))⟩

/-- Resolution images jointly cover input. -/
theorem cover [Fintype I] {a : I → R} (ha : CompleteOrthogonalIdempotents a) (U : Cut R)
    : U ≤ Finset.univ.sup (fun i => map (a i) U) := by
  intro x hx
  have e : x = ∑ i, a i * x := by rw [← Finset.sum_mul, ha.complete, one_mul]
  rw [e]
  exact sum_mem fun i hi => (Finset.le_sup (f := fun j => map (a j) U) hi) (mem_map_of_mem _ hx)

end Cut

/-- The images of orthogonal blocks form a direct sum. Right multiplication
by each cell recovers its block from the sum. -/
theorem rk_sum_blocks {I : Type*} {c : I → R}
    (w : Finset I) (hc : OrthogonalIdempotents c) (f : I → R) (h : ∀ i, Commute (c i) (f i))
    : rk (∑ i ∈ w, c i * f i) = ∑ i ∈ w, rk (c i * f i) := by
  let V i := im (c i * f i)
  have direct : Cut.Direct V := (Cut.direct_im hc).mono fun i => im_le.mpr (mul_mem_im ..)
  have sub : w.sup V ≤ im (∑ i ∈ w, c i * f i) := by
    refine Finset.sup_le fun i hi => im_le.mpr (mem_im.mpr ⟨c i, ?_⟩)
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
    · rw [(h i).eq, mul_assoc, (hc.idem i).eq]
    · intro j _ ne
      rw [(h j).eq, mul_assoc, hc.ortho ne, mul_zero]
  have lower := mass_mono sub
  rw [direct.mass_sup] at lower
  exact le_antisymm (rk_sum_le ..) (by simpa only [V, mass_im] using lower)

theorem mass_le_sum_out
    {I : Type*} [Fintype I] {a : I → R} (ha : CompleteOrthogonalIdempotents a) (U : Cut R)
    : mass U ≤ ∑ i, out (a i) U :=
  (mass_mono (Cut.cover ha U)).trans (Cut.mass_sup_finset_le ..)

/-- Leak from a cut. -/
def leak (f : R) (U : Cut R) := out f U - mass (U.map f ⊓ U)

namespace leak

theorem proj (h : U.Proj g) (f : R) : leak f U = out ((1 - g) * f) U := by
  rw [leak, out.mul]
  have hnull := out.nullity (1 - g) (U.map f)
  rw [h.ker_eq] at hnull
  exact sub_eq_of_eq_add' hnull.symm

theorem sup (f : R) (U : Cut R) : leak f U + mass U = mass (U.map f ⊔ U) := by
  unfold leak out
  linarith only [Cut.mass_inf_sup (U.map f) U]

theorem lower_excess
    {I : Type*} [Fintype I] {a : I → R} (ha : CompleteOrthogonalIdempotents a) (i : I) (U : Cut R)
    : leak (a i) U + mass U ≤ ∑ j, out (a j) U := by
  rw [sup]
  exact (mass_mono (sup_le (Finset.le_sup (f := fun j => U.map (a j)) (Finset.mem_univ i))
    (Cut.cover ha U))).trans (Cut.mass_sup_finset_le ..)

theorem upper_excess {I : Type*} [Fintype I] {a : I → R} (ha : OrthogonalIdempotents a) (U : Cut R)
    : ∑ i, out (a i) U ≤ mass U + ∑ i, leak (a i) U := by
  let F := fun i => U.map (a i) ⊓ U
  have hd : Cut.Direct F := (Cut.direct_im ha).mono fun i => inf_le_left.trans (Cut.map_le_im ..)
  have h : Finset.univ.sup F ≤ U := Finset.sup_le fun _ _ => inf_le_right
  unfold leak
  rw [Finset.sum_sub_distrib, ← hd.mass_sup]
  linarith only [mass_mono h]

theorem bound (hf : V.map f ≤ U) (hv : V ≤ U) : leak f U ≤ mass U - mass V := by
  obtain ⟨p, hp⟩ := U.exists_proj
  rw [proj hp]
  refine out.vanishes hv ?_
  intro x hx
  rw [mem_ker, mul_assoc]
  exact one_sub_zero.mpr (hp.fix (hf (Cut.mem_map_of_mem _ hx)))

end leak
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
