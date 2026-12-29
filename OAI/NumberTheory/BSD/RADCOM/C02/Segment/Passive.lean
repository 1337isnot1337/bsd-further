/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Active

/-!
# Row shears and the center of the mixer orbit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.BSD.RADCOM.C02

open SlotsLA
open scoped Classical

variable {H : Hall} {i d : Slots}

section
variable {J : Type} [Fintype J] [Nonempty J]

abbrev paired (J : Type) [Fintype J] [Nonempty J] := Slots.of (Bool × J)

/-- Add every auxiliary row to its paired primary row in one operation. -/
def shear (e : Equiv.Perm J) : (paired J).GLQ where
  toFun v c := if c.1 then v c + v (false, e c.2) else v c
  invFun v c := if c.1 then v c - v (false, e c.2) else v c
  map_add' x y := by
    funext ⟨b, j⟩
    cases b <;> simp [add_add_add_comm]
  map_smul' t v := by
    funext ⟨b, j⟩
    cases b <;> simp [mul_add]
  left_inv v := by funext ⟨b, j⟩; cases b <;> simp
  right_inv v := by funext ⟨b, j⟩; cases b <;> simp

def joined {α : Type*} [SemilatticeSup α] (e : Equiv.Perm J) (A : paired J → α)
    (c : paired J) : α := if c.1 then A c ⊔ A (false, e c.2) else A c

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

private lemma shear_expand (e : Equiv.Perm J) (u : (paired J).prod i → U) (c : paired J) :
    (fun s => expand U (extendGL _ i (shear e)).toLinearMap u (c, s)) =
      if c.1 then (fun s => u (c, s)) + (fun s => u ((false, e c.2), s)) else
        (fun s => u (c, s)) := by
  funext s
  refine dual_ext fun φ => ?_
  rw [eval_expand]
  rcases c with ⟨_ | _, j⟩
  · rfl
  · simp only [↓reduceIte, Pi.add_apply, map_add]
    rfl

private lemma shear_join (e : Equiv.Perm J) (A : paired J → Submodule ℚ (i → U)) :
    (striped U A).map (expand U (extendGL _ i (shear e)).toLinearMap) ⊔ striped U A =
      striped U (joined e A) := by
  let T := expand U (extendGL _ i (shear e)).toLinearMap
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨u, hu, rfl⟩ c
      rw [shear_expand]
      rcases c with ⟨_ | _, j⟩
      · exact hu _
      · exact Submodule.add_mem_sup (hu (true, j)) (hu (false, e j))
    · rintro u hu ⟨_ | _, j⟩
      · exact hu _
      · exact Submodule.mem_sup_left (hu (true, j))
  · intro u hu
    -- Every primary decomposition can be lifted simultaneously since
    -- the sources used by distinct primary rows are disjoint.
    choose v hv w hw eq using fun j => Submodule.mem_sup.mp (hu (true, j))
    let y : (paired J).prod i → U := fun p => if p.1.1 then 0 else w (e.symm p.1.2) p.2
    have hy : y ∈ striped U A := by
      rintro ⟨_ | _, j⟩
      · simpa [y] using hw (e.symm j)
      · exact (A (true, j)).zero_mem
    refine Submodule.mem_sup.mpr ⟨T y, ⟨y, hy, rfl⟩, u - T y, ?_, add_sub_cancel ..⟩
    intro c
    change (fun s => u (c, s)) - (fun s => T y (c, s)) ∈ A c
    unfold T
    rw [shear_expand]
    rcases c with ⟨_ | _, j⟩
    · exact (A _).sub_mem (hu (false, j)) (hy (false, j))
    · rw [← eq j]
      simpa [y, show (fun _ : i => (0 : U)) = 0 from rfl] using hv j

/-- A shear joined with the original stack performs all the paired joins. -/
lemma shear_pack (e : Equiv.Perm J) (x : paired J → H.Pt i) :
    H.act _ (shear e) (H.pack _ i x) ⊔ H.pack _ i x =
      H.pack _ i (joined e x) := by
  let hx c := H.faces (x c)
  let hy := Face.pack _ _ hx
  refine ((hy.mix_map _).sup hy).eq (Face.pack _ _ ?_) (fun _ => shear_join ..)
  rintro ⟨_ | _, j⟩
  · exact hx _
  · exact (hx (true, j)).sup (hx (false, e j))

end

open OAI.NumberTheory.Transcendence.Schanuel.CAT

/-- The circumcenter in an invariant closed interval is fixed by all mixers. -/
lemma circumcenter {lo hi : H.Pt (d.prod i)}
    (hl : ∀ g, H.act d g lo = lo) (hh : ∀ g, H.act d g hi = hi)
    {b} (hb : b ∈ Set.Icc lo hi) :
    ∃ a ∈ Set.Icc lo hi, (∀ g, H.act d g a = a) ∧
      ∀ y ∈ Set.Icc lo hi, ∀ R, (∀ g, dist (H.act d g b) y ≤ R) → dist a b ≤ R := by
  let s := Set.Icc lo hi
  let e : d.GLQ := LinearEquiv.refl ..
  have : Nonempty d.GLQ := ⟨e⟩
  let f (a) := ⨆ g, dist (H.act d g b) a ^ 2
  have le (g a) : dist (H.act d g b) a ^ 2 ≤ f a := by
    refine le_ciSup (f := fun g => dist (H.act d g b) a ^ 2) ?_ g
    refine ⟨(dist b lo + dist lo a)^2, ?_⟩
    rintro _ ⟨g, rfl⟩
    rw [← (H.actRow d g).dist_eq b lo, hl]
    exact pow_le_pow_left₀ dist_nonneg (dist_triangle ..) _
  have q : Quad s f := by
    intro x hx y hy t
    refine ciSup_le fun g => (quad_dist s (H.act d g b) hx hy t).trans ?_
    gcongr
    · exact sub_nonneg.mpr t.2.2
    · exact le ..
    · exact t.2.1
    · exact le ..
  have gc : Geoconvex s := geoconvex_Icc ..
  have cl : IsClosed s := isClosed_Icc
  have below : BddBelow (f '' s) := by
    use 0
    rintro _ ⟨a, _, rfl⟩
    exact (sq_nonneg _).trans (le e a)
  have cl' (r : ℝ) : IsClosed {x | x ∈ s ∧ f x ≤ r} := by
    refine cl.inter (show IsClosed {x | f x ≤ r} from ?_)
    have eq : {x | f x ≤ r} = ⋂ g, {x | dist (H.act d g b) x ^ 2 ≤ r} :=
      Set.ext fun x => by
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun h g => (le g x).trans h, fun h => ciSup_le h⟩
    rw [eq]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  obtain ⟨a, ha, hm⟩ := q.exists_min gc cl.isComplete ⟨b, hb⟩ below cl'
  refine ⟨a, ha, fun g => q.unique gc ha hm ?_ ?_, ?_⟩
  · exact ⟨hl g ▸ (H.actRow d g).mono ha.1,
      hh g ▸ (H.actRow d g).mono ha.2⟩
  · refine ciSup_le fun h => ?_
    rw [← (H.actRow d g.symm).dist_eq, act_symm, ← act_trans]
    exact le ..
  · intro y hy R h
    rw [dist_comm, ← H.act_refl b]
    exact le_of_sq_le_sq ((le e a).trans ((hm hy).trans (ciSup_le fun g =>
      pow_le_pow_left₀ dist_nonneg (h g) _))) (dist_nonneg.trans (h e))

end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
