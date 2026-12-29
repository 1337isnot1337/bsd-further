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

/-- Add row b to row a. When they coincide this doubles the row. -/
def tweak (d : Slots) (a b : d) : d.GLQ :=
  let f : (d → ℚ) →ₗ[ℚ] (d → ℚ) :=
    LinearMap.id + (LinearMap.single ℚ (fun _ : d => ℚ) a).comp (LinearMap.proj b)
  LinearEquiv.ofInjectiveEndo f <| (injective_iff_map_eq_zero f).mpr fun x hx => by
    have zero (c) : x c + (if c = a then x b else 0) = 0 := by
      simpa [f, Pi.single_apply] using congrFun hx c
    have hb : x b = 0 := by
      by_cases h : b = a <;> simpa [h] using zero b
    funext c
    simpa [hb] using zero c

section
variable {U : Type*} [AddCommGroup U] [Module ℚ U]

private def inject (d : Slots) (a : d) : (i → U) →ₗ[ℚ] (d.prod i → U) :=
  LinearMap.pi fun p => (LinearMap.proj p.2).comp <|
    (LinearMap.proj p.1).comp (LinearMap.single ℚ (fun _ : d => i → U) a)

private lemma inject_mem {A : d → Submodule ℚ (i → U)} {a : d} {w : i → U} (h : w ∈ A a) :
    inject d a w ∈ striped U A := fun c =>
  (Submodule.le_comap_single_pi A (I := Set.univ) (i := a) h) c (Set.mem_univ c)

private lemma tweak_delta (d : Slots) (a b : d) (u : d.prod i → U) :
    expand U (extendGL d i (tweak d a b)).toLinearMap u - u =
      inject d a (fun s => u (b, s)) := by
  funext ⟨c, s⟩
  refine dual_ext fun φ => ?_
  rw [Pi.sub_apply, map_sub, eval_expand]
  change (φ (u (c, s)) + (Pi.single a (φ (u (b, s))) : d → ℚ) c) - _ = _
  by_cases h : c = a <;> simp [inject, h]

/-- Joining a stack with its shear adds precisely the source submodule
to the target row. -/
lemma tweak_join (a b : d) (A : d → Submodule ℚ (i → U)) :
    (striped U A).map (expand U (extendGL d i (tweak d a b)).toLinearMap) ⊔ striped U A =
      striped U (fun c => if c = a then A a ⊔ A b else A c) := by
  let T := expand U (extendGL d i (tweak d a b)).toLinearMap
  let B (c) := if c = a then A a ⊔ A b else A c
  have sub : striped U A ≤ striped U B := by
    intro u hu c
    by_cases h : c = a
    · subst c
      simp only [B, ↓reduceIte]
      exact Submodule.mem_sup_left (hu a)
    · simpa only [B, ite_eq_right h] using hu c
  apply le_antisymm
  · refine sup_le ?_ sub
    rintro _ ⟨u, hu, rfl⟩
    rw [← sub_add_cancel (T u) u, tweak_delta]
    refine (striped U B).add_mem (inject_mem ?_) (sub hu)
    simpa [B] using
      (Submodule.mem_sup_right (hu b) : (fun s => u (b, s)) ∈ A a ⊔ A b)
  · intro u hu
    have ha := hu a
    simp only [↓reduceIte] at ha
    obtain ⟨v, hv, w, hw, e⟩ := Submodule.mem_sup.mp ha
    let y := inject d b w
    have hy : y ∈ striped U A := inject_mem hw
    have z : T y - y = inject d a w := by
      rw [show T y - y = _ from tweak_delta d a b y]
      simp [y, inject]
    refine Submodule.mem_sup.mpr ⟨T y, ⟨y, hy, rfl⟩, u - T y, ?_, add_sub_cancel ..⟩
    rw [show u - T y = u - (T y - y) - y by abel, z]
    refine (striped U A).sub_mem (fun c => ?_) hy
    by_cases h : c = a
    · subst c
      change ((fun s => u (a, s)) - fun s => inject d a w (a, s)) ∈ A a
      rw [← e]
      simpa [inject] using hv
    · simpa [inject, h] using hu c

end

/-- A shear joined with the original stack performs a join on one row. -/
lemma tweak_pack (a b : d) (x : d → H.Pt i) :
    H.act d (tweak d a b) (H.pack d i x) ⊔ H.pack d i x =
      H.pack d i (fun c => if c = a then x a ⊔ x b else x c) := by
  let hx c := H.faces (x c)
  let hy := Face.pack _ _ hx
  refine ((hy.mix_map (extendGL d i (tweak d a b))).sup hy).eq
    (Face.pack _ _ ?_) (fun _ => tweak_join ..)
  intro c
  by_cases h : c = a
  · simpa [h] using (hx a).sup (hx b)
  · simpa [h] using hx c

lemma tweak_fixed (a b : d) (x : d → H.Pt i) (hx : x b ≤ x a) :
    H.act d (tweak d a b) (H.pack d i x) = H.pack d i x := by
  refine eq_of_len_eq ?_ ((H.actRow _ _).len_eq _)
  rw [← sup_eq_right, tweak_pack, sup_eq_left.mpr hx]
  congr 1
  funext c
  by_cases e : c = a <;> simp [e]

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
