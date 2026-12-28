/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Active

/-!
# Mixer-fixed points have a passive representation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.BSD.RADCOM.C02

open SlotsLA
open scoped Classical

variable {H : Hall} {i d : Slots}

lemma Face.join {α : Type*} [Finite α] {x : H.Pt i} {B : H.Shapes i}
    (hb : H.Face x B) {D : α → H.Shapes i} (hd : ∀ a, H.Face x (D a)) :
    H.Face x (fun n => B n ⊔ ⨆ a, D a n) := by
  have h (s : Set α) : H.Face x (fun n => B n ⊔ ⨆ a ∈ s, D a n) := by
    induction s, Set.toFinite s using Set.Finite.induction_on with
    | empty => simpa using hb
    | @insert a s _ _ ih =>
      simpa only [iSup_insert, sup_left_comm (B _), sup_idem] using (hd a).sup ih
  simpa using h Set.univ

def tweak (d : Slots) (a b : d) : d.GLQ where
  toFun x c := if c = a then x c + x b else x c
  map_add' x y := by
    funext c
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' s x := by
    funext c
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp [mul_add]
  invFun x c := if c = a then (if b = a then x c / 2 else x c - x b) else x c
  left_inv x := by
    funext c
    by_cases h : c = a
    · subst c
      by_cases g : b = a
      · subst b; simp
      simp [g]
    simp [h]
  right_inv x := by
    funext c
    by_cases h : c = a
    · subst c
      by_cases g : b = a
      · subst b; simp
      simp [g]
    simp [h]

section
variable {U : Type*} [AddCommGroup U] [Module ℚ U]

private def inject (d : Slots) (a : d) : (i → U) →ₗ[ℚ] (d.prod i → U) where
  toFun v p := if p.1 = a then v p.2 else 0
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' t v := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

private lemma tweak_delta (d : Slots) (a b : d) (u : d.prod i → U) :
    expand U (extendGL d i (tweak d a b)).toLinearMap u - u =
      inject d a (fun s => u (b, s)) := by
  funext ⟨c, s⟩
  refine dual_ext fun φ => ?_
  rw [Pi.sub_apply, map_sub, eval_expand]
  change (if c = a then φ (u (c, s)) + φ (u (b, s)) else _) - _ =
    φ (if c = a then _ else _)
  split <;> simp

/-- Joining a stack with its shear adds precisely the source submodule
to the target row. The same row injection works for arbitrary stacks in
the passive representation argument below. -/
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
    refine (striped U B).add_mem (fun c => ?_) (sub hu)
    by_cases h : c = a
    · subst c
      simpa [B, inject] using
        (Submodule.mem_sup_right (hu b) : (fun s => u (b, s)) ∈ A a ⊔ A b)
    · simp [inject, h, ← Pi.zero_def]
  · intro u hu
    have ha := hu a
    simp only [↓reduceIte] at ha
    obtain ⟨v, hv, w, hw, e⟩ := Submodule.mem_sup.mp ha
    let y := inject d b w
    have hy : y ∈ striped U A := by
      intro c
      by_cases h : c = b
      · subst c; simpa [y, inject] using hw
      · simp [y, inject, h, ← Pi.zero_def]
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

private def compTweak (a b : d) := expand U (extendGL d i (tweak d a b)).toLinearMap

private lemma rack_tweaks (E : Submodule ℚ (d.prod i → U)) :
    ∃ B, rack d (i := i) B =
      E ⊔ (⨆ p : d × d, E.map (compTweak p.1 p.2)) := by
  let S := E ⊔ (⨆ p : d × d, E.map (compTweak p.1 p.2))
  let B := ⨅ a : d, S.comap (inject d a)
  have sub : E ≤ rack d B := by
    intro u hu b
    refine (Submodule.mem_iInf _).mpr fun a => ?_
    rw [Submodule.mem_comap, ← tweak_delta]
    refine S.sub_mem ?_ ((le_sup_left : E ≤ S) hu)
    have le : E.map (compTweak a b) ≤ S :=
      le_sup_of_le_right (le_iSup_of_le (a, b) le_rfl)
    exact le ⟨u, hu, rfl⟩
  refine ⟨B, le_antisymm ?_ (sup_le sub (iSup_le fun p => ?_))⟩
  · intro u hu
    have eq : u = ∑ a, inject d a (fun s => u (a, s)) := by
      funext ⟨a, s⟩; simp [inject]
    rw [eq]
    refine S.sum_mem fun a _ => ?_
    exact (Submodule.mem_iInf _).mp (hu a) a
  · rintro _ ⟨u, hu, rfl⟩
    exact rack_le d B _ (sub hu)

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

lemma passive_of_fixed (x : H.Pt (d.prod i))
    (h : ∀ g, H.act d g x = x) : H.Passive x := by
  choose B hB using fun n => rack_tweaks (H.shape x n)
  refine ⟨B, ?_⟩
  simp_rw [hB]
  apply (H.faces x).join (D := fun (p : d × d) n => (H.shape x n).map (compTweak p.1 p.2))
  intro p
  have hp : H.Face (H.act d (tweak d p.1 p.2) x)
      (fun n => (H.shape x n).map (compTweak p.1 p.2)) :=
    (H.faces x).mix_map (extendGL d i (tweak d p.1 p.2))
  rw [h] at hp
  exact hp

open OAI.NumberTheory.Transcendence.Schanuel.CAT

/-- Mixer orbit circumcenter in invariant closed interval is passive. -/
lemma circumcenter {lo hi : H.Pt (d.prod i)}
    (hl : ∀ g, H.act d g lo = lo) (hh : ∀ g, H.act d g hi = hi)
    {b} (hb : b ∈ Set.Icc lo hi) :
    ∃ a ∈ Set.Icc lo hi, H.Passive a ∧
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
  refine ⟨a, ha, passive_of_fixed a (fun g => q.unique gc ha hm ?_ ?_), ?_⟩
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
