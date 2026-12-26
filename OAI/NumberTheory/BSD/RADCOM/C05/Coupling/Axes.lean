/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic

/-!
# Choosing paired axes and kinds
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05

variable {pool : Set ℕ} {k : Kinds} {p : Pairs}

public theorem Pairs.Valid.pool_infinite (hp : p.Valid k pool) (b : Bool)
    : {i ∈ pool | k i = b}.Infinite :=
  (hp.infinite b).mono fun _ hi => ⟨hi.1.1, hi.2⟩

public theorem Pairs.Valid.pad_subset (hp : p.Valid k pool) : ↑p.pad ⊆ {i ∈ pool | k i = false} :=
  fun _ hi => ⟨hp.pad_sub hi, hp.pad_kind hi⟩

public theorem choosePairs
    {z pad : Finset ℕ} {c : Color} (hz : ↑z ⊆ pool) (hp : ↑pad ⊆ pool) (hd : Disjoint z pad)
    (hc : ∀ i ∈ z, color i = c) (hinf : {i ∈ pool | color i = c}.Infinite)
    : ∃ (k : Kinds) (p : Pairs),
      p.Valid k pool ∧ (∀ i ∈ pool, k i = true → color i = c) ∧ (∀ i ∈ p.axes z.card, color i = c)
        ∧ p.axisSet false z.card = z ∧ p.pad = pad := by
  classical
  let R := ({i ∈ pool | color i = c} \ ↑z) \ ↑pad
  have : Infinite R := ((hinf.sdiff z.finite_toSet).sdiff pad.finite_toSet).to_subtype
  let f : Bool × Bool × ℕ ↪ R := (Encodable.encode' _).trans (Infinite.natEmbedding _)
  -- The first bit records the kind. The second separates axes from unused
  -- coordinates. Reserve the prescribed prefix before reading off either bit.
  let e := z.equivFin.symm
  let g (t : Bool × Bool × ℕ) :=
    if h : t.1 = false ∧ t.2.1 = false ∧ t.2.2 < z.card then
      (e ⟨t.2.2, h.2.2⟩).1
    else (f t).1
  have clash (t i) : (f t).1 ≠ (e i).1 := fun h => (f t).2.1.2 (h.symm ▸ (e i).2)
  have gi : Function.Injective g := by
    intro a b h
    unfold g at h
    split_ifs at h with ha hb
    · exact Prod.ext (ha.1.trans hb.1.symm)
        (Prod.ext (ha.2.1.trans hb.2.1.symm) (Fin.mk.inj (e.injective (Subtype.ext h))))
    · exact (clash _ _ h.symm).elim
    · exact (clash _ _ h).elim
    · exact f.injective (Subtype.ext h)
  have good (t) : g t ∈ pool ∧ g t ∉ pad ∧ color (g t) = c := by
    unfold g
    split
    · rename_i h
      have hi := (e ⟨t.2.2, h.2.2⟩).2
      exact ⟨hz hi, Finset.disjoint_left.mp hd hi, hc _ hi⟩
    · have hi := (f t).2
      exact ⟨hi.1.1.1, hi.2, hi.1.1.2⟩

  let k : Kinds := ⟨fun i => decide (∃ b n, i = g (true, b, n))⟩
  have kg (a b n) : k (g (a, b, n)) = a := by
    change decide (∃ u v, g (a, b, n) = g (true, u, v)) = a
    cases a <;> simp [gi.eq_iff]
  have onTrue {i} (h : k i = true) : i ∈ pool ∧ i ∉ pad ∧ color i = c := by
    have kt : k i = true ↔ ∃ b n, i = g (true, b, n) := decide_eq_true_iff
    obtain ⟨b, n, rfl⟩ := kt.mp h
    exact good _
  let p : Pairs := ⟨fun a n => g (a, false, n), pad⟩
  have inj (a b) : Function.Injective (fun n => g (a, b, n)) :=
    fun _ _ h => congrArg (Prod.snd ∘ Prod.snd) (gi h)
  have hv : p.Valid k pool := by
    refine ⟨fun a n => (good (a, false, n)).1, fun a => inj a false, fun a n => kg .., hp,
      fun _ hi => Bool.eq_false_iff.mpr (fun h => (onTrue h).2.1 hi),
      fun a n => (good (a, false, n)).2.1, ?_⟩
    intro a
    apply (Set.infinite_range_of_injective (inj a true)).mono
    rintro _ ⟨n, rfl⟩
    have hn := good (a, true, n)
    refine ⟨⟨hn.1, hn.2.1, ?_⟩, kg ..⟩
    intro d m h
    exact Bool.false_ne_true (congrArg (Prod.fst ∘ Prod.snd) (gi h.symm))

  refine ⟨k, p, hv, fun _ _ h => (onTrue h).2.2, ?_, ?_, rfl⟩
  · intro i hi
    obtain ⟨a, n, _, rfl⟩ := Pairs.mem_axes_iff.mp hi
    exact (good (a, false, n)).2.2
  · refine Finset.eq_of_subset_of_card_le ?_ (hv.card_axisSet ..).ge
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Pairs.mem_axisSet.mp hi
    simp [p, g, hn]

end OAI.NumberTheory.BSD.RADCOM.C05
