/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Active
import OAI.NumberTheory.RankCircuits.XL.Patch.Det

/-! Entropy forces eigenvectors over sparse spectra. -/

namespace OAI.NumberTheory.RankCircuits.XL.Wash

noncomputable section
variable {p : Nat.Primes}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
variable (ev : A →ₐ[ℤ_[p]] ℤ_[p]) (act : A →ₐ[ℤ_[p]] Module.End ℤ_[p] X)
variable {α β : Type} (t : Tone α β) (f : α → A)

namespace Dry

variable (p)

def stack (s : Set (Tag β)) : Submodule ℤ_[p] A := Submodule.span _ (stain p f '' (t.tag ⁻¹' s))

variable {p t f}

theorem stack_mem {s : Set (Tag β)} {l} (h : t.tag l ∈ s) : stain p f l ∈ stack p t f s :=
  Submodule.subset_span ⟨_, h, rfl⟩

theorem stack_le {s : Set (Tag β)} {P : Submodule ℤ_[p] A} (h : ∀ l, t.tag l ∈ s → stain p f l ∈ P)
    : stack p t f s ≤ P := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

variable {ev act} {n : ℕ} (h : Dry ev act t f n)
include h

section
variable [LinearOrder β]

theorem eliminate
    {l} (b : Bright act t f l) {g : A} (hg : g ∈ stack p t f (Set.Ici (t.tag l))) (ha : act g = 0)
    : g ∈ stack p t f (Set.Ioi (t.tag l)) := by
  let P := stack p t f (Set.Ioi (t.tag l))
  have sub : stack p t f (Set.Ici (t.tag l)) ≤ (ℤ_[p] ∙ stain p f l) ⊔ P := by
    refine stack_le fun k hk => ?_
    rcases lt_or_eq_of_le (Set.mem_Ici.mp hk) with hlt | he
    · exact Submodule.mem_sup_right (stack_mem hlt)
    obtain ⟨hm, u, hu⟩ := h.ties (congrArg Tag.mass he.symm) (congrArg Tag.tail he.symm)
    refine Submodule.mem_sup.mpr
      ⟨_, Submodule.mem_span_singleton.mpr ⟨(u : ℤ_[p]), rfl⟩, _, ?_, add_sub_cancel ..⟩
    rw [hm] at hu
    exact Weight.deep_le (fun _ hx => stack_mem (t.tag_lt_of_mass_lt hx)) hu
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (sub hg)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨x, hp, hx⟩ := b
  have sub' : P ≤ LinearMap.ker (act.toLinearMap.flip x) := stack_le hp
  have hz' : act z x = 0 := sub' hz
  rw [map_add, map_smul] at ha
  have he := DFunLike.congr_fun ha x
  rw [LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, hz', add_zero] at he

  have hc : (p.val : ℤ_[p]) ∣ c := by
    rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
    exact fun hu => hx (hu.smul_eq_zero.mp he)
  refine add_mem ?_ hz
  obtain ⟨d, rfl⟩ := hc
  rw [mul_comm, mul_smul]
  apply Submodule.smul_mem
  simpa [Algebra.smul_def] using
    (stack_mem (p := p) (t := t) (f := f) (s := Set.Ioi (t.tag l)) (t.tag_cons_gt none l))

end

theorem dvd_eval (l : Line α) : (p.val : ℤ_[p]) ^ l.length ∣ ev (stain p f l) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [stain_cons, map_mul, List.length_cons, pow_succ']
    exact mul_dvd_mul ((PadicInt.norm_lt_one_iff_dvd _).mp (h.small_drop i)) ih

variable [Finite α] [Finite β]

section
variable [LinearOrder β] {g : A} {E : ℕ}

/-- If the specialization is nonzero modulo `p ^ (E + 1)`, and `s` spans `g`, then
some label `r ∈ s` has mass at most `E * t.bound` and the labels at least `r` span `g`. -/
theorem low_start (hd : ¬ (p.val : ℤ_[p]) ^ (E + 1) ∣ ev g)
    {s : Set (Tag β)} (hg : g ∈ stack p t f s) :
    ∃ r ∈ t.low (E * t.bound + 1) ∩ s, g ∈ stack p t f (Set.Ici r) := by
  let L := t.low (E * t.bound + 1)
  have hn : (L ∩ s).Nonempty := by
    by_contra empty
    -- Without a low label every generator has at least `E + 1` factors.
    let P : Ideal ℤ_[p] := Ideal.span {(p.val : ℤ_[p]) ^ (E + 1)}
    have sub : stack p t f s ≤ Submodule.comap ev.toLinearMap P := by
      refine stack_le fun l hl => ?_
      have hlen : E + 1 ≤ l.length := by
        by_contra! short
        have low := (t.mass_le l).trans (Nat.mul_le_mul_right t.bound (Nat.le_of_lt_succ short))
        exact empty ⟨t.tag l, ⟨Nat.lt_succ_of_le low, Set.mem_range_self _⟩, hl⟩
      exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow _ hlen).trans (h.dvd_eval l))
    exact hd (Ideal.mem_span_singleton.mp (show ev g ∈ P from sub hg))
  obtain ⟨r, hr, least⟩ :=
    Set.exists_min_image (L ∩ s) id ((t.low_finite _).inter_of_left s) hn
  refine ⟨r, hr, stack_le (fun k hk => stack_mem ?_) hg⟩
  rcases lt_or_ge (t.mass k) (E * t.bound + 1) with small | large
  · exact least _ ⟨⟨small, Set.mem_range_self _⟩, hk⟩
  · exact (Tag.lt_of_mass_lt (r := r) (s := t.tag k) (hr.1.1.trans_le large)).le

/-- If every label of mass at most `E * t.bound` is bright, every relation
specializes to a multiple of `p ^ (E + 1)`. -/
theorem dvd_of_bright (ha : act g = 0)
    (bright : ∀ l, t.mass l ≤ E * t.bound → Bright act t f l) :
    (p.val : ℤ_[p]) ^ (E + 1) ∣ ev g := by
  by_contra hd
  have hg : g ∈ stack p t f Set.univ := by
    have hg₀ : g ∈ t.deep p f 0 := by
      rw [Weight.deep_zero, h.gen]
      trivial
    exact Weight.deep_le (fun _ _ => stack_mem (Set.mem_univ _)) hg₀
  -- Maximize the leading label. A bright label would allow a strictly larger one.
  let S := {r ∈ t.low (E * t.bound + 1) | g ∈ stack p t f (Set.Ici r)}
  have fin : S.Finite := (t.low_finite (E * t.bound + 1)).subset fun _ hr => hr.1
  obtain ⟨r, hr, start⟩ := h.low_start hd hg
  obtain ⟨_, ⟨⟨low, l, rfl⟩, lead⟩, greatest⟩ :=
    Set.exists_max_image S id fin ⟨r, hr.1, start⟩
  have rest := h.eliminate (bright l (Nat.le_of_lt_succ low)) lead ha
  obtain ⟨q, hq, later⟩ := h.low_start hd rest
  exact (greatest q ⟨hq.1, later⟩).not_gt hq.2

/--
A relation with bounded-content specialization must silence some low
label no matter how many labels are present.
-/
theorem dull (he : ev g = p.val ^ E) (ha : act g = 0) :
    ∃ l, t.mass l ≤ E * t.bound ∧ ¬ Bright act t f l := by
  by_contra! bright
  have hd := h.dvd_of_bright ha bright
  rw [he, pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit] at hd
  exact Nat.not_succ_le_self E hd

end

end Dry

variable [Finite α] [Finite β]

public def Tone.cost (B N : ℕ) : ℕ :=
  B * (N * B * t.bound * (2 * ((t.bound + 1) * t.bound) + 1) ^ Nat.card β)

variable {ev act t f} {n : ℕ}

/--
Entropy of degree better than the number d of color dimensions, together
with small crown, forces arbitrarily thick eigenvectors at any augmentation.
Here only a single scale (at sufficiently high entropy) is needed at a time.
Unlike a qualitative flatness/support argument this gives uniform control
of the finite stage, and doesn't require lower bounds on algebra complexity.
-/
public theorem Dry.eigen
    [Finite X]
    (h : Dry ev act t f n)
    (B N : ℕ) (hB : Nat.card (crown ev act) ≤ B)
    (hX : p.val ^ (t.cost B N * (n + 1) ^ Nat.card β) < Nat.card X)
    : ∃ x : X, p.val ^ N • x ≠ 0 ∧ ∀ a, act a x = ev a • x := by
  by_contra! hv
  let := Fintype.ofFinite β
  let := LinearOrder.lift' _ (Fintype.equivFin β).injective
  obtain ⟨g, he, ha⟩ :=
    det_trick ev act _ B hB h.sep (p.val ^ N) (by
      intro x hx
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      by_contra hn
      obtain ⟨_, hbad⟩ := hv x hn
      exact hbad (hx _))
  rw [← pow_mul] at he
  obtain ⟨l, hl, hb⟩ := h.dull he ha
  have thin := t.boundary _ _ _ h.active_subset l hl (fun _ hm => hb (h.active_prefix hm))

  apply hX.not_ge
  have bound : Nat.card (crown ev act) ≤ p.val ^ B :=
    hB.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left p.property.two_le _))
  rw [Tone.cost, mul_assoc, mul_assoc (N * B * _), ← mul_pow, pow_mul]
  refine h.card_le.trans ((Nat.pow_le_pow_left bound _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos p.property.pos) (thin.trans ?_)))
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  generalize t.bound = k
  rw [add_mul _ _ (n + 1), one_mul, mul_assoc 2, mul_right_comm (k + 1)]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (by rw [add_mul, mul_add, mul_comm k n, one_mul]; omega)))
    (by omega)

end
end OAI.NumberTheory.RankCircuits.XL.Wash
