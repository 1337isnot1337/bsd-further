/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.EC.Factor

/-!
# Unary Riemann–Roch and pencil trick
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Function Module

namespace Theta

variable (T : Theta) {d : ℤ}

def sample (d : ℤ) (z : Z) {ι : Type*} (u : ι → Z) : T.space d z →ₗ[ℂ] (ι → ℂ) where
  toFun f i := f.val (u i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sample_apply {z} {ι : Type*} {u : ι → Z} (f : T.space d z) (i) :
    T.sample d z u f i = f.val (u i) := rfl

instance (d z) : FiniteDimensional ℂ (T.space d z) := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq Pt (d.toNat + 1)
  refine FiniteDimensional.of_injective (T.sample d z (fun p : s ↦ p.val.up)) ?_
  intro f g h
  exact Subtype.ext ((space_sec f).ext_finset (space_sec g) s (by omega)
    (fun p hp ↦ ⟨p.up, pr_up p, congrFun h ⟨p, hp⟩⟩))

/-- Prescribe a value at x in degree m + 1. For m = 0 we assume that
x and -z have different images on the torus. -/
private lemma interpolate_one {m : ℤ} (hm : 0 ≤ m) (z x : Z)
    (hz : m = 0 → pr (z + x) ≠ 0) (c : ℂ) :
    ∃ g, T.Sec (m + 1) z g ∧ g x = c := by
  lift m to ℕ using hm
  -- Use m equal factors and one final factor to make up the label z.
  have factors : ∃ a : Z, T.psi a x ^ m ≠ 0 ∧ T.psi (z - m • a) x ≠ 0 := by
    by_cases h : m = 0
    · subst m
      refine ⟨0, by simp, ?_⟩
      simpa [add_comm] using hz rfl
    letI : NeZero m := ⟨h⟩
    -- Choose the total label b of the m factors before dividing it by m.
    obtain ⟨b, hb, hr⟩ := ((generic_ne (-(m • pr x))).and (generic_ne (pr (x + z)))).exists
    refine ⟨Z.frac m b, pow_ne_zero m ?_, ?_⟩
    · intro e
      have zero : m • (pr x + pr (Z.frac m b)) = m • (0 : Pt) :=
        congrArg (fun P : Pt => m • P) ((T.psi_eq_zero _ _).mp e)
      rw [smul_add, ← map_nsmul pr m (Z.frac m b), Z.nsmul_frac, smul_zero] at zero
      exact hb (eq_neg_of_add_eq_zero_right zero)
    · rw [Z.nsmul_frac, Ne, psi_eq_zero, ← map_add, ← add_sub_assoc, map_sub]
      exact sub_ne_zero.mpr hr.symm
  obtain ⟨a, ha, hr⟩ := factors
  have prod := ((T.sec_psi a).pow m).mul (T.sec_psi (z - m • a))
  rw [mul_one, add_sub_cancel] at prod
  exact ⟨_, prod.const_mul (c / _), div_mul_cancel₀ _ (mul_ne_zero ha hr)⟩

lemma exists_sample (n : ℕ) (z : Z) (hz : n = 0 → pr z ≠ 0)
    (P : Z → Prop) (hP : ∀ᶠ x in generic, P x) :
    ∃ u : Fin n → Z, Bijective (T.sample n z u) ∧ ∀ i, P (u i) := by
  induction n generalizing z P with
  | zero =>
    rw [Nat.cast_zero]
    refine ⟨Fin.elim0, ⟨?_,fun _ ↦ ⟨0, Subsingleton.elim ..⟩⟩, fun i ↦ i.elim0⟩
    intro f g _
    exact Subtype.ext (funext fun x ↦
      ((space_sec f).zero_of_nonperiod (hz rfl) x).trans
        ((space_sec g).zero_of_nonperiod (hz rfl) x).symm)
  | succ n ih =>
    obtain ⟨a, ha, haz⟩ := (hP.and (generic_psi_ne T z)).exists
    have nw : pr (z - -a) ≠ 0 := by
      rw [sub_neg_eq_add,add_comm,map_add]
      exact (T.psi_eq_zero z a).not.mp haz
    obtain ⟨u,⟨inj,surj⟩,hu⟩ := ih (z - -a) (fun _ ↦ nw)
      (fun x ↦ P x ∧ T.psi (-a) x ≠ 0) (hP.and (generic_psi_ne T (-a)))
    refine ⟨Fin.cons a u, ⟨?_,?_⟩, Fin.cases (by simpa) (fun i ↦ by simpa using (hu i).1)⟩

    · rw [injective_iff_map_eq_zero]
      intro f hf
      obtain ⟨v,hv,eq⟩ := (space_sec f).divide_psi (a := -a)
        (by simpa only [sample_apply, Fin.cons_zero, Pi.zero_apply, neg_neg] using congrFun hf 0)
      rw [Nat.cast_succ,add_sub_cancel_right] at hv
      have e : (⟨v,hv⟩ : T.space n (z - -a)) = 0 := by
        apply inj; rw [map_zero]; funext i
        exact (mul_eq_zero_iff_left (hu i).2).mp (by
          simpa only [sample_apply,Fin.cons_succ,eq,Pi.zero_apply] using congrFun hf i.succ)
      exact Subtype.ext (funext fun x ↦ by
        rw [eq, show v x = 0 from congrFun (congrArg Subtype.val e) x,mul_zero]; rfl)
    · intro c
      obtain ⟨g, hg, g0⟩ := T.interpolate_one (m := n) (by omega) z a
        (fun _ => by simpa using nw) (c 0)
      rw [← Nat.cast_succ] at hg
      obtain ⟨v,hv⟩ := surj fun i ↦ (c i.succ - g (u i)) / T.psi (-a) (u i)
      refine ⟨⟨fun x ↦ v.val x * T.psi (-a) x + g x,
        ((((space_sec v).mul (T.sec_psi _)).adjust (by simp) (by abel)).add hg)⟩, ?_⟩

      funext i; rw [sample_apply]
      dsimp only
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero,g0,show T.psi (-a) a = 0 by simp,mul_zero,zero_add]
      | succ i =>
        rw [Fin.cons_succ, ←sample_apply T v i,hv]
        dsimp only
        rw [div_mul_cancel₀ _ (hu i).2,sub_add_cancel]

lemma exists_sample' (z : Z) (hd : 0 ≤ d) (hz : d = 0 → pr z ≠ 0) :
    ∃ u : Fin d.toNat → Z, Bijective (T.sample d z u) := by
  obtain ⟨u,hu,_⟩ := T.exists_sample d.toNat z (fun _ ↦ hz (by omega)) (fun _ ↦ True)
    (Eventually.of_forall fun _ ↦ trivial)
  rw [Int.toNat_of_nonneg hd] at hu
  exact ⟨_,hu⟩

lemma finrank_space (z : Z) (hd : 0 ≤ d) (hz : d = 0 → pr z ≠ 0) :
    (finrank ℂ (T.space d z) : ℤ) = d := by
  obtain ⟨u,hu⟩ := T.exists_sample' z hd hz
  rw [(LinearEquiv.ofBijective _ hu).finrank_eq]
  simp [hd]

lemma rr (z : Z) (hd : 0 < d) : (finrank ℂ (T.space d z) : ℤ) = d :=
  T.finrank_space z hd.le (by omega)

lemma interpolation (z : Z) (hd : 0 < d) :
    ∃ (u : Fin d.toNat → Z) (b : Fin d.toNat → Z → ℂ),
      (∀ i, T.Sec d z (b i)) ∧ ∀ f, T.Sec d z f → ∀ x, f x = ∑ i, f (u i) * b i x := by
  obtain ⟨u,hu⟩ := T.exists_sample' z hd.le (by omega)
  let e := LinearEquiv.ofBijective _ hu
  let b := fun i ↦ e.symm (Pi.single i 1)
  refine ⟨u, fun i ↦ (b i).val, fun i ↦ space_sec _, fun f hf x ↦ ?_⟩
  have h : (⟨f,hf⟩ : T.space d z) = ∑ i, f (u i) • b i := by
    apply e.injective
    simp only [b, map_sum, map_smul, e.apply_symm_apply, ←Pi.single_smul,
      smul_eq_mul,mul_one,Finset.univ_sum_single]
    rfl
  simpa [Submodule.coe_sum,Finset.sum_apply] using congrArg (fun a ↦ a.val x) h

variable {T} {e : ℤ} {z w : Z} {s t f : Z → ℂ}

/-- Solve f = s a + t b by removing one zero of s at a time.
The excess degree k and label u of b over s stay fixed. -/
private lemma pencil_aux (ht : T.Sec d z t) (hd : 0 < d) {k : ℤ} (hk : 0 ≤ k) {u : Z}
    (hu : k = 0 → pr u ≠ 0) {n : ℕ} {v : Z} (hs : T.Sec n v s) (hv : n = 0 → v = 0)
    (cover : ∀ x, s x ≠ 0 ∨ t x ≠ 0)
    (hf : T.Sec (d + (k + n)) (z + (u + v)) f) :
    ∃ a b, T.Sec (d + k) (z + u) a ∧ T.Sec (k + n) (u + v) b ∧
      ∀ x, f x = s x * a x + t x * b x := by
  induction n generalizing v s f with
  | zero =>
    -- The cover makes the constant section nonzero at a zero of t.
    obtain ⟨y, hy⟩ := ht.exists_zero hd
    have ne := (cover y).resolve_right (not_not.mpr hy)
    rw [hv rfl, Nat.cast_zero] at hs hf ⊢
    refine ⟨_, _, (hf.div_const (s y)).adjust (by simp) (by simp), T.sec_zero _ _, ?_⟩
    intro x
    rw [hs.constant x y, mul_div_cancel₀ _ ne, mul_zero, add_zero]
  | succ n ih =>
    -- At the last step use the prescribed zero, leaving label zero.
    obtain ⟨p, hp, last⟩ : ∃ p, s (-p) = 0 ∧ (n = 0 → v - p = 0) := by
      by_cases hn : n = 0
      · have one : T.Sec 1 v s := hs.adjust (by omega) rfl
        exact ⟨v, one.zero_of_one, fun _ => sub_self _⟩
      obtain ⟨x, hx⟩ := hs.exists_zero (by omega)
      exact ⟨-x, by simpa using hx, fun h => (hn h).elim⟩
    obtain ⟨q, hq, eq⟩ := hs.divide_psi hp
    rw [Nat.cast_succ, add_sub_cancel_right] at hq
    have cover' (x) : q x ≠ 0 ∨ t x ≠ 0 := by
      have h := cover x
      rw [eq] at h
      exact h.imp_left right_ne_zero_of_mul
    -- Match f at the zero before dividing the difference by the same factor as s.
    rw [Nat.cast_succ, ← add_assoc k] at hf ⊢
    have avoid (h : k + n = 0) : pr (u + v + -p) ≠ 0 := by
      rw [← sub_eq_add_neg, add_sub_assoc, last (by omega), add_zero]
      exact hu (by omega)
    have tp := (cover _).resolve_left (not_not.mpr hp)
    obtain ⟨g, hg, eg⟩ := T.interpolate_one (m := k + n) (by omega) (u + v) (-p)
      avoid (f (-p) / t (-p))
    obtain ⟨r, hr, er⟩ := (hf.sub (ht.mul hg)).divide_psi (a := p) (by
      rw [eg, mul_div_cancel₀ _ tp, sub_self])
    obtain ⟨a, b, ha, hb, rep⟩ := ih hq last cover' (hr.adjust (by omega) (by abel))
    have label : u + (v - p) + p = u + v := by abel
    refine ⟨a, _, ha, ((hb.mul (T.sec_psi p)).adjust rfl label).add hg, fun x => ?_⟩
    rw [sub_eq_iff_eq_add.mp (er x), rep, eq]
    ring

/-- Base point free pencil trick. -/
lemma pencil_trick (hs : T.Sec d z s) (ht : T.Sec d z t)
    (cover : ∀ x, s x ≠ 0 ∨ t x ≠ 0) (hd : 0 < d)
    (he : d ≤ e) (hne : e = d → pr w ≠ pr z)
    (hf : T.Sec (d+e) (z+w) f) :
    ∃ a b, T.Sec e w a ∧ T.Sec e w b ∧ ∀ x, f x = s x * a x + t x * b x := by
  have hu : e - d = 0 → pr (w - z) ≠ 0 := by
    intro h
    rw [map_sub]
    exact sub_ne_zero.mpr (hne (by omega))
  lift d to ℕ using hd.le
  simpa only [add_sub_cancel, sub_add_cancel] using
    pencil_aux ht hd (sub_nonneg.mpr he) hu hs (by omega) cover
      (hf.adjust (by rw [sub_add_cancel]) (by rw [sub_add_cancel]))

end Theta
end OAI.NumberTheory.RankCircuits.EC
