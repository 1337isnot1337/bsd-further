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
  induction m generalizing z c with
  | zero =>
    have ne : T.psi z x ≠ 0 := by
      rw [Ne, psi_eq_zero, add_comm, ← map_add]
      exact hz rfl
    exact ⟨_, ((T.sec_psi z).const_mul (c / T.psi z x)).adjust (by simp) rfl,
      div_mul_cancel₀ _ ne⟩
  | succ m ih =>
    -- Choose a factor nonzero at x and leave a label that also avoids -x.
    obtain ⟨b, hb, h⟩ := ((generic_ne (-pr x)).and (generic_ne (pr (z + x)))).exists
    have ne : T.psi b x ≠ 0 := by
      rw [Ne, psi_eq_zero]
      exact fun e => hb (eq_neg_of_add_eq_zero_right e)
    have rest : pr (z - b + x) ≠ 0 := by
      rw [sub_add_eq_add_sub, map_sub]
      exact sub_ne_zero.mpr h.symm
    obtain ⟨g, hg, eg⟩ := ih (z - b) (c / T.psi b x) (fun _ => rest)
    refine ⟨_, (hg.mul (T.sec_psi b)).adjust (by simp) (sub_add_cancel ..), ?_⟩
    rw [eg, div_mul_cancel₀ _ ne]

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

/-- Solve modulo a product of n theta factors. The coefficient of t has degree
k + n and label u plus the sum of the factor labels. The factors may repeat. -/
private lemma pencil_prod (ht : T.Sec d z t) {k : ℤ} (hk : 0 ≤ k) {u : Z}
    (hu : k = 0 → pr u ≠ 0) {n : ℕ} (p : Fin n → Z) (hp : ∀ i, t (-p i) ≠ 0)
    (hf : T.Sec (d + (k + n)) (z + (u + ∑ i, p i)) f) :
    ∃ a b, T.Sec (d + k) (z + u) a ∧ T.Sec (k + n) (u + ∑ i, p i) b ∧
      ∀ x, f x = (∏ i, T.psi (p i) x) * a x + t x * b x := by
  induction n generalizing f with
  | zero =>
    exact ⟨f, _, hf.adjust (by simp) (by simp), T.sec_zero _ _, by simp⟩
  | succ n ih =>
    let v := u + ∑ i : Fin n, p i.succ
    have label : u + ∑ i, p i = v + p 0 := by
      rw [Fin.sum_univ_succ, add_comm (p 0), ← add_assoc]
    rw [Nat.cast_succ, ← add_assoc k, label] at hf ⊢
    -- Match f at the first zero before dividing the difference by its factor.
    have avoid (h : k + n = 0) : pr (v + p 0 + -p 0) ≠ 0 := by
      have hn : n = 0 := by omega
      subst n
      simpa [v] using hu (by omega)
    obtain ⟨g, hg, eg⟩ := T.interpolate_one (m := k + n) (by omega) (v + p 0) (-p 0)
      avoid (f (-p 0) / t (-p 0))
    have van : f (-p 0) - t (-p 0) * g (-p 0) = 0 := by
      rw [eg, mul_div_cancel₀ _ (hp 0), sub_self]
    obtain ⟨r, hr, eq⟩ := (hf.sub (ht.mul hg)).divide_psi van
    rw [← add_assoc d, add_sub_cancel_right, ← add_assoc z, add_sub_cancel_right] at hr
    obtain ⟨a, b, ha, hb, er⟩ := ih (fun i => p i.succ) (fun i => hp i.succ) hr
    refine ⟨a, _, ha, (hb.mul (T.sec_psi (p 0))).add hg, fun x => ?_⟩
    rw [Fin.prod_univ_succ, sub_eq_iff_eq_add.mp (eq x), er]
    ring

/-- Base point free pencil trick. -/
lemma pencil_trick (hs : T.Sec d z s) (ht : T.Sec d z t)
    (cover : ∀ x, s x ≠ 0 ∨ t x ≠ 0) (hd : 0 < d)
    (he : d ≤ e) (hne : e = d → pr w ≠ pr z)
    (hf : T.Sec (d+e) (z+w) f) :
    ∃ a b, T.Sec e w a ∧ T.Sec e w b ∧ ∀ x, f x = s x * a x + t x * b x := by
  lift d to ℕ using hd.le
  obtain ⟨p, c, sum, eq⟩ := hs.factor_pos (by omega)
  -- The cover makes t nonzero at every root of s and s nonzero at a root of t.
  have hp (i) : t (-p i) ≠ 0 := by
    apply (cover _).resolve_left
    apply not_not.mpr
    rw [eq, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  have hc : c ≠ 0 := by
    obtain ⟨x, hx⟩ := ht.exists_zero hd
    have nz := (cover x).resolve_right (not_not.mpr hx)
    rw [eq] at nz
    exact left_ne_zero_of_mul nz
  have hu : e - d = 0 → pr (w - z) ≠ 0 := by
    intro h
    rw [map_sub]
    exact sub_ne_zero.mpr (hne (by omega))
  obtain ⟨a, b, ha, hb, rep⟩ := pencil_prod ht (sub_nonneg.mpr he) hu p hp
    (hf.adjust (by omega) (by rw [sum, sub_add_cancel]))
  rw [sum, sub_add_cancel, sub_add_cancel] at hb
  refine ⟨_, b, (ha.div_const c).adjust (by omega) (add_sub_cancel ..), hb, fun x => ?_⟩
  rw [rep, eq, mul_comm c, mul_assoc, mul_div_cancel₀ _ hc]

end Theta
end OAI.NumberTheory.RankCircuits.EC
