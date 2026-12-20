/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask
public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws

/-!
# Copying over infinite fields
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

namespace Copy

variable {K S X Y : Type} [Field K] [Finite X]

abbrev tensorObj (L : Layout S X) (x : X → K) : Obj K S := (Raw.of L x).obj

lemma tensorObj_prod [Finite Y] (L : Layout S X) (M : Layout S Y) (t : X → K) (v : Y → K) :
    tensorObj (L.prod M) (tmul t v) = tensorObj L t * tensorObj M v := rfl

lemma tensorObj_power (L : Layout S X) (t : X → K) (n : ℕ) :
    tensorObj (L.pow n) (tpow t n) = tensorObj L t ^ n :=
  (Raw.of L t).power_obj n

lemma res_pull [Finite Y] {L : Layout S X} {M : Layout S Y} {x : X → K} {y : Y → K}
    {f : Y → X} (hf : M.Local L f) (h : ∀ j, y j = x (f j)) :
    (tensorObj L x).Res (tensorObj M y) := by
  rw [funext h]
  exact Layout.res_pull x hf

end Copy

namespace Copy.LabelMask

variable {K S X J A B : Type} [Field K]

lemma extract [Nonempty J] (L : Layout S X) (s : S) (P : X → J → Prop)
    (h : ∀ x y j k, P x j → P y k → L.rel s x y → j = k) :
    ∃ r, L.At s r ∧ ∀ x j, P x j → r x = j := by
  have e (i : L.Leg s) : ∃ j, ∀ x k, P x k → L.coord s x = i → j = k := by
    by_cases hx : ∃ x j, P x j ∧ L.coord s x = i
    · obtain ⟨x,j,hx,rfl⟩ := hx
      exact ⟨j, fun y k hy he => h x y _ _ hx hy ((L.coord_eq_iff ..).mp he.symm)⟩
    exact ⟨Classical.ofNonempty,fun x k hx' he => (hx ⟨x,k,hx',he⟩).elim⟩
  choose f hf using e
  exact ⟨_,(L.at_coord s).then_apply f, fun _ _ hp => hf _ _ _ hp rfl⟩

lemma homogenize (c : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, ∀ n : ℕ, n*x ≤ n*(y+ε*c) + d) : x ≤ y := by
  by_contra! hx
  obtain ⟨ε,hε,e⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*c < x-y := by
    obtain ⟨ε,hε,e⟩ := exists_between (div_pos (sub_pos.mpr hx)
      (show 0 < |c|+1 by positivity))
    exact ⟨ε,hε,(mul_le_mul_of_nonneg_left
      (show c ≤ |c|+1 by linarith only [le_abs_self c]) hε.le).trans_lt <|
        (lt_div_iff₀ (by positivity)).mp e⟩
  obtain ⟨d,hd⟩ := h ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (d/(x-y-ε*c))
  linarith only [(div_lt_iff₀ (by linarith only [e])).mp hn, hd n]

lemma many [Infinite K] [Finite X] [Fintype A] [Fintype B] [Nonempty A]
    [Fintype J] [Nonempty J]
    (p : LabelPrice K S) (a : A → S) (b : B → S)
    (L : Layout S X) (t : X → K) (j : X → J)
    (read : ∀ i x y, t x ≠ 0 → t y ≠ 0 → L.rel (a i) x y → j x = j y) :
    let M := L.prod (Layout.shared b J)
    let y (z : X × (B → J)) := if ∀ k, z.2 k = j z.1 then t z.1 else 0
    p (tensorObj M y) ≤ p (tensorObj L t) + (p.width (Sum.elim a b) - p.width a)*bits J := by
  intro M y
  by_cases hy : tensorObj M y = 0
  · simp only [hy, LabelPrice.zero]
    refine add_nonneg (p.nonneg _) (mul_nonneg (sub_nonneg.mpr <| p.width_mono ?_)
      (bits_nonneg _))
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  choose r hr er using fun i => extract L (a i) (fun x k => t x ≠ 0 ∧ j x = k)
    (by rintro x z _ _ ⟨hx,rfl⟩ ⟨hz,rfl⟩; exact read i x z hx hz)
  apply homogenize (p.width (Sum.elim a b)*bits J)
  intro ε hε
  obtain ⟨c,hc⟩ := masks K a b hε
  refine ⟨p.width (Sum.elim a b)*c, fun n => ?_⟩
  obtain ⟨P,chk,hP⟩ := hc (Fin n → J)
  let s := Finset.univ.image (Sum.elim a b)
  have ha (i) : a i ∈ s := Finset.mem_image.mpr ⟨Sum.inl i,Finset.mem_univ _,rfl⟩
  have hb (i) : b i ∈ s := Finset.mem_image.mpr ⟨Sum.inr i,Finset.mem_univ _,rfl⟩
  have : Nonempty s := ⟨⟨_,ha Classical.ofNonempty⟩⟩
  have budget := hP.cost (sites_supp ha hb) p
  have e : p.width (Sum.elim a b) = p.width (Subtype.val : s → S) := by
    have eq : Set.range (Sum.elim a b) = Set.range (Subtype.val : s → S) := by simp [s]; rfl
    exact le_antisymm (p.width_mono eq.le) (p.width_mono eq.ge)
  rw [← e] at budget
  let catalyst := (Raw.label K a (Fin n → J)).obj
  have get : (((tensorObj L t)^n) *
      tensorObj (sites a b _) (fun z => if P z then (1:K) else 0)).Res
      ((tensorObj M y)^n * catalyst) := by
    change Obj.Res _ (_ * tensorObj (Layout.shared a _) (shared A (Fin n → J) K))
    rw [← tensorObj_power, ← tensorObj_power, ← tensorObj_prod, ← tensorObj_prod]
    apply res_pull (f := fun z => ((fun d => (z.1 d).1),
      (fun i d => r i (z.1 d).1), (fun k d => (z.1 d).2 k), z.2))
    · intro s x x' h
      refine ⟨fun d => (h.1 d).1, ?_, ?_, h.2⟩
      · rintro i rfl
        exact funext fun d => hr i _ _ (h.1 d).1
      exact fun k e => funext fun d => (h.1 d).2 k e
    · rintro ⟨z,u⟩
      simp only [tmul_apply, tpow_apply]
      by_cases nz : ∀ d, t (z d).1 ≠ 0
      · simp only [er _ _ _ ⟨nz _,rfl⟩, chk, shared, y]
        simp [Finset.prod_ite_zero, funext_iff, forall_comm (α := B) (β := Fin n)]
        rw [← ite_and]
        congr 1
        exact propext and_comm
      · obtain ⟨d,hd⟩ := not_forall.mp nz
        have h := not_ne_iff.mp hd
        have h' : y (z d) = 0 := by simp [y,h]
        rw [Finset.prod_eq_zero (Finset.mem_univ d) h',
          Finset.prod_eq_zero (Finset.mem_univ d) h, zero_mul, zero_mul]
  have pay := (p.res get).trans ((p.mul_le ..).trans (add_le_add le_rfl budget))
  rw [p.mul (pow_ne_zero _ hy) (Raw.label_ne _ _ _), p.pow, p.pow] at pay
  rw [p.label, bits_fun, Nat.card_fin] at pay
  linarith only [pay]

end Copy.LabelMask

theorem LabelCopyBound.of_prerequisites : LabelCopyBound where
  copy {K S X J A B} _ _ _ _ _ _ _ _ p L t a b read := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    obtain ⟨o⟩ := ‹Nonempty A›
    obtain ⟨j,_,e⟩ := Copy.LabelMask.extract L (a o) (fun x k => t k x ≠ 0)
      (fun x y j k => read o j k x y)
    let v := ∑ k, t k
    have off x k (h : k ≠ j x) : t k x = 0 :=
      not_ne_iff.mp fun g => h (e x k g).symm
    have hv x : v x = t (j x) x := by
      unfold v
      rw [Finset.sum_apply,Fintype.sum_eq_single (j x)]
      exact off x
    have h := Copy.LabelMask.many p a b L v j fun i x y hx hy =>
      read i _ _ x y ((hv x) ▸ hx) ((hv y) ▸ hy)
    refine le_trans (p.res ?_) h
    unfold stamp
    apply Copy.res_pull (Layout.local_id _)
    intro z
    rw [Finset.sum_apply, Fintype.sum_eq_single (j z.1)]
    · simp [funext_iff,hv]
    · intro k hk
      simp [off _ _ hk]

end OAI.NumberTheory.Transcendence.TensorRate
