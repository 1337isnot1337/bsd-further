/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Conversion
import OAI.NumberTheory.HeckeWeil.T.Basic.Gen

/-!
# Stacks

For two stacks with the same row type, tag each branch on both the
center and transverse alphabets. Each occupied site can then read the
branch, giving the arithmetic mean of the volumes plus an entropy term.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil T
open scoped Classical

variable {A E F : Type}
namespace QBox

/-- Tagged binary stack. -/
@[instance_reducible]
def plus (x : QBox A E) (y : QBox A F) : QBox (A ⊕ A) (E ⊕ F) where
  C := x.C ⊕ y.C
  s := Sum.elim x.s y.s
  col :=
    Sum.elim
      (fun c => Sum.elim (fun b => Sum.elim (x.col c b) 0) 0)
      (fun d => Sum.elim 0 (fun a => Sum.elim 0 (y.col d a)))

lemma Full.plus [Finite A]
    {x : QBox A E} {y : QBox A F} (hx : x.Full) (hy : y.Full) :
    (x.plus y).Full := by
  let := Fintype.ofFinite A
  refine full_iff.mpr ?_
  rintro b hb (a|a)
  · refine full_iff.mp hx (b ∘ Sum.inl) (fun c i => ?_) a
    simpa [QBox.plus] using hb (.inl c) (.inl i)
  · refine full_iff.mp hy (b ∘ Sum.inr) (fun c i => ?_) a
    simpa [QBox.plus] using hb (.inr c) (.inr i)

end QBox

namespace Sep.Fare
open QBox Real OAI.NumberTheory.ExtendedRiemannHypothesis

variable (f : Fare) [Finite A] [Finite E] [Finite F]

private abbrev part (x : QBox A E) (y : QBox A F) :
    ∀ i : Bool, QBox A (bif i then F else E)
  | false => x
  | true => y

local instance sideFinite (i : Bool) : Finite (bif i then F else E) := by
  cases i
  · exact inferInstanceAs (Finite E)
  · exact inferInstanceAs (Finite F)

private def index (A : Type) : A ⊕ A ≃ Σ _ : Bool, A where
  toFun := Sum.elim (fun a => ⟨false, a⟩) (fun a => ⟨true, a⟩)
  invFun x := bif x.1 then .inr x.2 else .inl x.2
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨(_|_), _⟩ <;> rfl

/-- Each of the three sites sees the side of the direct sum. -/
private lemma hub_plus (x : QBox A E) (y : QBox A F) (J : ℝ) :
    f.price.hubPrice 1 (((x.plus y).perm (index A)).plant f.z) J =
      soft (width {hub J, cloud 1 0, cloud 1 f.z} + (Tariff.cold ℚ).c)
        (fun i => f.price.hubPrice 1 ((part x y i).plant f.z) J) := by
  let g := ((x.plus y).perm (index A)).plant f.z
  let e : ∀ i : Bool, A × ((part x y i).plant f.z).X → (Σ _ : Bool, A) × g.X
    | false, (a, c, j) => (⟨false, a⟩, .inl c, .inl j)
    | true, (a, c, j) => (⟨true, a⟩, .inr c, .inr j)
  -- The first tag partitions the tensor. On the support the other tags agree.
  let T (i : Bool) (p : (Σ _ : Bool, A) × g.X) := if p.1.1 = i then g.tensor p else 0
  have total : ∑ i, T i = g.tensor := by
    funext p
    simp [Finset.sum_apply, T]
  have support (i p) (h : T i p ≠ 0) : p ∈ Set.range (e i) := by
    rcases p with ⟨⟨j, a⟩, c, k⟩
    have hj : j = i := of_not_not fun hn => h (ite_eq_right hn)
    subst j
    cases i <;> cases c <;> cases k <;>
      simp [T, Set.mem_range, e, part, g, Gen.tensor, plant, plus, perm, index] at h ⊢
  have supp : (g.place 1 (hub J)).supp ⊆
      ({hub J, cloud 1 0, cloud 1 f.z} : Finset Site) := by
    rintro a ⟨p, q, h⟩
    by_contra ha
    apply h
    refine ⟨fun d => (ha (by rw [d]; simp)).elim, fun b d => ?_⟩
    refine ⟨fun u => (ha ?_).elim, fun v => (ha ?_).elim⟩
    · rw [← d, u]; simp
    · rw [← d, v]; simp
  have sep : ∀ a ∈ ({hub J, cloud 1 0, cloud 1 f.z} : Finset Site),
      ∀ i j p q, (g.place 1 (hub J)).rel a p q → T i p ≠ 0 → T j q ≠ 0 → i = j := by
    intro a ha i j p q rel hp hq
    obtain ⟨u, rfl⟩ := support i p hp
    obtain ⟨v, rfl⟩ := support j q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · have h := rel.1 rfl
      cases i <;> cases j <;> first | rfl | cases h
    · have h := (rel.2 0 rfl).1 rfl
      cases i <;> cases j <;> first | rfl | cases h
    · have h := (rel.2 f.z rfl).2 rfl
      cases i <;> cases j <;> first | rfl | cases h
  change f.price.score (g.place 1 (hub J)) (g.s ∘ Prod.snd) g.tensor = _
  rw [← total, Price.score_direct _ (sep_place g J) (score_place g J)
    (Finset.insert_nonempty ..) supp T sep]
  refine congrArg (soft _) (funext fun i => ?_)
  unfold Price.hubPrice
  refine Price.score_congr _ (sep_place ..) (sep_place ..) (score_place ..)
    (score_place ..) (e i) id ?_ ?_ (fun a _ => ⟨a, rfl⟩) (fun _ => by cases i <;> rfl) ?_
  · rintro a ⟨p, c, j⟩ ⟨q, d, k⟩
    refine and_congr (imp_congr_right fun _ => ?_) (forall_congr' fun _ => forall_congr' fun _ => ?_)
    · cases i <;> simp [e]
    · refine and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_)
      all_goals
        cases i
        · exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
        · exact ⟨Sum.inr.inj, congrArg Sum.inr⟩
  · exact support i
  · intro p
    cases i <;> rfl

lemma w_plus [Nonempty A] {x : QBox A E} {y : QBox A F} (hx : x.Full) (hy : y.Full) :
    f.w (x.plus y) = (f.w x + f.w y) / 2 + f.h / 2 * log 2 := by
  have hf : ∀ i, (part x y i).Full := by rintro (_|_); exact hx; exact hy
  rw [f.w_iso ((x.plus y).iso_perm (index A))]
  have h := f.price.t_sum 1 (fun i => (hf i).plant f.z)
    (((hx.plus hy).iso ((x.plus y).iso_perm (index A))).plant f.z) (f.hub_plus x y)
  have hp : 0 < (Nat.card A : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hc : Nat.card (Σ _ : Bool, A) = Nat.card A + Nat.card A :=
    (Nat.card_congr (index A)).symm.trans Nat.card_sum
  unfold Price.total at h
  rw [abs_one, one_mul, width_pair, dist_zero_left, hc, Nat.cast_add, ← two_mul,
    Fintype.sum_bool, Fintype.sum_bool, log_mul (by norm_num) hp.ne'] at h
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) hp).ne'
  unfold w
  rw [h]
  dsimp [part, Fare.h]
  ring

end Sep.Fare
end OAI.NumberTheory.BSD.RADCOM
