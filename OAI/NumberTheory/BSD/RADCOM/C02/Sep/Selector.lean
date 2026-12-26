/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Board
public import OAI.NumberTheory.HeckeWeil.T.Score.Refine

/-!
# Partially tagged sums

A selector is shared between two designated sites, but not the others.
One cannot apply the full direct sum formula to such a selector. We
compare in arbitrary contexts and cancel a common summand by reuse.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sep.Selector

open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft soft_mono)
open Real Filter
open scoped Classical Topology

abbrev Weights := Bool → ℝ
abbrev Term := Weights × Weights
abbrev Bag := Multiset Term

variable {I K X : Type} [Fintype I] [Fintype K] [Finite X]

def bundle (A : I → Term) : Bag := ∑ i, {A i}

lemma bundle_onto (C : Bag) : ∃ (I : Type) (_ : Fintype I) (A : I → Term), bundle A = C := by
  induction C using Multiset.induction with
  | empty => exact ⟨Empty, inferInstance, Empty.elim, by simp [bundle]⟩
  | cons a s ih =>
    obtain ⟨I, _, A, rfl⟩ := ih
    exact ⟨Option I, inferInstance, (Option.elim · a A), by simp [bundle, Fintype.sum_option]⟩

lemma bundle_iso {A : I → Term} {B : K → Term} (h : bundle A = bundle B) :
    ∃ e : I ≃ K, ∀ i, B (e i) = A i := by
  have count {J : Type} [Fintype J] (x : Term) (F : J → Term) :
      Fintype.card {i // F i = x} = Multiset.count x (bundle F) := by
    change _ = (Multiset.countAddMonoidHom x) (bundle F)
    simp [Fintype.card_subtype, bundle, map_sum, eq_comm, Multiset.count_singleton]
  have hc (x) : Fintype.card {i // A i = x} = Fintype.card {i // B i = x} := by
    rw [count, count, h]
  exact ⟨_, Equiv.ofFiberEquiv_map (fun x => Fintype.equivOfCardEq (hc x))⟩

structure Test (X : Type) where
  p : Price Site (Tariff.cold ℚ)
  V : View Site X
  sep : V.Separates
  a : Site
  b : Site
  pos : 0 < dist a b
  x : X → Bool
  y : X → Bool
  hx : V.Has a x
  hy : V.Has b y

namespace Test
variable (D : Test X)

def J := dist D.a D.b
def tags (I : Type) := ghzView {D.a, D.b} I
def sites (I : Type) := D.V.prod (D.tags I)
def eval (z : Term) (p : X) := z.1 (D.x p) + z.2 (D.y p)
def w (A : I → Term) (p : X × I) := D.eval (A p.2) p.1
def charge (A : I → Term) := D.p.score (D.sites I) (D.w A) (fun _ => 1)

omit [Finite X] in
lemma sep_sites (I : Type) : (D.sites I).Separates :=
  D.sep.prod fun _ _ h => h D.a (by simp)

omit [Finite X] [Fintype I] in
lemma scored (A : I → Term) : (D.sites I).Score (D.w A) :=
  .add (.site D.a fun _ _ h => congrArg₂ (fun i j => (A i).1 j) (h.2 (by simp)) (D.hx h.1))
    (.site D.b fun _ _ h => congrArg₂ (fun i j => (A i).2 j) (h.2 (by simp)) (D.hy h.1))

lemma prices : ∃ q : Bag → WithBot ℝ, ∀ (I : Type) [Fintype I] (A : I → Term),
    q (bundle A) = D.charge A := by
  choose L inst F h using bundle_onto
  refine ⟨fun C => D.charge (F C), fun I _ A => ?_⟩
  obtain ⟨e, he⟩ := bundle_iso (h (bundle A))
  refine D.p.sc_iso ((Equiv.refl X).prodCongr e) ?_ ?_ (fun _ => rfl)
  · intro j p q
    change _ ∧ (j ∈ _ → p.2 = q.2) ↔ _ ∧ (j ∈ _ → e p.2 = e q.2)
    simp
  intro p
  change _ = D.eval (A (e p.2)) p.1
  rw [he]; rfl

def cost := D.prices.choose
lemma cost_bundle (A : I → Term) : D.cost (bundle A) = D.charge A :=
  D.prices.choose_spec I A

lemma bundle_sum (A : I → Term) (B : K → Term) :
    bundle (Sum.elim A B) = bundle A + bundle B := by simp [bundle, Fintype.sum_sum_type]

def Le (A B : Bag) : Prop := ∃ C, ∀ K, D.cost (A + C + K) ≤ D.cost (B + C + K)

variable {D} {A B C E : Bag}

lemma Le.of_cost (h : ∀ K, D.cost (A + K) ≤ D.cost (B + K)) : D.Le A B :=
  ⟨0, by simpa⟩

lemma Le.refl (A) : D.Le A A := ⟨0, fun _ => le_rfl⟩

lemma Le.trans (h : D.Le A B) (k : D.Le B C) : D.Le A C := by
  obtain ⟨M, h⟩ := h
  obtain ⟨N, k⟩ := k
  refine ⟨M + N, fun K => ?_⟩
  have h' := h (N + K)
  have k' := k (M + K)
  simp only [add_comm, add_left_comm] at h' k' ⊢
  exact h'.trans k'

lemma Le.append (h : D.Le A B) (C : Bag) : D.Le (A + C) (B + C) := by
  obtain ⟨M, h⟩ := h
  refine ⟨M, fun K => ?_⟩
  simpa only [add_assoc, add_comm, add_left_comm] using h (C + K)

lemma Le.add (h : D.Le A B) (k : D.Le C E) : D.Le (A + C) (B + E) := by
  apply (h.append C).trans
  rw [add_comm, add_comm B E]; exact k.append _

lemma Le.cancel (h : D.Le (A + C) (B + C)) : D.Le A B := by
  obtain ⟨M, h⟩ := h
  exact ⟨C + M, by simpa only [add_assoc] using h⟩


variable (D)

lemma split (A B T : Term) (u v : ℝ)
    (hu : ∀ p, D.eval A p = D.eval T p + u)
    (hv : ∀ p, D.eval B p = D.eval T p + v)
    (hw : exp (u / D.J) + exp (v / D.J) = 1) (C : Bag) :
    D.cost ({A} + {B} + C) = D.cost ({T} + C) := by
  obtain ⟨I, _, F, rfl⟩ := bundle_onto C
  let G : Option I → Term := (Option.elim · T F)
  let H : Bool ⊕ I → Term := Sum.elim (fun i => if i then A else B) F
  have eg : bundle G = {T} + bundle F := by simp [bundle, Fintype.sum_option, G]
  have eh : bundle H = {A} + {B} + bundle F := by
    simp [bundle, Fintype.sum_sum_type, H]
  rw [← eg, ← eh, cost_bundle, cost_bundle]
  let U (b i : Bool) : ℚ := if b || !i then 1 else 0
  let t (b i : Bool) : ℝ := if b then (if i then u else v) else 0
  have hg (b) : D.p.score (D.tags Bool) (t b) (U b) = ↑(0 : ℝ) := by
    cases b
    · have h : U false = Pi.single false 1 := by ext i; cases i <;> simp [U]
      rw [h, D.p.sc_single]
      simp [t]
    rw [tags, D.p.ghz_score (by simp)]
    have he (i) : U true i = 1 := rfl
    simp only [he, Tariff.scalar_one, zero_add, width_pair, Tariff.cold_c, add_zero]
    rw [Fare.soft_real D.pos, Fintype.sum_bool]
    change ↑(D.J * log (exp (u / D.J) + exp (v / D.J))) = (↑(0 : ℝ) : WithBot ℝ)
    simp [hw]
  have h := D.p.sc_refine (D.sep_sites _) (D.scored G)
    (u := {D.a, D.b}) (by simp) (f := fun p => p.2.isNone)
    (fun _ ha _ _ r => congrArg Option.isNone (r.2 ha)) (fun _ => 1) U t (fun _ => 0) hg
  simp only [add_zero, one_mul] at h
  let e : Bool ⊕ I → Option I × Bool := Sum.elim (none, ·) (fun i => (some i, false))
  let j (p : X × (Bool ⊕ I)) := ((p.1, (e p.2).1), (e p.2).2)
  have he : Function.Injective e := by
    rintro (a | a) (b | b) <;> simp [e]
  refine Eq.trans ?_ h
  refine D.p.sc_embed j ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, i⟩ ⟨y, k⟩ h
    exact Prod.ext (congrArg (fun q => q.1.1) h) (he (congrArg (fun q => (q.1.2, q.2)) h))
  · intro a p q
    change (_ ∧ (a ∈ _ → p.2 = q.2)) ↔ (_ ∧ (a ∈ _ → (e p.2).1 = (e q.2).1)) ∧
      (a ∈ _ → (e p.2).2 = (e q.2).2)
    rw [and_assoc]
    exact and_congr_right' (by simp only [← forall_and, ← Prod.ext_iff, he.eq_iff])
  · rintro ⟨p, ((_ | _) | i)⟩ _ <;> simp [j, e, w, G, H, t, hu, hv]
  · rintro ⟨p, ((_ | _) | i)⟩ <;> rfl
  · rintro ⟨⟨p, (_ | i)⟩, b⟩ hb
    · exact ⟨(p, .inl b), rfl⟩
    cases b
    · exact ⟨(p, .inr i), rfl⟩
    simp [U] at hb

lemma repeated (A : Bag) (n : ℕ) (hn : 0 < n) :
    D.cost (n • A) = D.cost A + ↑(D.J * log n) := by
  obtain ⟨I, _, F, rfl⟩ := bundle_onto A
  let G (i : I × Fin n) := F i.1
  have h : bundle G = n • bundle F := by
    simp [bundle, G, Fintype.sum_prod_type, Finset.smul_sum]
  have hp : D.p.score (D.tags (Fin n)) (fun _ => 0) (fun _ => 1) =
      ↑(D.J * log n) := by
    let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rw [tags, D.p.ghz_score (by simp)]
    simp only [Tariff.scalar_one, zero_add, width_pair, Tariff.cold_c, add_zero]
    rw [Fare.soft_real D.pos]
    simp [J]
  have hs : (D.tags (Fin n)).Score (fun _ => 0) := .const _
  rw [← h, cost_bundle, cost_bundle, ← hp, charge, charge, ← D.p.sc_prod (D.scored F) hs]
  refine D.p.sc_iso (Equiv.prodAssoc ..).symm ?_ (fun _ => (add_zero _).symm)
    (fun _ => (one_mul _).symm)
  intro a p q
  change (_ ∧ (a ∈ _ → p.2 = q.2)) ↔ (_ ∧ (a ∈ _ → p.2.1 = q.2.1)) ∧
    (a ∈ _ → p.2.2 = q.2.2)
  simp only [and_assoc, ← forall_and, ← Prod.ext_iff]
  rfl

lemma cost_single (z : Term) :
    D.cost {z} = D.p.score D.V (D.eval z) (fun _ => 1) := by
  rw [← show bundle (fun _ : Unit => z) = {z} by simp [bundle], cost_bundle]
  exact D.p.sc_iso (.prodPUnit _) (fun _ _ _ => and_iff_left (fun _ => rfl))
    (fun _ => rfl) (fun _ => rfl)

private lemma component {A : I → Term} {B : K → Term} (i : I → K) (hi : Function.Injective i)
    (h : ∀ j, B (i j) = A j) :
    D.charge A = D.p.score (D.sites K) (D.w B)
      ({p | p.2 ∈ Set.range i}.indicator (fun _ => 1)) := by
  refine D.p.sc_embed (fun p => (p.1, i p.2)) (fun _ _ h => Prod.ext (congrArg (@Prod.fst X K) h)
    (hi (congrArg Prod.snd h))) ?_ ?_ ?_ ?_
  · intro j p q
    change (_ ∧ (j ∈ _ → p.2 = q.2)) ↔ (_ ∧ (j ∈ _ → i p.2 = i q.2))
    simp only [hi.eq_iff]; rfl
  · intro p _
    change _ = D.eval (B (i p.2)) p.1
    rw [h]; rfl
  · intro p
    exact (Set.indicator_of_mem (show (p.1, i p.2) ∈ {q : X × K | q.2 ∈ Set.range i}
      from ⟨_, rfl⟩) (fun _ => (1 : ℚ))).symm
  · rintro ⟨x, k⟩ h
    obtain ⟨j, rfl⟩ : k ∈ Set.range i := (Set.indicator_apply_ne_zero.mp h).1
    exact ⟨(x, j), rfl⟩

lemma cost_add_left (A B : Bag) : D.cost A ≤ D.cost (A + B) := by
  obtain ⟨I, _, F, rfl⟩ := bundle_onto A
  obtain ⟨K, _, G, rfl⟩ := bundle_onto B
  rw [← bundle_sum, cost_bundle, cost_bundle,
    D.component (A := F) (B := Sum.elim F G) .inl Sum.inl_injective (fun _ => rfl)]
  refine D.p.sc_box ?_ _ _
  rintro p hp
  obtain ⟨q, hq, r⟩ := hp D.a
  change p.2 ∈ Set.range (@Sum.inl I K)
  rw [show p.2 = q.2 from r.2 (by simp)]
  exact hq

open OAI.NumberTheory.ExtendedRiemannHypothesis
  (expBot expBot_add expBot_soft expBot_le_expBot scaleBot scaleBot_le_scaleBot
    scaleBot_add scaleBot_coe expBot_coe)

def mass (W : ℝ) (A : Bag) := expBot (scaleBot W⁻¹ (D.cost A))

structure Cover (W : ℝ) : Prop where
  pos : 0 < W
  has : ∃ u : Finset Site, D.a ∈ u ∧ D.b ∈ u ∧ D.V.supp ⊆ u ∧ width u = W

variable {D} {W : ℝ}

lemma Cover.add (h : D.Cover W) (A B : Bag) :
    D.mass W (A + B) ≤ D.mass W A + D.mass W B := by
  obtain ⟨I, _, F, rfl⟩ := bundle_onto A
  obtain ⟨K, _, G, rfl⟩ := bundle_onto B
  obtain ⟨u, ha, hb, hv, hw⟩ := h.has
  let L := Sum.elim F G
  let S := D.sites (I ⊕ K)
  let M := {p : X × (I ⊕ K) | p.2 ∈ Set.range (@Sum.inl I K)}
  let N := {p : X × (I ⊕ K) | p.2 ∈ Set.range (@Sum.inr I K)}
  let T (b : Bool) := (if b then M else N).indicator (fun _ => (1 : ℚ))
  have hs : S.supp ⊆ u := by
    refine (View.supp_prod ..).trans (Set.union_subset hv ?_)
    refine (View.supp_copies {D.a, D.b} id).trans ?_
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have e : ∑ b, T b = (fun _ => 1) := by
    rw [Fintype.sum_bool]
    ext ⟨x, (i | k)⟩ <;> simp [T, M, N, Set.indicator]
  have p := D.p.sc_fold (D.p.fold_sharp ⟨D.a, ha⟩) hs (D.scored L) T
  rw [e, Tariff.cold_c, add_zero, hw] at p
  unfold mass
  rw [← bundle_sum, cost_bundle, cost_bundle, cost_bundle]
  refine (expBot_le_expBot.mpr ((scaleBot_le_scaleBot (inv_pos.mpr h.pos)).mpr p)).trans_eq ?_
  rw [expBot_soft h.pos.ne', Fintype.sum_bool, D.component (B := L) .inl Sum.inl_injective
    (A := F) (fun _ => rfl), D.component (B := L) .inr Sum.inr_injective (A := G) (fun _ => rfl)]
  rfl

/-- Recycling a fixed auxiliary summand has vanishing cost per copy. -/
lemma Le.mass (h : D.Le A B) (cv : D.Cover W) : D.mass W A ≤ D.mass W B := by
  obtain ⟨C, h⟩ := h
  have rep (n : ℕ) (K : Bag) : D.cost (n • A + C + K) ≤ D.cost (n • B + C + K) := by
    induction n generalizing K with
    | zero => simp
    | succ n ih =>
      have h₁ := h (n • A + K)
      have h₂ := ih (B + K)
      simp only [succ_nsmul, add_assoc, add_comm, add_left_comm] at h₁ h₂ ⊢
      exact h₁.trans h₂
  let f (n : ℕ) := exp (W⁻¹ * (D.J * log n))
  have hf : Tendsto f atTop atTop :=
    tendsto_exp_atTop.comp
      ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop D.pos
        |>.const_mul_atTop (inv_pos.mpr cv.pos))
  have lt := (tendsto_const_nhds (x := D.mass W B)).add
    ((tendsto_const_nhds (x := D.mass W C)).div_atTop hf)
  rw [add_zero] at lt
  refine ge_of_tendsto lt ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have q := (D.cost_add_left (n • A) C).trans (by simpa using rep n 0 :
    D.cost (n • A + C) ≤ D.cost (n • B + C))
  have r : D.mass W (n • A) ≤ D.mass W (n • B) + D.mass W C :=
    (expBot_le_expBot.mpr ((scaleBot_le_scaleBot (inv_pos.mpr cv.pos)).mpr q)).trans
      (cv.add _ _)
  have he (T : Bag) : D.mass W (n • T) = D.mass W T * f n := by
    rw [Test.mass, repeated _ T n hn, scaleBot_add, expBot_add, scaleBot_coe, expBot_coe]
    rfl
  rw [he, he] at r
  change _ ≤ D.mass W B + D.mass W C / f n
  rwa [← mul_le_mul_iff_left₀ (show 0 < f n from exp_pos _), add_mul,
    div_mul_cancel₀ _ (show f n ≠ 0 from (exp_pos _).ne')]

end Test
end OAI.NumberTheory.BSD.RADCOM.Sep.Selector
