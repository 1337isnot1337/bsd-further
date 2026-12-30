/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.First

/-! # Revaluation by catalytic fixed point -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Obj Set


open Layout Filter

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]


/-! ## Orbit closure -/

/-- Catalytic orbit. -/
def orbit (E : Env X) [E.Laws] : Set (Value E) :=
  {v | ∃ A L, ∃ P : Obj E A L, v = spin P (firstVal E)}

/-- Membership in the orbit closure. -/
def Reach (v : Value E) := v ∈ closure (orbit E)

lemma reach_spin_first (P : Obj E A L) : Reach (spin P (firstVal E)) :=
  subset_closure (s := orbit E) ⟨_, _, P, rfl⟩

lemma reach_first (E : Env X) [E.Laws] : Reach (firstVal E) := by
  rw [← (regular_first E).spin_atom (Env.Laws.gen_o (Rows.unit ι) .empty)]
  exact reach_spin_first _

/-- Two-direction cost at a threshold. -/
def fee (v : Value E) (P Q : Obj E A L) (t : ℝ) := δ v P (Q.lift (-t)) + δ v Q (P.lift (-t))

namespace Reach

variable {v : Value E}

lemma elim_closed (h : Reach v) {R : Value E → Prop} (hc : IsClosed {w | R w})
    (k : ∀ ⦃A L⦄ (P : Obj E A L), R (spin P (firstVal E))) :
    R v :=
  (closure_minimal (s := orbit E)
    (by rintro _ ⟨_,_,P,rfl⟩; exact k P) hc) h

lemma spin_reach (h : Reach v) (P : Obj E A L) : Reach (spin P v) := by
  refine h.elim_closed (R := fun w => Reach (spin P w))
    (isClosed_closure.preimage (continuous_spin P)) ?_
  intro _ _ Q
  rw [(regular_first E).spin_spin]
  exact reach_spin_first _

lemma regular (h : Reach v) : Regular v :=
  h.elim_closed closed_regular fun _ _ P => (regular_first E).regular_spin P

/-- A projected atom fixes the first valuation. It suffices to test on projected atoms. -/
lemma spin_first_spot {P : Obj E A L} (s : Spot P) :
    spin P (firstVal E) = firstVal E := by
  apply ((regular_first E).regular_spin P).unique (regular_first E)
  intro B M Q t
  rw [spin_apply, first_ten s t, add_sub_cancel_left]

lemma spot_le (h : Reach v) {Q : Obj E B M} (t : Spot Q) :
    v Q ≤ firstVal E Q := by
  refine h.elim_closed (R := fun w => w Q ≤ firstVal E Q)
    (isClosed_le (continuous_value Q) continuous_const) ?_
  intro A L P
  have k := (regular_first E).spin_sub_le P t
  rwa [spin_first_spot t, sub_self, sub_nonpos] at k

lemma δ_atom (h : Reach v) {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    δ v (atom hx) (atom hy) ≤ δ (firstVal E) (atom hx) (atom hy) := by
  rw [δ, δ, h.regular.atom_eq, first_atom]
  exact sub_le_sub (h.spot_le (spot_sup ..)) le_rfl

/-! ## Uniform control by one generator -/

variable (h : Reach v) {p : Mat S A} {i : Mat B S}
include h

lemma fee_proj (g : Proj p) (P Q : Obj E S L) (t) :
    mass A * fee v (proj g P) (proj g Q) t ≤ mass S * fee v P Q t := by
  rw [fee, fee, mul_add, mul_add, ← proj_lift, ← proj_lift]
  exact add_le_add (h.regular.δ_proj ..) (h.regular.δ_proj ..)

lemma fee_ker (g : Grade p i) (P Q : Obj E S L) (t) :
    mass B * fee v (Obj.ker g P) (Obj.ker g Q) t ≤ mass S * fee v P Q t := by
  rw [fee, fee, mul_add, mul_add, ← ker_lift, ← ker_lift]
  exact add_le_add (h.regular.δ_ker ..) (h.regular.δ_ker ..)

lemma fee_atom_le {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) (t) :
    fee v (atom hx) (atom hy) t ≤ fee (firstVal E) (atom hx) (atom hy) t := by
  rw [fee, fee, lift_atom, lift_atom]
  exact add_le_add (h.δ_atom ..) (h.δ_atom ..)

end Reach

/-- One generator bounds the mass-weighted fee to zero at every real threshold
for all reachable valuations. -/
lemma reach_fee_bound (P : Obj E A L) :
    ∃ S, ∃ x : X S L, ∃ hx : E.Gen x, ∀ ⦃v : Value E⦄, Reach v → ∀ t,
      mass A * fee v P 0 t ≤ mass S * fee (firstVal E) (atom hx) 0 t := by
  obtain ⟨C, b, Y, s, rfl⟩ := P.restrict
  obtain ⟨S, p, g, x, hx, rfl⟩ := s
  refine ⟨S, x, hx, fun v h t => ?_⟩
  have kernel := h.fee_ker (.std b) (proj g (atom hx)) 0 t
  have projection := h.fee_proj g (atom hx) 0 t
  rw [ker_zero] at kernel
  rw [proj_zero] at projection
  exact (kernel.trans projection).trans
    (mul_le_mul_of_nonneg_left (h.fee_atom_le hx (Env.Laws.gen_o S L) t) (mass_pos S).le)

lemma reach_bound_δ (P : Obj E A L) :
    ∃ K : ℝ, ∀ ⦃v : Value E⦄, Reach v →
      mass A * δ v 0 P ≤ K ∧ mass A * δ v P 0 ≤ K := by
  obtain ⟨S, x, hx, bound⟩ := reach_fee_bound P
  refine ⟨mass S * fee (firstVal E) (atom hx) 0 0, fun v h => ?_⟩
  -- At threshold zero the fee dominates both directed gaps.
  have k := bound h 0
  rw [fee, neg_zero, lift_zero, lift_zero, mul_add] at k
  have nonneg (Q R : Obj E A L) := mul_nonneg (mass_pos A).le (h.regular.δ_nonneg Q R)
  exact ⟨(le_add_of_nonneg_left (nonneg P 0)).trans k,
    (le_add_of_nonneg_right (nonneg 0 P)).trans k⟩

lemma reach_bounded (P : Obj E A L) :
    ∃ K : ℝ, ∀ ⦃v : Value E⦄, Reach v → v P ∈ Icc (-K) K := by
  obtain ⟨K,hK⟩ := reach_bound_δ P
  refine ⟨K / mass A, fun v h => ?_⟩
  have r := h.regular
  constructor
  · rw [neg_le, ← zero_sub, ← r.zero A L]
    exact (r.le_δ ..).trans ((le_div_iff₀' (mass_pos A)).mpr (hK h).2)
  · rw [← sub_zero (v P), ← r.zero A L]
    exact (r.le_δ ..).trans ((le_div_iff₀' (mass_pos A)).mpr (hK h).1)

lemma reach_compact (E : Env X) [E.Laws] : IsCompact (closure (orbit E)) := by
  let K {A L} (P : Obj E A L) := (reach_bounded P).choose
  have h : IsCompact {v : Value E | ∀ A L (P : Obj E A L), v P ∈ Icc (-K P) (K P)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_Icc
  exact h.of_isClosed_subset isClosed_closure fun _ hv _ _ P =>
    (reach_bounded P).choose_spec hv

/-! ## Fixed valuation -/

def Fixed (v : Value E) : Prop :=
  ∀ ⦃A L⦄ (P : Obj E A L), spin P v = v

lemma fixed_exists (E : Env X) [E.Laws] : ∃ v : Value E, Reach v ∧ Fixed v := by
  classical
  -- The condition that every spin preserves one spot is itself spin-invariant.
  let I := Σ A : Rows ι, Σ L : Layout τ, {Q : Obj E A L // Spot Q}
  let H (i : I) : Set (Value E) :=
    {v | ∀ A L (P : Obj E A L), spin P v i.2.2.val = v i.2.2.val}
  have hc (i) : IsClosed (H i) := by
    simp only [H, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun P =>
      isClosed_eq ((continuous_value _).comp (continuous_spin P)) (continuous_value _)
  have finite (s : Finset I) : (closure (orbit E) ∩ ⋂ i ∈ s, H i).Nonempty := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, reach_first E, mem_iInter₂.mpr fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert i s _ ih =>
      -- Minimize the new spot on the compact set satisfying the previous ones.
      have hk := (reach_compact E).inter_right
        (isClosed_biInter (s := (s : Set I)) (f := H) fun j _ => hc j)
      obtain ⟨v, ⟨hv, hs⟩, m⟩ := hk.exists_isMinOn ih (continuous_value i.2.2.val).continuousOn
      have r := (show Reach v from hv).regular
      have lower {A L} (P : Obj E A L) : v i.2.2.val ≤ spin P v i.2.2.val := by
        apply isMinOn_iff.mp m (spin P v)
        refine ⟨Reach.spin_reach hv P, mem_iInter₂.mpr ?_⟩
        intro j hj B M Q
        have e : ∀ A L (R : Obj E A L), spin R v j.2.2.val = v j.2.2.val := mem_iInter₂.mp hs j hj
        rw [r.spin_spin, e _ _ (ten P Q), e _ _ P]
      refine ⟨v, hv, mem_iInter₂.mpr ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with he | h
      · subst j
        -- At a minimum, swapping the spot to the left can only increase v.
        -- Comparable regular valuations agree, so both orders give the minimum.
        have bound := fun {A L} (P : Obj E A L) => r.spin_sub_le P i.2.2.property
        have fixed : v = spin i.2.2.val v := by
          apply r.eq_of_le (r.regular_spin _)
          intro A L P
          exact sub_nonneg.mp ((sub_nonneg.mpr (lower P)).trans (bound P))
        intro A L P
        have k := bound P
        rw [← fixed, sub_self, sub_nonpos] at k
        exact k.antisymm (lower P)
      · exact mem_iInter₂.mp hs j h
  obtain ⟨v, hv, h⟩ := (reach_compact E).inter_iInter_nonempty H hc finite
  have r := (show Reach v from hv).regular
  refine ⟨v, hv, fun _ _ P => (r.regular_spin P).unique r ?_⟩
  exact fun A L Q s => mem_iInter.mp h ⟨A,L,Q,s⟩ _ _ P

def finalVal (E : Env X) [E.Laws] : Value E := (fixed_exists E).choose

lemma reach_final (E : Env X) [E.Laws] : Reach (finalVal E) :=
  (fixed_exists E).choose_spec.1

lemma fixed_final (E : Env X) [E.Laws] : Fixed (finalVal E) :=
  (fixed_exists E).choose_spec.2

lemma regular_final (E : Env X) [E.Laws] : Regular (finalVal E) :=
  (reach_final E).regular

lemma final_ten (P : Obj E A L) (Q : Obj E B M) :
    finalVal E (ten P Q) = finalVal E P + finalVal E Q :=
  sub_eq_iff_eq_add'.mp (congrArg (fun v : Value E => v Q) (fixed_final E P))

end OAI.NumberTheory.BSD.RADCOM.PP
