/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Chain
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Below
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Dense

/-!
# Exhausting lower semicontinuous profiles by bumps

This reusable ingredient is independent of pricing, formulated
for any layerable test class.
-/

public section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Profile
variable {G : QGroup}


/-- Witnesses increasing pointwise convergence through lsc profiles compactly below.
Hypothesis `P.Lsc` is automatic from these fields but is usually assumed in applications. -/
structure Exhausts (s : ℕ → Profile G) (P : Profile G) : Prop where
  lsc (n : ℕ) : (s n).Lsc
  below (n : ℕ) : s n ≪ₚ P
  mono : Monotone s
  pointwise (z) : Tendsto (fun n => s n z) atTop (𝓝 (P z))

variable {P Q : Profile G}

lemma Exhausts.tendsto {s : ℕ → Profile G} (h : Exhausts s P) : Tendsto s atTop (𝓝 P) :=
  tendsto_of_dominated P P (fun n => (h.below n).le) h.pointwise

namespace Layerable
variable {test : Profile G → Prop}

lemma zero (ht : Layerable test) : test 0 := by
  obtain ⟨u, v, hu, hv, h₁, h₂, hd⟩ :=
    t2_separation (Z.isometry_tau (G := G) |>.injective.ne (zero_ne_one (α := ℝ)))
  obtain ⟨A, hA, -, hAu, -, -⟩ := ht.bump _ (hu.mem_nhds h₁) one_pos one_pos
  obtain ⟨B, hB, -, hBv, -, -⟩ := ht.bump _ (hv.mem_nhds h₂) one_pos one_pos
  have hd' : Disjoint A B := by
    rw [disjoint_iff_support_disjoint]
    exact hd.mono hAu hBv
  rw [show 0 = A ⊓ B from hd'.eq_bot.symm]
  exact ht.inf hA hB

lemma bump_below (ht : Layerable test) (hl : P.Lsc) {x : Z G} {t : ℝ}
    (hx : t < P x) (hx₀ : 0 ≤ t) :
    ∃ Q, test Q ∧ Q.Lsc ∧ Q ≪ₚ P ∧ t < Q x := by
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hx
  obtain ⟨U, hU, hU', hU''⟩ := exists_mem_nhds_isClosed_subset (hl x b hb₂)
  obtain ⟨a, ha₁, ha₂⟩ := exists_between hb₁
  obtain ⟨Q, hQ, hlQ, hsub, hht, hx⟩ :=
    ht.bump x hU (hx₀.trans_lt ha₁) (sub_pos.mpr ha₂)
  refine ⟨Q, hQ, hlQ, ?_, ha₁.trans hx⟩
  rw [add_sub_cancel] at hht
  have hi : Q.hypo ⊆ U ×ˢ Iic b := by
    intro p hp
    exact ⟨hsub (Q.mem_support.mpr (hp.1.trans_lt hp.2)),
      hp.2.le.trans ((Q.le_height _).trans hht)⟩
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := closure_minimal hi (hU'.prod isClosed_Iic) hp
  exact ⟨nonneg_of_mem_closure_hypo hp, lt_of_le_of_lt hp₂ (hU'' hp₁)⟩

lemma exhaust (ht : Layerable test) (hl : P.Lsc) :
    ∃ s, Exhausts s P ∧ ∀ n, test (s n) := by
  let T := {Q // test Q ∧ Q.Lsc ∧ Q ≪ₚ P}
  haveI : Nonempty T := ⟨⟨0, ht.zero, lsc_zero, zero_compactlyBelow _⟩⟩
  letI : SemilatticeSup T := Subtype.semilatticeSup fun _ _ h g =>
    ⟨ht.sup h.1 g.1, h.2.1.sup g.2.1, h.2.2.sup_left g.2.2⟩

  -- A countable family covers the same strict hypograph. Take its successive finite joins in T.
  let U (Q : T) := {p : Z G × ℝ | p.2 < Q.val p.1}
  obtain ⟨f, hcover⟩ := eq_open_union_nat U fun Q => Q.property.2.1.isOpen_under
  let s := partialSups f
  refine ⟨fun n => (s n).val, {
    lsc := fun n => (s n).property.2.1
    below := fun n => (s n).property.2.2
    mono := fun _ _ hij => s.monotone hij
    pointwise := ?_
  }, fun n => (s n).property.1⟩
  intro z
  refine tendsto_order.mpr ⟨fun t hx => ?_, fun _ hx => .of_forall
    fun n => ((s n).property.2.2.le z).trans_lt hx⟩
  rcases lt_or_ge t 0 with h | h
  · exact .of_forall fun n => h.trans_le ((s n).val.nonneg z)
  obtain ⟨Q, hQ₁, hQ₂, hQ₃, hQ⟩ := ht.bump_below hl hx h
  have hi : (z, t) ∈ ⋃ i, U (f i) := by
    rw [hcover]
    exact mem_iUnion.mpr ⟨⟨Q, hQ₁, hQ₂, hQ₃⟩, hQ⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hi
  filter_upwards [eventually_ge_atTop i] with n hn
  have hle : (f i).val ≤ (s n).val := le_partialSups_of_le f hn
  exact lt_of_lt_of_le hi (hle z)

lemma dense (ht : Layerable test) : Dense {P | test P ∧ P.Lsc} := by
  intro P
  have hi : {Q : Profile G | Continuous Q} ⊆ closure {Q | test Q ∧ Q.Lsc} := by
    rintro Q (hQ : Continuous Q)
    obtain ⟨s, he, hs⟩ := ht.exhaust hQ.lowerSemicontinuous
    exact mem_closure_of_tendsto he.tendsto (.of_forall fun n => ⟨hs n, he.lsc n⟩)
  exact closure_minimal hi isClosed_closure (dense_continuous P)

end Layerable

lemma Lsc.exhaust (h : P.Lsc) : ∃ s, Exhausts s P :=
  (layerable_lsc.exhaust h).imp (fun _ => And.left)

end OAI.NumberTheory.BSD.RADCOM.Profile
