/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.RankCircuits.EC.Hasse
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import OAI.NumberTheory.RankCircuits.XL.Reef.Transport
public import OAI.NumberTheory.RankCircuits.XL.North.Prime
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Card

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {q : Nat.Primes} (D : WeierstrassCurve (ZMod q.val)) (K : Type*) [Field K] [CharP K q.val]

def echo : ℤ := (q.val : ℤ) + 1 - Nat.card (Pt D)

abbrev surf (q : Nat.Primes) (K : Type*) [Field K] [CharP K q.val] : ZMod q.val →+* K :=
  ZMod.castHom dvd_rfl _

abbrev island := D.map (surf q K)

lemma pow_fixed_iff (x : K) : x^q.val = x ↔ x ∈ Set.range (surf q K) := by
  constructor
  · exact fun h => (bot_le : ⊥ ≤ (surf q K).fieldRange)
      ((Subfield.mem_bot_iff_pow_eq_self _ _).mpr h)
  · rintro ⟨a,rfl⟩; rw [← map_pow, ZMod.pow_card]

namespace Island

lemma frob_ok : (island D K).map (frobenius K q.val) = island D K := by
  rw [island,D.map_map]
  exact congrArg D.map (Subsingleton.elim ..)

/-- Arithmetic Frobenius. -/
def fr : Pt (island D K) →+ Pt (island D K) := Pt.map _ (frob_ok D K)

def plus : Set (Pt (island D K)) := {P | fr D K P = P}
def minus : Set (Pt (island D K)) := {P | fr D K P = -P}

variable {D K}

lemma x_fr (P : Pt (island D K)) : (fr D K P).x = P.x ^ q.val := Pt.x_map ..
lemma y_fr (P : Pt (island D K)) : (fr D K P).y = P.y ^ q.val := Pt.y_map ..
@[simp] lemma fr_eq_zero (P : Pt (island D K)) : fr D K P = 0 ↔ P = 0 := Pt.map_eq_zero ..

variable (D K)

lemma plus_range :
    plus D K = Set.range (Pt.map (surf q K) (rfl : D.map _ = _)) := by
  ext P
  constructor
  · intro (h : fr D K P = P)
    exact Pt.exists_map _ _ ((pow_fixed_iff K _).mp (by rw [← x_fr,h]))
      ((pow_fixed_iff K _).mp (by rw [← y_fr,h]))
  · rintro ⟨P,rfl⟩
    show fr D K _ = _
    apply Pt.ext
    · exact fr_eq_zero _
    · rw [x_fr, Pt.x_map, ← map_pow, ZMod.pow_card]
    · rw [y_fr, Pt.y_map, ← map_pow, ZMod.pow_card]

lemma card_plus : (plus D K).ncard = Nat.card (Pt D) := by
  rw [plus_range]
  exact Set.ncard_range_of_injective (Pt.map_injective ..)

lemma plus_finite : (plus D K).Finite := by rw [plus_range]; exact Set.finite_range _

end Island

open Polynomial in
lemma exists_x {k : Type*} [Field k] [IsAlgClosed k] (E : WeierstrassCurve k)
    [E.IsElliptic] (x : k) : ∃ P : Pt E, P ≠ 0 ∧ P.x = x := by
  let a := E.a₁*x+E.a₃
  let b := -(x^3 + E.a₂*x^2 + E.a₄*x + E.a₆)
  let p : Polynomial k := C 1*X^2 + C a*X + C b
  have hd : p.degree = 2 := degree_quadratic one_ne_zero
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p (by rw [hd]; norm_num)
  refine ⟨Pt.mk E x y ?_, Pt.mk_ne _ _ _ _, rfl⟩
  have : y^2 + (E.a₁*x+E.a₃)*y + -(x^3 + E.a₂*x^2 + E.a₄*x + E.a₆) = 0 := by
    simpa [IsRoot,p,a,b] using hy
  linear_combination this

namespace Island
open Set

open scoped Pointwise

variable [D.IsElliptic] [IsAlgClosed K]

-- Choose one point over each rational x-coordinate and include infinity.
-- The two Frobenius sets have the same union and intersection as S and -S.
private lemma sign_representatives :
    ∃ S : Set (Pt (island D K)), S.Finite ∧ S.ncard = q.val + 1 ∧
      plus D K ∪ minus D K = S ∪ -S ∧ plus D K ∩ minus D K = S ∩ -S := by
  choose f hn hx using fun a => exists_x (island D K) (surf q K a)
  have index {a b} (h : (f a).x = (f b).x) : a = b := by
    rw [hx, hx] at h
    exact (surf q K).injective h
  have inj : Function.Injective f := fun _ _ h => index (congrArg Pt.x h)
  let S := insert 0 (range f)
  have hzero : 0 ∉ range f := by
    rintro ⟨a, ha⟩
    exact hn a ha
  have size : S.ncard = q.val + 1 := by
    rw [ncard_insert_of_notMem hzero (finite_range f), ncard_range_of_injective inj,
      Nat.card_eq_fintype_card, ZMod.card]
  have cover : plus D K ∪ minus D K = S ∪ -S := by
    ext P
    change fr D K P = P ∨ fr D K P = -P ↔ P ∈ S ∨ -P ∈ S
    by_cases hp : P = 0
    · simp [hp, S]
    rw [← Pt.x_eq_iff ((fr_eq_zero _).not.mpr hp) hp, x_fr, pow_fixed_iff]
    simp only [S, mem_insert_iff, hp, neg_eq_zero, false_or, mem_range]
    rw [← exists_or]
    refine exists_congr fun a => ?_
    rw [← hx, Pt.x_eq_iff (hn a) hp]
  refine ⟨S, (finite_range f).insert 0, size, cover, ?_⟩
  -- The overlap on either side consists of the points equal to their negatives.
  ext P
  have h := Set.ext_iff.mp cover P
  change fr D K P = P ∨ fr D K P = -P ↔ P ∈ S ∨ -P ∈ S at h
  change fr D K P = P ∧ fr D K P = -P ↔ P ∈ S ∧ -P ∈ S
  by_cases he : P = -P
  · simpa only [← he, or_self, and_self] using h
  have hp : P ≠ 0 := fun e => he (by simp [e])
  constructor
  · exact fun ⟨h₁, h₂⟩ => (he (h₁.symm.trans h₂)).elim
  · simp only [S, mem_insert_iff, hp, neg_eq_zero, false_or, mem_range]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hab : a = b := index (by rw [ha, hb, Pt.x_neg])
    subst b
    exact (he (ha.symm.trans hb)).elim

lemma minus_finite : (minus D K).Finite := by
  obtain ⟨S, hs, _, cover, _⟩ := sign_representatives D K
  apply (hs.union hs.neg).subset
  rw [← cover]
  exact subset_union_right

lemma card_total : (plus D K).ncard + (minus D K).ncard = (q.val + 1) * 2 := by
  obtain ⟨S, hs, size, cover, overlap⟩ := sign_representatives D K
  rw [← ncard_union_add_ncard_inter _ _ (plus_finite D K) (minus_finite D K),
    cover, overlap, ncard_union_add_ncard_inter _ _ hs hs.neg, ncard_neg, size, mul_two]

lemma card_minus : ((minus D K).ncard : ℤ) = (q.val : ℤ) + 1 + echo D := by
  have h := card_total D K
  rw [card_plus] at h
  unfold echo
  omega

end Island

private lemma echo_hasse_short [D.IsElliptic] [D.IsShortNF] (hq : 5 ≤ q.val) :
    (echo D)^2 ≤ 4 * (q.val : ℤ) := by
  let a : ℤ := D.a₄.cast
  let b : ℤ := D.a₆.cast
  have ha : (a : ZMod q.val) = D.a₄ := ZMod.intCast_zmod_cast _
  have hb : (b : ZMod q.val) = D.a₆ := ZMod.intCast_zmod_cast _
  have e : (EC.shortCurve a b).map (Int.castRingHom (ZMod q.val)) = D := by
    ext <;> simp [EC.shortCurve,ha,hb]
  have hp : ¬(q.val : ℤ) ∣ 4*a^3+27*b^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha,hb]
    intro h
    exact D.isUnit_Δ.ne_zero (by rw [D.Δ_of_isShortNF, h, mul_zero])
  have hne : 4*a^3+27*b^2 ≠ 0 := fun h => hp (by rw [h]; exact dvd_zero _)
  obtain ⟨_,f⟩ := EC.exists_fits hne
  have hg : f.model.Good q := ⟨hq,hp⟩
  rw [← e]
  exact hg.hasse

theorem echo_hasse [D.IsElliptic] : (echo D) ^ 2 ≤ 4 * (q.val : ℤ) := by
  by_cases hq : 5 ≤ q.val
  · have hn (n : ℕ) (h : 0 < n) (h' : n < q.val) : (n : ZMod q.val) ≠ 0 := fun he =>
      h'.not_ge (Nat.le_of_dvd h ((CharP.cast_eq_zero_iff _ q.val n).mp he))
    let : Invertible (2 : ZMod q.val) :=
      invertibleOfNonzero (by exact_mod_cast hn 2 (by decide) (by omega))
    let : Invertible (3 : ZMod q.val) :=
      invertibleOfNonzero (by exact_mod_cast hn 3 (by decide) (by omega))
    obtain ⟨c, hc⟩ := D.exists_variableChange_isShortNF
    unfold echo
    rw [Nat.card_congr (Pt.change c rfl).toEquiv]
    exact echo_hasse_short _ hq

  let L := AlgebraicClosure (ZMod q.val)
  have hm := Island.card_minus D L
  have hpos : 0 < (Island.minus D L).ncard :=
    (Set.ncard_pos (Island.minus_finite D L)).mpr ⟨0, by show Island.fr D L 0 = -0; simp⟩
  have hp : 0 < Nat.card (Pt D) := Nat.card_pos
  have hup : echo D ≤ (q.val : ℤ) := by unfold echo; omega
  nlinarith

end OAI.NumberTheory.RankCircuits.XL.Reef
