/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Almanac
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Sigma
import Mathlib.Topology.Ultrafilter

/-!
# Extraction from sublinear rates by increments

Given one target, extract simultaneously a context ultrafilter
preserving that target and affording additive rates.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Obj)
open Filter Topology
open scoped Classical

namespace Extract

variable {M : Type*} [CommMonoid M]

def Thick (P : M → Prop) : Prop := ∀ s : Finset M, ∃ c, ∀ z ∈ s, P (c * z)

structure Rate (M : Type*) [CommMonoid M] where
  f : M → ℝ
  mul (x y) : f (x * y) ≤ f x + f y
  mono (x y) : f y ≤ f (x * y)
  sq (x) : f (x ^ 2) = 2 * f x

variable (r : Rate M)

lemma power (x : M) (n : ℕ) : r.f (x^(2^n)) = (2^n : ℕ) * r.f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, r.sq, ih, Nat.cast_mul, Nat.cast_ofNat]
    ring

def inc (r : Rate M) (c x : M) := r.f (c * x) - r.f c

lemma inc_le (c x : M) : inc r c x ≤ r.f x := sub_le_iff_le_add'.mpr (r.mul ..)

lemma contact (x z : M) :
    Tendsto (fun n : ℕ => inc r (x^n*z) x) atTop (𝓝 (r.f x)) := by
  let g (n : ℕ) := r.f (z*x^n) - n * r.f x
  have hm : Antitone g := by
    refine antitone_nat_of_succ_le fun n => ?_
    simp only [g, pow_succ, ← mul_assoc, Nat.cast_add, Nat.cast_one]
    linarith only [r.mul (z*x^n) x]
  have hb : BddBelow (Set.range g) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    refine (hm (Nat.lt_two_pow_self (n := n)).le).trans' ?_
    exact sub_nonneg.mpr ((power r x n).ge.trans (r.mono ..))
  have h := tendsto_atTop_ciInf hm hb
  have h' := ((h.comp (tendsto_add_atTop_nat 1)).sub h).add_const (r.f x)
  rw [sub_self, zero_add] at h'
  refine h'.congr fun n => ?_
  simp only [Function.comp_apply, g, pow_succ, ← mul_assoc, Nat.cast_add, Nat.cast_one,
    inc, mul_comm (x^n) z]
  ring

def D (r : Rate M) (c x y : M) := inc r c (x * x) + inc r c (y * y) - 2 * inc r c (x * y)

lemma nn (c x y : M) : 0 ≤ D r c x y := by
  have h := r.mul (c*(x*x)) (c*(y*y))
  rw [show _ * _ = (c*(x*y))^2 by rw [sq]; ac_rfl, r.sq] at h
  unfold D inc
  linarith only [h]

def path (x y : M) (n i : ℕ) := x ^ i * y ^ (n - (i + 1))

lemma path_sum (x y c z : M) (n : ℕ) :
    ∑ i ∈ Finset.range n, D r (c * path x y n i * z) x y ≤ r.f x + r.f y := by
  let g (i : ℕ) := c * x^i * y^(n-i) * z
  let w (i : ℕ) := r.f (g i * x) - r.f (g i * y)
  have le (u x y : M) : r.f (u*x) - r.f (u*y) ≤ r.f x := by
    rw [mul_comm u y]
    exact (sub_le_sub le_rfl (r.mono ..)).trans (inc_le r u x)
  have wn : w n - w 0 ≤ r.f x + r.f y :=
    (sub_eq_add_neg ..).trans_le (add_le_add (le ..)
      ((neg_sub ..).trans_le (le ..)))
  rw [← Finset.sum_range_sub] at wn
  refine le_of_eq_of_le (Finset.sum_congr rfl (fun i hi => ?_)) wn
  have := Finset.mem_range.mp hi
  have s : g (i+1) = c * path x y n i * z * x := by
    unfold g path
    rw [pow_succ]
    ac_rfl
  have t : g i = c * path x y n i * z * y := by
    unfold g path
    rw [show n-i = (n-(i+1))+1 by omega, pow_succ]
    ac_rfl
  unfold D inc w
  rw [s,t, mul_assoc _ x y, mul_assoc _ y x, mul_assoc _ x x, mul_assoc _ y y, mul_comm y x]
  ring

lemma thicken (x y : M) {P : M → Prop} (h : Thick P) {ε : ℝ} (hε : 0 < ε) :
    Thick fun c => P c ∧ D r c x y < ε := by
  intro s
  obtain ⟨n,hn⟩ := exists_nat_gt ((∑ _ ∈ s, (r.f x + r.f y)) / ε)
  obtain ⟨c,hc⟩ := h (((Finset.range n) ×ˢ s).image (fun i => path x y n i.1 * i.2))
  have e : ∑ i ∈ Finset.range n, ∑ z ∈ s, D r (c * path x y n i * z) x y <
      ∑ _ ∈ Finset.range n, ε := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact lt_of_le_of_lt (Finset.sum_le_sum (fun _ _ => path_sum ..)) ((div_lt_iff₀ hε).mp hn)
  obtain ⟨i,hi,g⟩ := Finset.exists_lt_of_sum_lt e
  refine ⟨_, fun z hz => ⟨?_, (Finset.single_le_sum (fun _ _ => nn ..) hz).trans_lt g⟩⟩
  rw [mul_assoc]
  exact hc _ (Finset.mem_image.mpr ⟨(i,z),Finset.mem_product.mpr ⟨hi,hz⟩,rfl⟩)

/-- Events that preserve thickness under intersection form a filter. -/
def preserving (M : Type*) [CommMonoid M] : Filter M where
  sets := {s | ∀ P, Thick P → Thick (fun c => P c ∧ c ∈ s)}
  univ_sets := by
    intro P h
    simpa using h
  sets_of_superset hs h := by
    intro P hP t
    obtain ⟨c, hc⟩ := hs P hP t
    exact ⟨c, fun z hz => ⟨(hc z hz).1, h (hc z hz).2⟩⟩
  inter_sets hs ht := by
    intro P hP
    simpa only [Set.mem_inter_iff, and_assoc] using ht _ (hs P hP)

/-- Each pair has vanishing second difference along the same filter. -/
lemma tendsto_D (x y : M) : Tendsto (fun c => D r c x y) (preserving M) (𝓝 0) := by
  apply tendsto_order.mpr
  exact ⟨fun _ ha => .of_forall fun c => ha.trans_le (nn ..),
    fun _ hε _ hP => thicken r x y hP hε⟩

lemma go (x : M) :
    ∃ (u : Ultrafilter M) (p : M → ℝ),
      (∀ y, Tendsto (fun c => inc r c y) u (𝓝 (p y))) ∧
      (∀ y z, p (y*z) = p y + p z) ∧ p x = r.f x := by
  -- Every neighborhood of the target is attained on a thick set.
  have cluster : MapClusterPt (r.f x) (preserving M) (fun c => inc r c x) := by
    apply mapClusterPt_iff_frequently.mpr
    intro V hV
    rw [frequently_iff_forall_eventually_exists_and]
    intro P hP
    have thick : Thick (fun c => inc r c x ∈ V) := by
      intro s
      have h : ∀ᶠ n : ℕ in atTop, ∀ z ∈ s, inc r (x ^ n * z) x ∈ V :=
        (eventually_all_finset s).mpr fun z _ => (contact r x z).eventually hV
      obtain ⟨n, hn⟩ := h.exists
      exact ⟨x ^ n, hn⟩
    obtain ⟨c, hc⟩ := hP _ thick {1}
    exact ⟨c * 1, hc 1 (by simp)⟩
  obtain ⟨u, hu, hx⟩ := mapClusterPt_iff_ultrafilter.mp cluster
  let p (y : M) := limUnder u.toFilter (fun c => inc r c y)
  have hp (y) : Tendsto (fun c => inc r c y) u (𝓝 (p y)) := by
    refine lim_abs u (C := r.f y) (.of_forall fun c => ?_)
    have hc : 0 ≤ inc r c y := sub_nonneg.mpr (by rw [mul_comm]; exact r.mono ..)
    rw [abs_of_nonneg hc]
    exact inc_le ..
  refine ⟨u, p, hp, ?_, tendsto_nhds_unique (hp x) hx⟩
  have one : p 1 = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hp 1) tendsto_const_nhds
      (.of_forall fun _ => by simp [inc])
  have eq (y z : M) : p (y*y) + p (z*z) - 2*p (y*z) = 0 :=
    tendsto_nhds_unique (((hp _).add (hp _)).sub ((hp _).const_mul _))
      ((tendsto_D r y z).mono_left hu)
  intro y z
  have ey := eq y 1
  have ez := eq z 1
  rw [mul_one,mul_one,one] at ey ez
  linarith only [ey, ez, eq y z]

end Extract

variable {S K : Type} [Field K] [MetricSpace S] [Zero S] [SMul ℝ S]

local notation "O" => Obj K (Pages S)

public structure Window (a : Almanac S K) where
  u : Ultrafilter O
  nz : ∀ᶠ c in u.toFilter, c ≠ 0
  p : O → ℝ
  lim {x} (hx : x ≠ 0) : Tendsto (fun c => a.rate (c * x) - a.rate c) u (𝓝 (p x))
  zero : p 0 = 0
  mul {x y} (hx : x ≠ 0) (hy : y ≠ 0) : p (x * y) = p x + p y

public theorem Almanac.window (a : Almanac S K) {x} (hx : x ≠ 0)
    : ∃ w : Window a, w.p x = a.rate x := by
  let m : Submonoid O := {
    carrier := {x | x ≠ 0}
    one_mem' := one_ne_zero
    mul_mem' := mul_ne_zero
  }
  let r : Extract.Rate m := {
    f := fun y => a.rate y
    mul := fun _ _ => a.mul ..
    sq := fun _ => a.sq _
    mono := fun y z => by
      have h := (Obj.Res.one y.2).mul (.refl z)
      rw [one_mul] at h
      exact a.mono h
  }
  obtain ⟨u, f, hf, hg, h⟩ := Extract.go r ⟨x, hx⟩
  let p (y : O) := if hy : y ≠ 0 then f ⟨y, hy⟩ else 0
  refine ⟨
    {
      u := u.map Subtype.val
      nz := eventually_map.mpr (.of_forall fun y => y.2)
      p := p
      lim := fun {y} hy => by
        unfold p
        rw [dite_eq_left hy]
        exact tendsto_map'_iff.mpr (hf ⟨y, hy⟩)
      zero := by simp [p]
      mul := fun {y z} hy hz => by
        simp only [p, dite_eq_left (mul_ne_zero hy hz), dite_eq_left hy, dite_eq_left hz]
        exact hg ⟨y, hy⟩ ⟨z, hz⟩
    },
    ?_
  ⟩
  change p x = _
  exact (dite_eq_left hx).trans h

end OAI.NumberTheory.BSD.RADCOM.TPM
