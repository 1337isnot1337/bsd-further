/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Auto.Sect
import OAI.NumberTheory.RankCircuits.XL.Auto.Components
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology

/-!
# Extending spherical sections

For a prime `q`, "away" means with trivial q-component.
Given density of positive rational matrices at q:

* A section is detected away.
* Center invariance follows from invariance under rational scalars
  and under center away.

Spherical extension needs only local constancy away and covariance.
Rational factorization supplies the cover without a density hypothesis.
-/

variable {q : Primes}

/-- Detect on away arguments, up to the rational action. -/
lemma detect_away (dense : DenseRange (qrat q))
    {X : Type*} [MulAction QG X] (s : Sect X)
    (P : X → Prop) (inv : ∀ (γ : QG) x, P x → P (γ • x))
    (h : ∀ g, evG q g = 1 → P (s g))
    (g : GA) :
    P (s g) := by
  let m := evG q g
  have t : Tendsto (fun x => hereG q (m⁻¹ * x)) (𝓝 m) (𝓝 1) := by
    simpa [Function.comp_def] using ((continuous_hereG q).comp (continuous_const.mul continuous_id') :
      Continuous (fun x => hereG q (m⁻¹ * x))).tendsto m
  obtain ⟨γ,eq⟩ := dense.mem_nhds (t.eventually s.smooth)
  let k := (irat γ)⁻¹ * (g * hereG q (m⁻¹ * qrat q γ))
  have ke : evG q k = 1 := by simp [k, m]
  have e := s.equiv γ k
  unfold k at e
  rw [mul_inv_cancel_left] at e
  have z : s g = γ • s k := (eq g).symm.trans e
  rw [z]; exact inv γ _ (h k ke)

lemma zero_away (dense : DenseRange (qrat q))
    {X : Type*} [AddCommGroup X] [DistribMulAction QG X]
    (s : Sect X)
    (h : ∀ g, evG q g = 1 → s g = 0) :
    s = 0 :=
  Sect.ext (detect_away dense s (· = 0) (by rintro _ _ rfl; simp) h)

lemma ext_away (dense : DenseRange (qrat q))
    {X : Type*} [AddCommGroup X] [DistribMulAction QG X]
    {s t : Sect X}
    (h : ∀ g, evG q g = 1 → s g = t g) :
    s = t := sub_eq_zero.mp (zero_away dense _ (fun g hg => sub_eq_zero.mpr (h g hg)))

lemma centered_away (dense : DenseRange (qrat q))
    {X : Type*} [MulAction GA X] [AdSmooth X]
    (x : X)
    (away : ∀ z ∈ Subgroup.center GA, evG q z = 1 → z • x = x)
    (rat : ∀ u : ℚˣ, irat (QG.scalar u) • x = x) :
    Centered x := by
  intro z hz
  obtain ⟨u, hu⟩ := (mem_center _).mp ((GA.mem_center _).mp hz q)
  let f (g : Gq q) := hereG q (scalar (u⁻¹ * det g))
  have cf : Continuous f :=
    (continuous_hereG q).comp
      (continuous_scalar.comp (continuous_const.mul continuous_det))
  have t : Tendsto f (𝓝 (diagA u)) (𝓝 1) := by simpa [f] using cf.tendsto (diagA u)
  obtain ⟨γ, eq⟩ := dense.mem_nhds (t.eventually (AdSmooth.smooth x))
  let a := irat (QG.scalar γ.m.det)
  let b := f (qrat q γ)
  have bz : b • x = x := eq
  have ha : a ∈ Subgroup.center GA := by
    rw [GA.mem_center]
    intro r
    unfold a
    rw [evG_irat, qrat_scalar]
    exact scalar_mem_center _
  have e := away (a⁻¹ * (z * b))
    ((Subgroup.center GA).mul_mem ((Subgroup.center GA).inv_mem ha)
      ((Subgroup.center GA).mul_mem hz (hereG_mem_center _ (scalar_mem_center _))))
    (by simp [a, b, f, ← hu])
  rw [mul_smul, mul_smul, bz, inv_smul_eq_iff] at e
  exact e.trans (rat _)

end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier

namespace OAI.NumberTheory.RankCircuits.XL.Auto

open Nat (Primes)
open Filter
open scoped Topology

private lemma spherical_cover (q : Primes) (g : GA) :
    ∃ (b : {b : GA // evG q b = 1}) (γ : QG), ∃ u ∈ (hereK q).range,
      irat γ * b.val * u = g := by
  obtain ⟨γ, k, rfl⟩ := factor_irat_ig g
  let b := ig k * (hereK q (k q))⁻¹
  have hb : evG q b = 1 := by simp [b]
  exact ⟨⟨b, hb⟩, γ, hereK q (k q), ⟨k q, rfl⟩, by simp [b, mul_assoc]⟩

/-- Away values determine a unique spherical section exactly when they are
locally constant on the away slice and covariant under returns to that slice. -/
lemma Sect.spherical_iff {X : Type*} [MulAction QG X] (q : Primes) (v : GA → X) :
    (∃! s : Sect X, Sph q s ∧ ∀ b, evG q b = 1 → s b = v b) ↔
      (∀ b, evG q b = 1 → ∀ᶠ g in 𝓝 b, evG q g = 1 → v g = v b) ∧
      (∀ γ b k, evG q b = 1 → qrat q γ * kin q k = 1 →
        v (irat γ * b * hereK q k) = γ • v b) := by
  constructor
  · rintro ⟨s, ⟨sph, values⟩, _⟩
    constructor
    · intro b hb
      filter_upwards [s.locally b] with g hg
      intro h
      rw [← values g h, ← values b hb, hg]
    intro γ b k hb hk
    have away : evG q (irat γ * b * hereK q k) = 1 := by simp [hb, hk]
    rw [← values _ away, ← Sect.shift_apply, sph.eq k, s.equiv, values b hb]
  rintro ⟨locally, compat⟩
  have descent := Sect.descent_iff (hereK q).range
    (fun b : {b : GA // evG q b = 1} => b.val) (spherical_cover q) (fun b => v b.val)
  refine (existsUnique_congr ?_).mpr (descent.mpr ?_)
  · intro s
    constructor
    · rintro ⟨sph, values⟩
      refine ⟨?_, fun b => values b.val b.property⟩
      rintro _ ⟨k, rfl⟩ g
      exact DFunLike.congr_fun (sph.eq k) g
    rintro ⟨fixed, values⟩
    exact ⟨fun k _ => Sect.ext (fixed _ ⟨k, rfl⟩), fun b hb => values ⟨b, hb⟩⟩
  -- Near an away point the q-component is integral. Removing it preserves
  -- the right coset and puts the point back on the away slice.
  rintro ⟨b, hb⟩
  let away (g : GA) := g * hereG q (evG q g)⁻¹
  have cont : Continuous away :=
    continuous_id'.mul ((continuous_hereG q).comp (continuous_evG q).inv)
  have t : Tendsto away (𝓝 b) (𝓝 b) := by simpa [away, hb] using cont.tendsto b
  have integral_near : ∀ᶠ g in 𝓝 b, evG q g ∈ integral q :=
    ((isOpen_integral q).preimage (continuous_evG q)).eventually_mem
      (show evG q b ∈ integral q by simp [hb])
  filter_upwards [t.eventually (locally b hb), integral_near] with g hg hi
  obtain ⟨l, hl⟩ := hi
  rintro ⟨a, ha⟩ γ _ ⟨k, rfl⟩ e
  change irat γ * a * hereK q k = g at e
  have remove : irat γ * a * hereK q (k * l⁻¹) = away g := by
    rw [map_mul, map_inv, ← mul_assoc, e]
    simp [away, ← hl]
  have haway : evG q (away g) = 1 := by simp [away]
  have returns : qrat q γ * kin q (k * l⁻¹) = 1 := by
    simpa only [map_mul, evG_irat, ha, mul_one, evG_hereK] using
      (congrArg (evG q) remove).trans haway
  rw [← compat γ a (k * l⁻¹) ha returns, remove]
  exact hg haway

end OAI.NumberTheory.RankCircuits.XL.Auto

namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier

open Auto
open Nat (Primes)
open Filter
open scoped Topology

variable {q : Primes} {X : Type*} [MulAction QG X]

lemma extend_sph (dense : DenseRange (qrat q))
    (v : GA → X)
    (smooth : ∀ᶠ a in 𝓝 (1 : GA), evG q a = 1 → ∀ b, evG q b = 1 → v (b*a) = v b)
    (compat : ∀ γ b k, evG q b = 1 → qrat q γ * kin q k = 1 →
      v (irat γ * b * hereK q k) = γ • v b) :
    ∃ s : Sect X, Sph q s ∧ ∀ b, evG q b = 1 → s b = v b := by
  -- Keep the density argument for callers of the original extension lemma.
  let _ := dense
  apply ExistsUnique.exists
  apply (Sect.spherical_iff q v).mpr
  refine ⟨?_, compat⟩
  intro b hb
  have t : Tendsto (fun g => b⁻¹ * g) (𝓝 b) (𝓝 1) := by
    simpa using (continuous_id'.tendsto b).const_mul b⁻¹
  filter_upwards [t.eventually smooth] with g hg
  intro h
  simpa using hg (by simp [hb, h]) b hb

end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
