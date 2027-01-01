/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Strong
public import OAI.NumberTheory.RankCircuits.XL.Auto.Sect

/-!
# Components of adelic sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto

open Nat (Primes)
open Filter
open scoped Topology

section

variable {X : Type*} [MulAction QG X] {L : Level} {s t : Sect X}

lemma Fixed.sect {u : GA} (h : Fixed L s) (m : u ∈ L.ga) (g : GA) :
    s (g * u) = s g :=
  DFunLike.congr_fun (h.eq m) g

lemma Fixed.stabilizer (h : Fixed L s) (g : GA) (γ : QG)
    (m : g⁻¹ * irat γ * g ∈ L.ga) : γ • s g = s g := by
  simpa [mul_assoc, Sect.equiv] using h.sect m g

lemma Fixed.at_k {N : ℕ} (h : Fixed (Level.full N) s)
    (k : KA) (γ : QG) (m : γ ∈ GammaQ N) :
    γ • s (ig k) = s (ig k) :=
  h.stabilizer _ _ ((mem_GammaQ_iff_conj ..).mp m)

lemma Fixed.of_res {N : ℕ} [NeZero N] (h : Fixed (Level.full N) s)
    {k j : KA} (e : KA.res N k = KA.res N j) :
    s (ig k) = s (ig j) := by
  have m : ig (j⁻¹ * k) ∈ (Level.full N).ga := by
    rw [Level.ig_mem_ga, Level.mem_full, map_mul, map_inv, e, inv_mul_cancel]
  simpa using h.sect m (ig j)

lemma Sect.ext_ka (h : ∀ k, s (ig k) = t (ig k)) : s = t :=
  Sect.ext fun g => by
    obtain ⟨x,k,rfl⟩ := factor_irat_ig g
    rw [Sect.equiv,Sect.equiv,h]

lemma Sect.finite_range_ig (s : Sect X) : (Set.range (fun k => s (ig k))).Finite := by
  obtain ⟨N,e,h⟩ := exists_fixed_full s
  have : NeZero N := ⟨e⟩
  choose k hk using KA.res_surjective N
  refine (Set.finite_range (fun x => s (ig (k x)))).subset ?_
  rintro _ ⟨j,rfl⟩
  exact ⟨_, h.of_res (hk (KA.res N j))⟩

/-- Local constancy on the compact image of `KA` gives one right neighborhood
of the identity. Rational equivariance carries it to all of `GA`. -/
lemma Sect.smooth_iff_locally (F : GA → X)
    (equiv : ∀ γ g, F (irat γ * g) = γ • F g) :
    (∀ᶠ u in 𝓝 1, ∀ g, F (g * u) = F g) ↔ ∀ g, ∀ᶠ a in 𝓝 g, F a = F g := by
  constructor
  · intro smooth
    exact Sect.locally ⟨F, equiv, smooth⟩
  intro locally
  have uniform : ∀ᶠ u in 𝓝 1, ∀ g ∈ Set.range ig, F (g * u) = F g := by
    apply (isCompact_range continuous_ig).eventually_forall_of_forall_eventually
    intro g _
    have mul : Tendsto (fun z : GA × GA => z.2 * z.1) (𝓝 (1, g)) (𝓝 g) := by
      have cont : Continuous (fun z : GA × GA => z.2 * z.1) :=
        continuous_snd.mul continuous_fst
      simpa using cont.tendsto (1, g)
    have snd := continuous_snd.tendsto ((1 : GA), g)
    filter_upwards [mul.eventually (locally g), snd.eventually (locally g)] with z hm hs
    exact hm.trans hs.symm
  filter_upwards [uniform] with u hu
  intro g
  obtain ⟨γ, k, rfl⟩ := factor_irat_ig g
  rw [mul_assoc, equiv, equiv, hu _ ⟨k, rfl⟩]

variable {ι : Type*}

def Cover (L : Level) (r : ι → GA) : Prop := ∀ g, ∃ i x, ∃ u ∈ L.ga, irat x * r i * u = g

lemma Cover.ext {r : ι → GA} (c : Cover L r)
    (hs : Fixed L s) (ht : Fixed L t) (e : ∀ i, s (r i) = t (r i)) :
    s = t := by
  apply Sect.ext
  intro g
  obtain ⟨i,x,u,m,rfl⟩ := c g
  rw [hs.sect m, ht.sect m, Sect.equiv, Sect.equiv, e]

/-- Values on representatives descend uniquely when every presentation of a
nearby point gives the prescribed value. The subgroup need not be open. -/
theorem Sect.descent_iff (U : Subgroup GA) (r : ι → GA)
    (cover : ∀ g, ∃ i γ, ∃ u ∈ U, irat γ * r i * u = g) (f : ι → X) :
    (∃! s : Sect X, (∀ u ∈ U, ∀ g, s (g * u) = s g) ∧ ∀ i, s (r i) = f i) ↔
      ∀ i, ∀ᶠ g in 𝓝 (r i), ∀ j γ, ∀ u ∈ U, irat γ * r j * u = g → γ • f j = f i := by
  constructor
  · rintro ⟨s, ⟨fixed, values⟩, _⟩ i
    filter_upwards [s.locally (r i)] with g hg
    rintro j γ u hu rfl
    rwa [fixed u hu, s.equiv, values, values] at hg
  intro compat
  choose idx rat right mem decomp using fun g => cover g
  let F (g : GA) := rat g • f (idx g)
  -- Translate a neighborhood back to the representative before comparing values.
  have near (i) (γ) (u) (hu : u ∈ U) :
      ∀ᶠ g in 𝓝 (irat γ * r i * u), F g = γ • f i := by
    have t : Tendsto (fun g => (irat γ)⁻¹ * g * u⁻¹)
        (𝓝 (irat γ * r i * u)) (𝓝 (r i)) := by
      simpa [mul_assoc] using
        ((continuous_id'.tendsto (irat γ * r i * u)).const_mul (irat γ)⁻¹).mul_const u⁻¹
    filter_upwards [t.eventually (compat i)] with g hg
    unfold F
    rw [← inv_smul_eq_iff, ← mul_smul]
    apply hg (idx g) (γ⁻¹ * rat g) (right g * u⁻¹) (U.mul_mem (mem g) (U.inv_mem hu))
    rw [map_mul, map_inv]
    simpa only [mul_assoc] using
      congrArg (fun a => (irat γ)⁻¹ * a * u⁻¹) (decomp g)
  have value (i) (γ) (u) (hu : u ∈ U) :
      F (irat γ * r i * u) = γ • f i :=
    (near i γ u hu).self_of_nhds
  have equiv (γ : QG) (g) : F (irat γ * g) = γ • F g := by
    obtain ⟨i, δ, u, hu, rfl⟩ := cover g
    rw [value i δ u hu, ← mul_smul]
    simpa only [map_mul, mul_assoc] using value i (γ * δ) u hu
  have fixed (u) (hu : u ∈ U) (g) : F (g * u) = F g := by
    obtain ⟨i, γ, v, hv, rfl⟩ := cover g
    rw [mul_assoc, value i γ (v * u) (U.mul_mem hv hu), value i γ v hv]
  have smooth := (Sect.smooth_iff_locally F equiv).mpr (by
    intro g
    obtain ⟨i, γ, u, hu, rfl⟩ := cover g
    rw [value i γ u hu]
    exact near i γ u hu)
  refine ⟨⟨F, equiv, smooth⟩, ⟨fixed, ?_⟩, ?_⟩
  · intro i
    change F (r i) = f i
    simpa using value i 1 1 U.one_mem
  rintro t ⟨ht, values⟩
  apply Sect.ext
  intro g
  change t g = F g
  obtain ⟨i, γ, u, hu, rfl⟩ := cover g
  rw [ht u hu, t.equiv, values, value i γ u hu]

lemma Cover.exists_sect {r : ι → GA} (c : Cover L r)
    (good : L.Good) (f : ι → X)
    (compat : ∀ i j x, (r i)⁻¹ * irat x * r j ∈ L.ga → x • f j = f i) :
    ∃ s : Sect X, Fixed L s ∧ ∀ i, s (r i) = f i := by
  simp_rw [Sect.fixed_iff]
  apply ExistsUnique.exists
  apply (Sect.descent_iff L.ga r c f).mpr
  intro i
  have t : Tendsto (fun g => (r i)⁻¹ * g) (𝓝 (r i)) (𝓝 1) := by
    simpa using (continuous_id'.tendsto (r i)).const_mul (r i)⁻¹
  filter_upwards [t.eventually (good.isOpen_ga.eventually_mem L.ga.one_mem)] with g hg
  rintro j γ u hu rfl
  apply compat
  simpa only [← mul_assoc, mul_inv_cancel_right] using L.ga.mul_mem hg (L.ga.inv_mem hu)

end

section

variable (N : ℕ) [NeZero N]

def UnitHat.lift (u : (ZMod N)ˣ) : UnitHat := (UnitHat.res_surjective N u).choose

@[simp] lemma UnitHat.res_lift (u : (ZMod N)ˣ) :
    UnitHat.res N (UnitHat.lift N u) = u := (UnitHat.res_surjective N u).choose_spec

/-- Diagonal component reps. -/
def compRep (u : (ZMod N)ˣ) : KA := KA.diagA (UnitHat.lift N u)

/-- Component number at principal N. -/
def compNo : GA →* (ZMod N)ˣ := (UnitHat.res N).comp dpos

@[simp] lemma compNo_irat (x : QG) : compNo N (irat x) = 1 := by simp [compNo]

lemma compNo_ig (k : KA) : compNo N (ig k) = (KA.res N k).det := by simp [compNo]

lemma compNo_full {g : GA} (h : g ∈ (Level.full N).ga) : compNo N g = 1 := by
  obtain ⟨k,m,rfl⟩ := h
  rw [compNo_ig, (Level.mem_full ..).mp m, map_one]

@[simp] lemma res_compRep (u : (ZMod N)ˣ) :
    KA.res N (compRep N u) = GL2.diagA u := by simp [compRep]

@[simp] lemma compNo_compRep (u : (ZMod N)ˣ) :
    compNo N (ig (compRep N u)) = u := by rw [compNo_ig, res_compRep, GL2.det_diagA]

lemma factor_of_compNo (g : GA) (r : KA) (e : compNo N (ig r) = compNo N g) :
    ∃ x, ∃ u ∈ (Level.full N).ga, irat x * ig r * u = g := by
  rw [compNo_ig] at e
  obtain ⟨x,k,hk,h⟩ := factor_irat_res g _ e
  have m : r⁻¹ * k ∈ (Level.full N).ka := by
    rw [Level.mem_full,map_mul,map_inv,hk,inv_mul_cancel]
  exact ⟨x,ig (r⁻¹ * k),⟨_,m,rfl⟩,by rwa [map_mul,map_inv,mul_assoc,mul_inv_cancel_left]⟩

lemma cover_comp : Cover (Level.full N) (fun u => ig (compRep N u)) :=
  fun g => ⟨_,factor_of_compNo N g _ (compNo_compRep ..)⟩

lemma exists_sect_comp {X : Type*} [MulAction QG X] (f : (ZMod N)ˣ → X)
    (h : ∀ i x, x ∈ GammaQ N → x • f i = f i) :
    ∃ s : Sect X, Fixed (Level.full N) s ∧ ∀ i, s (ig (compRep N i)) = f i := by
  apply (cover_comp N).exists_sect (Level.good_full N)
  intro i j x m
  have : j = i := by simpa [inv_mul_eq_iff_eq_mul] using compNo_full N m
  subst j
  exact h i x ((mem_GammaQ_iff_conj ..).mpr m)

end

end OAI.NumberTheory.RankCircuits.XL.Auto
