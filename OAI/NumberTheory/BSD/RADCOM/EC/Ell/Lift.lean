/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Proj
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Double

/-!
# Generic lifts of local-ring points

Lift two test points to a common local domain for addition, then a third for
associativity. This lets us verify the group laws over the fraction field and
specialize back to the original ring.
Also, a single point admits a lift with regular z-coordinate over a local algebra
with local retraction. Both use the affine cone, a double cover of the affine plane.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable {E : Curve} {D R : Type} [CommRing D] [CommRing R]

open scoped nonZeroDivisors

private def Raw.Eqn (p : Raw D) (E : Curve) : Prop :=
  p.y ^ 2 = p.x ^ 3 + E.a * p.x * p.z ^ 4 + E.b * p.z ^ 6

private theorem Raw.Eqn.map {p : Raw D} (h : p.Eqn E) (f : D →+* R) : (p.map f).Eqn E := by
  simpa [Eqn] using congrArg f (show p.y ^ 2 = _ from h)

open Polynomial in
private theorem raw_lift (f : D →+* R) (P : E.Proj R)
    : ∃ (B : Type) (_ : CommRing B) (i : D →+* B) (g : B →+* R) (p : Raw B),
      g.comp i = f ∧ p.map g = P.toRaw ∧ p.Eqn E ∧ p.z ∈ B⁰ ∧ (IsDomain D → IsDomain B) := by
  let z : D[X][X] := C X
  let m : D[X][X] := X ^ 3 + (E.a : D[X][X]) * X * z ^ 4 + (E.b : D[X][X]) * z ^ 6
  let e := eval₂RingHom (eval₂RingHom f P.z) P.x
  have ez : e z = P.z := by simp [e, z]
  have ex : e X = P.x := by simp [e]
  have ey : P.y ^ 2 = e m := by simpa [m, ex, ez] using P.eqn
  let p : Raw (Double m) := ⟨Double.incl m X, Double.gen m, Double.incl m z⟩
  refine ⟨
    Double m,
    inferInstance,
    (Double.incl m).comp (C.comp C),
    Double.lift e P.y ey,
    p,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_
  ⟩
  · ext d
    simp [e]
  · ext <;> simp [p, ex, ez]
  · simpa [p, m, Raw.Eqn] using Double.gen_sq m
  · apply Double.incl_regular
    apply mem_nonzeroDivisors_of_coeff_mem 0
    simpa [z] using (X_mem_nonzeroDivisors (R := D))
  · intro h
    apply Double.domain_poly
    have deg : m.natDegree = 3 := by
      unfold m z
      compute_degree!
    rw [deg]
    decide

variable [IsLocalRing R]

open IsLocalRing in
private theorem localize_lift (f : D →+* R)
    : ∃ (S : Type) (_ : CommRing S) (i : D →+* S) (g : S →+* R),
      IsLocalRing S ∧ IsLocalHom g ∧ g.comp i = f ∧ (∀ x : D, x ∈ D⁰ → i x ∈ S⁰)
        ∧ (IsDomain D → IsDomain S) := by
  let p := Ideal.comap f (maximalIdeal R)
  let S := Localization.AtPrime p
  have hu (d : p.primeCompl) : IsUnit (f d) := notMem_maximalIdeal.mp d.property
  let g : S →+* R := IsLocalization.lift hu
  have hg : g.comp (algebraMap D S) = f := IsLocalization.lift_comp hu
  -- The preimage of the maximal ideal under g contracts to p, hence is maximal.
  have local_g : IsLocalHom g := by
    apply ((local_hom_TFAE g).out 1 5).mpr
    apply Localization.AtPrime.eq_maximalIdeal_iff_under_eq.mp
    exact congrArg (fun k : D →+* R => (maximalIdeal R).comap k) hg
  exact ⟨S, inferInstance, algebraMap D S, g, inferInstance, local_g, hg,
    fun _ hx => IsLocalization.nonZeroDivisors_le_comap p.primeCompl S hx,
    fun _ => IsLocalization.isDomain_of_atPrime S p⟩

private theorem normalize_lift
    [IsLocalRing D]
    (g : D →+* R) [IsLocalHom g]
    {p : Raw D} (h : p.Eqn E)
    {P : E.Proj R} (he : p.map g = P.toRaw)
    (hz : p.z ∈ D⁰)
    : ∃ Q : E.Proj D, Q.map g = P ∧ Q.z ∈ D⁰ := by
  have hp : p.Good E := by
    refine ⟨h, ?_⟩
    have ex : g p.x = P.x := congrArg Raw.x he
    have ez : g p.z = P.z := congrArg Raw.z he
    rcases P.x_or_z with hx | hz
    · exact coprime_left ((isUnit_map_iff g _).mp (ex.symm ▸ hx))
    · exact (coprime_left ((isUnit_map_iff g _).mp (ez.symm ▸ hz))).symm
  obtain ⟨⟨Q, a⟩, ha⟩ := hp.exists_scale
  change p = Q.scale a at ha
  rw [ha, Raw.scale_z, mul_mem_nonZeroDivisors] at hz
  rw [ha, Raw.map_scale, ← Q.toRaw_map_of_local g] at he
  exact
    ⟨Q, (Proj.scale_unique (a.isUnit.map g) isUnit_one (he.trans (Raw.scale_one _).symm)).1, hz.1⟩

private theorem lift_step (f : D →+* R) (P : E.Proj R)
    : ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (i : D →+* S) (g : S →+* R) (Q : E.Proj S),
      IsLocalHom g ∧ g.comp i = f ∧ Q.map g = P ∧ Q.z ∈ S⁰ ∧ (IsDomain D → IsDomain S) := by
  obtain ⟨B, _, j, f', p, rfl, hp, he, hz, hd⟩ := raw_lift f P
  obtain ⟨S, _, i, g, _, hg, rfl, hz', hd'⟩ := localize_lift f'
  obtain ⟨Q, hq, hzq⟩ := normalize_lift g (he.map i) hp (hz' p.z hz)
  exact ⟨S, _, inferInstance, i.comp j, g, Q, hg, rfl, hq, hzq, fun h => hd' (hd h)⟩

namespace Proj

/-- Lift a point along a local retraction so that z becomes a nonzerodivisor. -/
public theorem regular_lift (P : E.Proj R)
    : ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (i : R →+* S) (g : S →+* R) (Q : E.Proj S),
      IsLocalHom g ∧ g.comp i = RingHom.id R ∧ Q.map g = P ∧ Q.z ∈ S⁰ := by
  obtain ⟨S, _, _, i, g, Q, hg, he, hq, hz, _⟩ := lift_step (RingHom.id R) P
  exact ⟨S, _, inferInstance, i, g, Q, hg, he, hq, hz⟩

end Proj

omit [IsLocalRing R] in
public theorem smooth_of_local (f : D →+* R) [IsLocalHom f] [h : E.Smooth R] : E.Smooth D where
  two := (isUnit_map_iff f _).mp (by rw [map_ofNat]; exact h.two)
  three := (isUnit_map_iff f _).mp (by rw [map_ofNat]; exact h.three)
  discr := (isUnit_map_iff f _).mp (by rw [map_intCast]; exact h.discr)

public theorem Proj.pair_lift [E.Smooth R] (P Q : E.Proj R)
    : ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (g : S →+* R) (p q : E.Proj S),
      IsDomain S ∧ E.Smooth S ∧ IsLocalHom g ∧ p.map g = P ∧ q.map g = Q := by
  -- Lift one point at a time. The factorization in each step transports
  -- the earlier lifts to the new local domain without changing their images.
  obtain ⟨A, _, _, _, f, p, _, _, hp, _, ha⟩ := lift_step (Int.castRingHom R) P
  obtain ⟨B, _, _, i, g, q, hg, rfl, hq, _, hb⟩ := lift_step f Q
  exact ⟨B, _, inferInstance, g, p.map i, q, hb (ha inferInstance), smooth_of_local g,
    hg, (Proj.map_map i g p).trans hp, hq⟩

public theorem Proj.triple_lift [E.Smooth R] (P Q T : E.Proj R)
    : ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (g : S →+* R) (p q t : E.Proj S),
      IsDomain S ∧ E.Smooth S ∧ IsLocalHom g ∧ p.map g = P ∧ q.map g = Q ∧ t.map g = T := by
  obtain ⟨B, _, _, g, p, q, hb, _, _, hp, hq⟩ := Proj.pair_lift P Q
  obtain ⟨S, _, _, j, h, t, hh, rfl, ht, _, hs⟩ := lift_step g T
  exact ⟨S, _, inferInstance, h, p.map j, q.map j, t, hs hb, smooth_of_local h, hh,
    (Proj.map_map j h p).trans hp, (Proj.map_map j h q).trans hq, ht⟩

public theorem smooth_embeds (E : Curve) (D : Type) [CommRing D] [IsDomain D] [E.Smooth D]
    : ∃ (F : Type) (_ : Field F) (i : D →+* F), E.Smooth F ∧ Function.Injective i := ⟨
  FractionRing D,
  inferInstance,
  algebraMap D _,
  E.smooth_map (algebraMap D _),
  IsFractionRing.injective ..
⟩

end OAI.NumberTheory.BSD.RADCOM.Curve
