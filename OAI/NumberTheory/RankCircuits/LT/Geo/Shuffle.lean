/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Fog
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo

open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {L H : Type} [CommGroup L] [TopologicalSpace L] [Group H] [TopologicalSpace H]

/-- An equivariant projection on an invariant open set. -/
structure Eye (i : L →* H) where
  dom : Set H
  q : H → L
  op : IsOpen dom
  cont : ContinuousOn q dom
  stable : ∀ t g, g ∈ dom → i t * g ∈ dom
  q_mul : ∀ t g, g ∈ dom → q (i t * g) = t * q g

namespace Eye

variable {i : L →* H} (e : Eye i)

theorem mem (t : L) (g : H) : i t * g ∈ e.dom ↔ g ∈ e.dom :=
  ⟨fun h => by simpa using e.stable t⁻¹ _ h, e.stable t g⟩

variable
  [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L]
  [MeasurableSpace L] [BorelSpace L] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

variable (ci : Continuous i) (ν : Measure L) [ν.IsHaarMeasure] (μ : Measure H) [μ.IsHaarMeasure]

open Function in
-- Translate the first coordinate by q g. Only the support of F needs to lie
-- over the domain of q, where the inverse translation is continuous.
private theorem integral_shift (F : L → H → ℂ)
    (hc : ContinuousOn (uncurry F) (Prod.snd ⁻¹' e.dom))
    {K : Set (L × H)} (hk : IsCompact K) (hd : K ⊆ Prod.snd ⁻¹' e.dom)
    (hs : support (uncurry F) ⊆ K) :
    (∫ z, ∫ g, F z g ∂μ ∂ν) = ∫ t, ∫ g, F (t * e.q g) g ∂μ ∂ν := by
  let S : Set (L × H) := Prod.snd ⁻¹' e.dom
  have op : IsOpen S := e.op.preimage continuous_snd
  have c := e.cont.comp (continuous_snd.continuousOn (s := S)) fun _ h => h
  let back (x : L × H) := (x.1 * (e.q x.2)⁻¹, x.2)
  have kb : IsCompact (back '' K) := hk.image_of_continuousOn
    (((continuousOn_fst.mul c.inv).prodMk continuousOn_snd).mono hd)
  let G t g := F (t * e.q g) g
  have sb : support (uncurry G) ⊆ back '' K := by
    rintro ⟨t, g⟩ h
    exact ⟨(t * e.q g, g), hs h, by simp [back]⟩
  have cg : ContinuousOn (uncurry G) S :=
    hc.comp ((continuousOn_fst.mul c).prodMk continuousOn_snd) fun _ h => h
  have db : back '' K ⊆ S := image_subset_iff.mpr fun _ h => hd h
  change (∫ z, ∫ g, F z g ∂μ ∂ν) = ∫ t, ∫ g, G t g ∂μ ∂ν
  rw [integral_integral_swap_of_hasCompactSupport (f := F)
        (hc.continuous_of_tsupport_subset op ((closure_minimal hs hk.isClosed).trans hd))
        (HasCompactSupport.of_support_subset_isCompact hk hs),
      integral_integral_swap_of_hasCompactSupport (f := G)
        (cg.continuous_of_tsupport_subset op ((closure_minimal sb kb.isClosed).trans db))
        (HasCompactSupport.of_support_subset_isCompact kb sb)]
  exact integral_congr_ae (Eventually.of_forall fun g =>
    (integral_mul_right_eq_self (μ := ν) (fun z => F z g) (e.q g)).symm)

include ci in
theorem distribute (w : C_c(L, ℂ)) (ψ : C_c(H, ℂ)) (hs : tsupport ψ ⊆ e.dom)
    : ∃ (D : C_c(L, ℂ)) (b : C_c(H, ℂ)),
      tsupport D ⊆ e.q '' tsupport ψ ∧ D 1 = (∫ g, b g ∂μ)
        ∧ (∀ g, b g = w (e.q g) * ψ (i (e.q g)⁻¹ * g))
        ∧ (∀ p : L → ℂ,
          Continuous p → (∫ z, D z * p z ∂ν) = (∫ z, w z ∂ν) * ∫ g, ψ g * p (e.q g) ∂μ) := by
  let S : Set (L × H) := Prod.snd ⁻¹' e.dom
  let K := tsupport w ×ˢ tsupport ψ
  have ck : IsCompact K := w.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact
  have sub : K ⊆ S := fun _ h => hs h.2
  have c := e.cont.comp (continuous_snd.continuousOn (s := S)) fun _ h => h
  -- Exchange z and q g along the orbit. The exchange is its own inverse on S.
  let swap (x : L × H) := (e.q x.2, i (x.1 * (e.q x.2)⁻¹) * x.2)
  have cont : ContinuousOn swap S :=
    c.prodMk ((ci.comp_continuousOn (continuousOn_fst.mul c.inv)).mul continuousOn_snd)
  have ks := ck.image_of_continuousOn (cont.mono sub)
  have ds : swap '' K ⊆ S := image_subset_iff.mpr fun _ h => e.stable _ _ (sub h)
  let b (x : L × H) := w (swap x).1 * ψ (swap x).2
  have sb : Function.support b ⊆ swap '' K := by
    rintro ⟨z, g⟩ h
    have hy : swap (z, g) ∈ K :=
      ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
    have hg : g ∈ e.dom := (e.mem ..).mp (sub hy)
    refine ⟨_, hy, ?_⟩
    have eq : e.q (i (z * (e.q g)⁻¹) * g) = z := by
      rw [e.q_mul _ _ hg, inv_mul_cancel_right]
    dsimp only [swap]
    rw [eq, ← mul_assoc (i _), ← map_mul, mul_assoc, inv_mul_cancel_left,
      mul_inv_cancel, map_one, one_mul]
  have bs : tsupport b ⊆ swap '' K := closure_minimal sb ks.isClosed
  have bc : ContinuousOn b S :=
    (w.continuous.comp_continuousOn cont.fst).mul (ψ.continuous.comp_continuousOn cont.snd)
  let B : C_c(L × H, ℂ) :=
    ⟨⟨b, bc.continuous_of_tsupport_subset (e.op.preimage continuous_snd) (bs.trans ds)⟩,
      HasCompactSupport.of_support_subset_isCompact ks sb⟩
  obtain ⟨D, de, sd⟩ := Fog.marginal μ B
  refine ⟨D, Fog.slice B 1, ?_, de 1, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := sd hz
    obtain ⟨y, hy, rfl⟩ := bs hx
    exact mem_image_of_mem _ hy.2
  · intro g
    change b (1, g) = _
    simp [b, swap]
  intro p pc
  let F z g := b (z, g) * p z
  let G z g := w z * (ψ g * p (e.q g))
  have left := e.integral_shift ν μ F (bc.mul (pc.comp continuous_fst).continuousOn) ks ds
    (fun _ h => sb (left_ne_zero_of_mul h))
  have right := e.integral_shift ν μ G
    ((w.continuous.comp continuous_fst).continuousOn.mul
      ((ψ.continuous.comp continuous_snd).continuousOn.mul (pc.comp_continuousOn c))) ck sub
    (fun _ h => ⟨subset_tsupport _ (left_ne_zero_of_mul h),
      subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul h))⟩)
  -- In the translated coordinates the exchange sends (t,g) to (t⁻¹,i t * g).
  calc
    _ = ∫ z, ∫ g, F z g ∂μ ∂ν := by
      congr 1
      funext z
      rw [de]
      exact (integral_mul_const (p z) (fun g => B (z, g))).symm
    _ = ∫ t, ∫ g, F (t * e.q g) g ∂μ ∂ν := left
    _ = ∫ t, ∫ g, G (t * e.q g) g ∂μ ∂ν := by
      rw [← integral_inv_eq_self (fun t => ∫ g, G (t * e.q g) g ∂μ) ν]
      congr 1
      funext t
      rw [← integral_mul_left_eq_self (fun g => G (t⁻¹ * e.q g) g) (i t)]
      congr 1
      funext g
      by_cases hg : g ∈ e.dom
      · dsimp only [F, G, b, swap]
        rw [mul_inv_cancel_right, e.q_mul t g hg, inv_mul_cancel_left, mul_assoc]
      · have hz : ψ (i t * g) = 0 :=
          not_not.mp fun h => hg ((e.mem ..).mp (hs (subset_tsupport _ h)))
        simp [F, G, b, swap, hz]
    _ = ∫ z, ∫ g, G z g ∂μ ∂ν := right.symm
    _ = _ := by simp [G, integral_const_mul, integral_mul_const]

end Eye

end OAI.NumberTheory.RankCircuits.LT.Geo
