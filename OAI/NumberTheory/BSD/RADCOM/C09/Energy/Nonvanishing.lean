/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Continue
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Mass
import OAI.NumberTheory.BSD.RADCOM.ST.QScalar
import all OAI.NumberTheory.BSD.RADCOM.C09.Energy.Numeric
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Polar
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Model
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Statement

noncomputable section
open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology
namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy
namespace Model

variable {B : EvalBase} {G : QGroup} (m : Model B G)

/-- The price floor bounds the symmetric prime sum before any
analytic input about the elliptic L-function is used. -/
theorem floor_defect (hG : G.Full) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Finset B.good) (p : Packet),
      -(2 * C * p.δ^2) ≤ defect m.R T 0 p p := by
  obtain ⟨C,hC,h⟩ := m.mesh_increment
  refine ⟨C,hC,fun T p => ?_⟩
  let w := 1 + p.mass
  have hw : p.mass < w := by dsimp [w]; linarith
  have hw' : 0 < w := p.mass_nonneg.trans_lt hw
  obtain ⟨l,hl⟩ := ((p.profile G).isCompact_closure_support.image Z.continuous_t).bddBelow
  have hs : Sep ((0 : Packet).profile G) (p.profile G) := by
    refine ⟨l-1, by simp, fun z hz => ?_⟩
    have : l ≤ z.t := hl ⟨_,subset_closure hz,rfl⟩
    linarith
  have he := h T 0 p w 0 hs (by simpa [p.mass_profile hG] using hw)
    (by simp [m.collision.zero hw', offset])
  rw [m.offset_add T hG 0] at he
  simp only [Packet.profile_zero, zero_add] at he
  have hb := m.scaling.lower (p.lsc_profile G)
    (show (p.profile G).mass < w by rwa [p.mass_profile hG])
  have hh := hb.trans he
  rw [EReal.coe_le_coe_iff] at hh
  simp [offset, mainTerm, p.mass_profile hG, p.comass_profile hG] at hh
  linarith

private def pulse (x l : ℝ) (hl : 1 < l) (u : ℍ) : Wave :=
  ⟨u, 8 * ‖u‖, x, x+l, le_rfl, by linarith⟩

private lemma pulse_len (x l : ℝ) (hl : 1 < l) (u : ℍ) :
    (pulse x l hl u).L = l := by simp [pulse, Wave.L]

private lemma self_rect (f : ℝ → ℝ) (x l : ℝ) (hl : 1 < l) (u : ℍ) :
    rect (pulse x l hl u) (pulse x l hl u) f =
      f l - f 0 - f 0 + f (-l) := by
  simp [rect, pulse]

public abbrev baseline (B : EvalBase) (x : ℝ) :=
  ramps B.good (fun _ _ => 1) x - 4 * (Real.exp (x/2) + Real.exp (-x/2))

variable {tr : Nat.Primes → ℤ}

private theorem self_cost (hG : G.Full) (hR : m.R.Trace tr)
    (l : ℝ) (hl : 1 < l) (u : ℍ) :
    ∃ D : ℝ, ∀ x : ℝ, ∀ᶠ T : Finset B.good in atTop,
      defect m.R T 0 (pulse x l hl u).packet (pulse x l hl u).packet = D := by
  let z := pulse 0 l hl u
  obtain ⟨T,hT⟩ := (defect_wave (a := 0) hG hR z z).exists
  refine ⟨defect m.R T 0 z.packet z.packet, fun x => ?_⟩
  filter_upwards [defect_wave (a := 0) hG hR (pulse x l hl u) (pulse x l hl u)] with U h
  unfold z at *
  simp only [pulse_len, self_rect] at h hT
  have hl0 : 0 < l := by linarith
  apply mul_right_cancel₀ (mul_pos hl0 hl0).ne'
  rw [h, hT]
  rfl

private def diff (f : ℝ → ℝ) (s t x : ℝ) :=
  f (x+s) - f (x+s-t) - f x + f (x-t)

/-- A pair of square pulses tests both signs of the trace correlation.
Self interactions do not depend on separation. -/
private theorem pair_bound (hG : G.Full) (hR : m.R.Trace tr)
    (hZ : Coarse (baseline B)) (s t : ℝ) (hs : 1 < s) (ht : 1 < t) (u v : ℍ) :
    ∃ M : ℝ, ∀ x : ℝ,
      2 * ⟪u,v⟫ * diff (ramps B.good (pairTrace tr)) s t x ≤ M := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := by linarith
  obtain ⟨C,_,hc⟩ := m.floor_defect hG
  obtain ⟨D,_,hd⟩ := hZ.rect_bound
  obtain ⟨A,ha⟩ := m.self_cost hG hR s hs u
  obtain ⟨B',hb⟩ := m.self_cost hG hR t ht v
  let e := 8 * ‖u‖ / √s + 8 * ‖v‖ / √t
  let b := 8 * ‖u‖ * (8 * ‖v‖)
  refine ⟨(2*C*e^2+A+B')/2 * (s*t) + b*(D*(√s*√t)), fun x => ?_⟩
  let w := pulse x s hs u
  let z := pulse 0 t ht v
  obtain ⟨T,hw,hz,h⟩ :=
    ((ha x).and ((hb 0).and (defect_wave (a := 0) hG hR w z))).exists
  have low := hc T (w.packet + z.packet)
  rw [defect_add, defect_symm _ _ _ w.packet, defect_symm _ _ _ z.packet, defect_add,
    defect_add, defect_symm _ _ _ z.packet w.packet, Packet.δ_add,
    Packet.δ_packet, Packet.δ_packet] at low
  change defect m.R T 0 w.packet w.packet = A at hw
  change defect m.R T 0 z.packet z.packet = B' at hz
  have he : w.δ + z.δ = e := by simp only [w,z,Wave.δ,pulse_len]; rfl
  rw [hw,hz,he] at low
  have hx : -(2*C*e^2+A+B')/2 ≤ defect m.R T 0 w.packet z.packet := by linarith
  have hy := mul_le_mul_of_nonneg_right hx (mul_pos hs' ht').le
  have hz' := (abs_le.mp (hd w z)).1
  have lw : w.L = s := pulse_len ..
  have lz : z.L = t := pulse_len ..
  rw [lw,lz] at hz' h
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero] at h
  change _ = -(b * rect w z (baseline B) + 2 * ⟪u,v⟫ * rect w z (ramps B.good (pairTrace tr))) at h
  have eq : rect w z (ramps B.good (pairTrace tr)) =
      diff (ramps B.good (pairTrace tr)) s t x := by simp [rect, diff, w, z, pulse]
  rw [eq] at h
  linarith only [hy,h,mul_le_mul_of_nonneg_left hz' (show 0 ≤ b by unfold b; positivity)]

include m in
private theorem rect_bound (hG : G.Full) (hR : m.R.Trace tr)
    (hZ : Coarse (baseline B)) (s t : ℝ) (hs : 1 < s) (ht : 1 < t) :
    ∃ M : ℝ, ∀ x : ℝ, |diff (ramps B.good (pairTrace tr)) s t x| ≤ M := by
  obtain ⟨A,ha⟩ := m.pair_bound hG hR hZ s t hs ht 1 1
  obtain ⟨D,hd⟩ := m.pair_bound hG hR hZ s t hs ht 1 (-1)
  refine ⟨max A D / 2, fun x => ?_⟩
  have h1 := (ha x).trans (le_max_left A D)
  have h2 := (hd x).trans (le_max_right A D)
  simp only [inner_neg_right, real_inner_self_eq_norm_sq, norm_one, one_pow] at h1 h2
  exact abs_le.mpr (by constructor <;> linarith only [h1,h2])

/-- Alternating between widths 2 and 2+h in each slot cuts out an arbitrarily
short tent. No elliptic zero-free region or rank estimate is assumed. -/
theorem trace_tent (hG : G.Full) (hR : m.R.Trace tr)
    (hZ : Coarse (baseline B)) (h : ℝ) (hh : 0 ≤ h) :
    ∃ M : ℝ, ∀ x : ℝ,
      let F := ramps B.good (pairTrace tr)
      |F (x+h) + F (x-h) - 2*F x| ≤ M := by
  have htwo : (1:ℝ) < 2 := by norm_num
  have ht : 1 < 2+h := by linarith
  obtain ⟨A,ha⟩ := m.rect_bound hG hR hZ 2 2 htwo htwo
  obtain ⟨D,hd⟩ := m.rect_bound hG hR hZ (2+h) 2 ht htwo
  obtain ⟨E,he⟩ := m.rect_bound hG hR hZ 2 (2+h) htwo ht
  obtain ⟨U,hu⟩ := m.rect_bound hG hR hZ (2+h) (2+h) ht ht
  refine ⟨A + D + E + U, ?_⟩
  intro x F
  have cut : F (x+h) + F (x-h) - 2*F x =
      (diff F 2 2 x - diff F (2+h) 2 x) - (diff F 2 (2+h) x - diff F (2+h) (2+h) x) := by
    unfold diff
    rw [add_sub_cancel_right, add_sub_cancel_right,
      show x + (2+h) - 2 = x+h by ring, show x+2-(2+h) = x-h by ring]
    ring
  rw [cut, add_assoc (A+D) E U]
  exact (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add (ha x) (hd x)))
    ((abs_sub ..).trans (add_le_add (he x) (hu x))))



open OAI.NumberTheory.RankCircuits
open Filter Set Window DirSeries HW
open scoped Topology

theorem bounded_trace_kernel (hG : G.Full) (hR : m.R.Trace tr)
    (hZ : Coarse (baseline B)) {θ : Nat.Primes → ℝ}
    (ht : ∀ p ∈ B.good, 2 * Real.sqrt p.val * Real.cos (θ p) = (tr p : ℝ)) :
    ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |K B.good θ x| ≤ M := by
  obtain ⟨M,h⟩ := m.trace_tent hG hR hZ width width_pos.le
  refine ⟨M, fun x hx => ?_⟩
  rw [← tent_kernel B.good x hx ht]
  exact h x


private lemma kernel_shrink {V : Set Nat.Primes} (hv : V ⊆ B.good)
    (hV : Vᶜ.Finite) {θ : Nat.Primes → ℝ}
    (h : ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |K B.good θ x| ≤ M) : polyBound (K V θ) := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨d,hd⟩ := ((hV.prod (finite_univ : (univ : Set Bool).Finite)).image shift).bddAbove
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := d+1)).bddAbove_image
    (continuous_K V θ).abs.continuousOn
  refine ⟨max 1 (max M C), 0, by positivity, fun x hx => ?_⟩
  rw [pow_zero,mul_one]
  apply le_max_of_le_right
  rcases le_or_gt x (d+1) with hx'|hx'
  · exact le_max_of_le_right (hC ⟨_,⟨hx,hx'⟩,rfl⟩)
  have eq : patch V x = patch B.good x := by
    ext i
    rw [mem_patch,mem_patch]
    refine ⟨fun h => ⟨hv h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
    by_contra hi
    have : shift i ≤ d := hd ⟨i,⟨hi,mem_univ _⟩,rfl⟩
    linarith [(abs_le.mp h.2).2]
  exact le_max_of_le_left (by simpa only [K,kernel,eq] using hM x hx)

private lemma phase (hR : m.R.Trace tr) :
    ∃ θ : Nat.Primes → ℝ, ∀ p ∈ B.good, 2 * Real.sqrt p.val * Real.cos (θ p) = (tr p : ℝ) := by
  refine ⟨fun p => Real.arccos ((tr p : ℝ) / (2 * Real.sqrt p.val)),fun p hp => ?_⟩
  let i : B.good := ⟨p,hp⟩
  obtain ⟨ω⟩ : Nonempty (B.Ω i) := (B.μ i).nonempty_of_neZero
  let g := m.R.h i ω
  have hg : 2 * Real.sqrt p.val * (g : ℍ).re = (tr p : ℝ) := hR i ω
  have hn := qRe_le (g : ℍ)
  rw [QGroup.norm_coe] at hn
  have hpos : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  dsimp only
  rw [← hg, mul_div_cancel_left₀ _ (by positivity), Real.cos_arccos (abs_le.mp hn).1 (abs_le.mp hn).2]

/-- The collision lower bound and the scalar estimate imply elliptic nonvanishing. -/
public theorem price_nonvanishing (hG : G.Full) (hR : m.R.Trace tr)
    (hZ : Coarse (baseline B)) {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    {T : Table} (hag : ∀ᶠ p in cofinite, ∀ j : ℕ+, j.val ≤ 2 → T.a (p,j) = pairTrace tr p j.val)
    (hlog : ∀ s : ℂ, 1/2 < s.re → L (s+1) ≠ 0 ∧ logDeriv L (s+1) = -T.tone s) :
    ∀ z : ℂ, 1 < z.re → L z ≠ 0 := by
  obtain ⟨θ,ht⟩ := m.phase hR
  let V := B.good ∩ {p | ∀ j : ℕ+, j.val ≤ 2 → T.a (p,j) = pairTrace tr p j.val}
  have hV : Vᶜ.Finite := Filter.mem_cofinite.mp (inter_mem (Filter.mem_cofinite.mpr B.cofinite) hag)
  have hk := kernel_shrink (V:=V) inter_subset_left hV (m.bounded_trace_kernel hG hR hZ ht)
  have he := continue_kernel hL hlog hV hk fun i hi =>
    (hi.2 (inc i).2 (inc_small i)).trans (match_powers i (ht _ hi.1))
  exact fun z hz => by simpa only [sub_add_cancel] using (he (z-1) (by simpa)).1

end Model
end OAI.NumberTheory.BSD.RADCOM.C09.Energy
