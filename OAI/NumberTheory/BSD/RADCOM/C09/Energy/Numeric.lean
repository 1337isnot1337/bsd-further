/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Statement
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Panel
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Savings
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Mesh
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Polar
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Existence

/-!
# The numerical energy estimate

We accumulate collision savings across a mesh of the packet. The
error of replacing the twirled correlation by its main terms must
be controlled in polarized form for the lower bound.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy
namespace Model

variable {B : EvalBase} {G : QGroup} (m : Model B G)
variable {w r : ℝ} {P Q : Profile G} (T : Finset B.good)

/--
Offsetting the comass term and self savings reduces increments
of h to a purely local price.
-/
def offset (T : Finset B.good) (w : ℝ) (P : Profile G) : ℝ := w * P.comass - saved m.R T P P

lemma cell_increment {I : Band} {b : ℝ} (hi : I.ell ≤ step)
    (hp : P.Lsc) (hp' : ∀ z ∈ P.support, z.t ≤ I.lo)
    (hq : m.Can I (square Q) b) (hw : (P+Q).mass < w)
    (hr : m.h w P ≤ ↑(r + m.offset T w P : ℝ)) :
    m.h w (P+Q) ≤ ↑(r + b + m.offset T w (P+Q) : ℝ) := by
  have hQ : Local I Q := by simpa using hq.toLocal.root
  have hd : P ⊓ Q = 0 := by
    apply disjoint_iff.mp
    exact (Profile.disjoint_iff_support_disjoint ..).mpr
      (disjoint_left.mpr (fun z hz hz' => (hp' z hz).not_gt (hQ.supp hz').1))
  obtain ⟨x,hx⟩ := saved_le_some m.R P Q T
  let y : Z G := ⟨0,x⟩
  have hy : y.R = 1 := Real.exp_zero
  have hwp : P.mass < w :=
    lt_of_le_of_lt (by rw [Profile.mass_add]; linarith [Q.mass_nonneg]) hw
  have hpR : m.h w (P.rt y) = m.h w P := by
    rw [m.scaling.rt hp hwp, hy, EReal.coe_one, one_mul]
  obtain ⟨D,hD⟩ := (hQ.rt y).box
  have hc : m.c D (Q.rt y) ≤ ↑b := by
    rw [← m.ξ_box (hQ.rt y).lsc hD, m.ξ_rt hQ, hy, EReal.coe_one, one_mul]
    exact (m.ξ_le_A_square _).trans hq.bound
  have he := m.collision.collision (hp.rt y) (hQ.lsc.rt y)
    (by rw [← Profile.rt_inf, hd, Profile.rt_zero]) hD
    ((hc.trans_lt (EReal.coe_lt_top _)).ne)
    (by rw [← Profile.rt_add, Profile.mass_rt]; exact hw)
    (by rw [hpR]; exact (hr.trans_lt (EReal.coe_lt_top _)).ne) T
  rw [hpR, ← Profile.rt_add, m.scaling.rt (hp.add hQ.lsc) hw,
    Profile.comass_rt, hy, EReal.coe_one, one_mul, one_mul] at he
  rw [sub_eq_add_neg] at he
  refine he.trans ((add_le_add_left (add_le_add (add_le_add_left hr _) hc) _).trans ?_)
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add,
      EReal.coe_le_coe_iff, offset, offset,
      saved_add_left, saved_add_right, Profile.comass_add]
  have hz : saved m.R T Q (P+Q) = 0 := by
    apply saved_vanish
    intro z hz v hv
    have hlo : I.lo < z.t := (hQ.supp hz).1
    have hhi : v.t < I.hi := by
      rw [Profile.support_add] at hv
      exact hv.elim (fun h => (hp' v h).trans_lt I.lo_lt_hi) (fun h => (hQ.supp h).2)
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    unfold Band.ell step at hi
    linarith
  rw [hz]
  unfold y
  linarith only [hx]

/-- Two ordered short bands suffice for the directed correlation estimate. -/
public lemma saved_bound {I J : Band} {c d : ℝ} (hi : I.ell ≤ step) (hj : J.ell ≤ step)
    (hij : I.hi ≤ J.lo) (hp : m.Can I (square P) c) (hq : m.Can J (square Q) d) :
    saved m.R T P Q ≤ c + d + (P.mass + Q.mass) * (P.comass + Q.comass) := by
  have hP : Local I P := by simpa using hp.toLocal.root
  have hQ : Local J Q := by simpa using hq.toLocal.root
  let w := (P+Q).mass + 1
  have hw : (P+Q).mass < w := lt_add_one _
  have hwP : P.mass < w := by rw [Profile.mass_add] at hw; linarith [Q.mass_nonneg]
  have hw0 := P.mass_nonneg.trans_lt hwP
  have hz : saved m.R T 0 0 = 0 := saved_vanish _ _ _ _ (by simp)
  have h₁ := m.cell_increment T (P := 0) (r := 0) hi Profile.lsc_zero
    (by simp) hp (by simpa using hwP) (by simp [offset, hz, m.collision.zero hw0])
  rw [zero_add, zero_add] at h₁
  have before : ∀ z ∈ P.support, z.t ≤ J.lo :=
    fun _ h => (hP.supp h).2.le.trans hij
  have h₂ := m.cell_increment T hj hP.lsc before hq hw h₁
  have h := EReal.coe_le_coe_iff.mp ((m.scaling.lower (hP.lsc.add hQ.lsc) hw).trans h₂)
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  unfold Band.ell step at hi hj
  have hpp : saved m.R T P P = 0 := by
    apply saved_vanish
    intro z hz u hu
    linarith only [hi, hl, (hP.supp hz).1, (hP.supp hu).2]
  have hq' : saved m.R T Q (P+Q) = 0 := by
    apply saved_vanish
    intro z hz u hu
    rw [Profile.support_add] at hu
    have hu' : u.t < J.hi :=
      hu.elim (fun h => (before _ h).trans_lt J.lo_lt_hi) (fun h => (hQ.supp h).2)
    linarith only [hj, hl, (hQ.supp hz).1, hu']
  rw [offset, saved_add_left, saved_add_right, hpp, hq', Profile.mass_add,
    Profile.comass_add] at h
  linarith only [h]

def Sep (P Q : Profile G) : Prop := ∃ d : ℝ, (∀ z ∈ P.support, z.t ≤ d) ∧ ∀ z ∈ Q.support, d < z.t

open Mesh in
lemma mesh_increment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Finset B.good) (p q : Packet) (w r : ℝ),
      let P := p.profile G
      let Q := q.profile G
      Sep P Q → (P+Q).mass < w → m.h w P ≤ ↑(r + m.offset T w P : ℝ) →
      m.h w (P+Q) ≤ ↑(r + C * q.δ^2 + m.offset T w (P+Q) : ℝ) := by
  obtain ⟨c,hc,h⟩ := budget m
  refine ⟨25*c, by positivity, ?_⟩
  intro T p q w r P Q hs hw hr
  obtain ⟨d,hp,hq⟩ := hs
  let b (n : ℕ) := load (cell d n) q ^ 2 * c
  -- At each frontier keep a profile below P+Q, agreeing with it almost
  -- everywhere to the left. The next open strip misses only a null edge.
  have run (n : ℕ) : ∃ X : Profile G, X.Lsc ∧ X ≤ P+Q ∧
      (∀ z ∈ X.support, z.t ≤ edge d n) ∧
      (∀ᵐ z ∂kappa G, z.t ≤ edge d n → X z = (P+Q) z) ∧
      m.h w X ≤ ↑(r + (∑ i ∈ Finset.range n, b i) + m.offset T w X : ℝ) := by
    induction n with
    | zero =>
      rw [edge_zero]
      refine ⟨P, p.lsc_profile G, le_self_add, hp, .of_forall fun z hz => ?_, by simpa using hr⟩
      rw [Profile.add_apply, Q.eq_zero_of_notMem_support (fun h => hz.not_gt (hq z h)), add_zero]
    | succ n ih =>
      obtain ⟨X, hx, le, before, agree, bound⟩ := ih
      let I := cell d n
      let Y := Q.piece I.strip
      have hi := (cell_ell d n).le
      have hy := h I hi q
      have start : d ≤ I.lo := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) step_pos.le)
      have on_strip (z : Z G) (hz : z ∈ I.strip) : (X+Y) z = (P+Q) z := by
        rw [Profile.add_apply, Profile.add_apply,
          X.eq_zero_of_notMem_support (fun h => hz.1.not_ge (before z h)),
          P.eq_zero_of_notMem_support (fun h => hz.1.not_ge ((hp z h).trans start)),
          show Y z = _ from Q.piece_apply_of_mem I.measurableSet_strip hz]
      have le_next : X + Y ≤ P + Q := by
        intro z
        by_cases hz : z ∈ I.strip
        · exact (on_strip z hz).le
        rw [Profile.add_apply, show Y z = 0 from Q.piece_apply_of_notMem hz, add_zero]
        exact le z
      rw [Finset.sum_range_succ, ← add_assoc]
      refine ⟨X+Y, hx.add (by simpa [Y, Q] using hy.toLocal.root.lsc), le_next, ?_, ?_,
        m.cell_increment T hi hx before hy ((Profile.mass_mono le_next).trans_lt hw) bound⟩
      · intro z hz
        rw [Profile.support_add, show Y.support = _ from Q.support_piece I.measurableSet_strip]
          at hz
        rw [← cell_hi]
        exact hz.elim (fun h => (before z h).trans I.lo_lt_hi.le) (fun h => h.1.2.le)
      · have edge_null : ∀ᵐ z ∂kappa G, z.t ≠ I.hi :=
          kappa_time.quasiMeasurePreserving.ae (show ∀ᵐ x : ℝ, x ≠ I.hi by rw [ae_iff]; simp)
        filter_upwards [agree, edge_null] with z hz ne
        rw [← cell_hi]
        intro hend
        rcases le_or_gt z.t I.lo with lo|lo
        · rw [Profile.add_apply, show Y z = 0 from Q.piece_apply_of_notMem (fun h => lo.not_gt h.1),
            add_zero]
          exact hz lo
        exact on_strip z ⟨lo, hend.lt_of_ne ne⟩
  obtain ⟨u,hu⟩ := ((P+Q).isCompact_closure_support.image Z.continuous_t).bddAbove
  obtain ⟨n,hn⟩ := ((tendsto_edge d).eventually (eventually_ge_atTop u)).exists
  obtain ⟨X, _, le, _, agree, bound⟩ := run n
  have ha : X =ᵐ[kappa G] (P+Q : Profile G) := by
    filter_upwards [agree] with z hz
    by_cases hz' : z ∈ (P+Q).support
    · exact hz ((hu ⟨_,subset_closure hz',rfl⟩).trans hn)
    · rw [(P+Q).eq_zero_of_notMem_support hz',
        X.eq_zero_of_notMem_support (fun h => hz' (Profile.support_mono le h))]
  have he : m.offset T w X = m.offset T w (P+Q) := by
    have hec : X.comass = (P+Q).comass :=
      integral_congr_ae (ha.mono fun z hz => congrArg (z.R * ·) hz)
    rw [offset, offset, hec, saved_congr _ _ ha ha]
  rw [← m.collision.ae ha ((P+Q).mass_nonneg.trans_lt hw), ← he]
  refine bound.trans (EReal.coe_le_coe (add_le_add_left (add_le_add_right ?_ _) _))
  simp only [b, ← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (sum_load_sq ..) hc).trans_eq (by ring)

def mainTerm (a : ℕ) (w : ℝ) (p : Packet) : ℝ := (w - p.mass) * p.comass + a * ‖p.q‖ ^ 2

lemma offset_add (hG : G.Full) (a : ℕ) (p q : Packet) (w : ℝ) :
    m.offset T w (p.profile G + q.profile G) =
      m.offset T w (p.profile G) - mainTerm a w p + mainTerm a w (p+q) +
        defect m.R T a q q / 2 + defect m.R T a p q := by
  simp only [offset, Profile.comass_add, p.comass_profile hG, q.comass_profile hG,
    saved_add_left, saved_add_right, mainTerm, defect, Packet.mass_add, Packet.comass_add,
    Packet.q_add, norm_add_sq_real, real_inner_self_eq_norm_sq]
  ring

variable {tr : Nat.Primes → ℤ} {a : ℕ}

lemma increment (hramp : RampLaw tr a) (hG : G.Full) (hR : m.R.Trace tr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : Packet) (w r : ℝ),
      Sep (p.profile G) (q.profile G) → p.mass + q.mass < w →
      m.h w (p.profile G) ≤ ↑(r + mainTerm a w p : ℝ) →
      m.h w ((p+q).profile G) ≤ ↑(r + mainTerm a w (p+q) + C * (q.δ^2 + p.δ*q.δ) : ℝ) := by
  obtain ⟨C,hC,h⟩ := m.mesh_increment
  obtain ⟨D,hD,hd⟩ := defect_bound hramp hG hR
  refine ⟨C+D, by positivity, fun p q w r hs hw hr => ?_⟩
  obtain ⟨T,h₁,h₂⟩ := ((hd q q).and (hd p q)).exists
  rw [Packet.profile_add]
  have hw' : (p.profile G + q.profile G).mass < w := by
    rwa [Profile.mass_add, p.mass_profile hG, q.mass_profile hG]
  have he := h T p q w (r + mainTerm a w p - m.offset T w (p.profile G)) hs hw'
    (by rwa [sub_add_cancel])
  rw [m.offset_add T hG a] at he
  apply he.trans
  rw [EReal.coe_le_coe_iff]
  linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2,
    mul_nonneg hC (mul_nonneg p.δ_nonneg q.δ_nonneg), mul_nonneg hD (sq_nonneg q.δ)]

lemma packetBound (hramp : RampLaw tr a) (hG : G.Full) (hR : m.R.Trace tr) :
    PacketBound a m.h := by
  obtain ⟨C,hC,h⟩ := m.increment hramp hG hR
  refine ⟨C,hC,?_⟩
  intro p t ht d
  let w := t+p.mass
  have hw : p.mass < w := by dsimp [w]; linarith
  have hw' : 0 < w := p.mass_nonneg.trans_lt hw
  have hu : d ≤ ↑(mainTerm a w p + C*p.δ^2 : ℝ) := by
    obtain ⟨l,hl⟩ := ((p.profile G).isCompact_closure_support.image Z.continuous_t).bddBelow
    have hs : Sep ((0 : Packet).profile G) (p.profile G) := by
      refine ⟨l-1, by simp, fun z hz => ?_⟩
      have : l ≤ z.t := hl ⟨_,subset_closure hz,rfl⟩
      linarith
    simpa [d,w] using h 0 p w 0 hs (by simpa using hw)
      (by simp [m.collision.zero hw', mainTerm])
  have hb : d ≠ ⊥ :=
    ((EReal.bot_lt_coe _).trans_le (m.scaling.lower (p.lsc_profile G)
      (show (p.profile G).mass < w by rwa [p.mass_profile hG]))).ne'
  have ht' : d ≠ ⊤ := (hu.trans_lt (EReal.coe_lt_top _)).ne
  let r := d.toReal - mainTerm a w p
  have he : d = ↑(r + mainTerm a w p : ℝ) := by
    rw [show r = _ from rfl, sub_add_cancel, EReal.coe_toReal ht' hb]
  rw [he, EReal.coe_le_coe_iff] at hu
  refine ⟨hb, ht', ?_⟩
  rw [show d.toReal - t * p.comass - a * ‖p.q‖^2 = r by
    simp only [r, mainTerm, w]; ring]
  refine ⟨?_, by linarith only [hu]⟩
  obtain ⟨u,hu⟩ := ((p.profile G).isCompact_closure_support.image Z.continuous_t).bddAbove
  have htend : Tendsto (fun e => r + C * (e^2 + p.δ * e)) (𝓝[>] 0) (𝓝 r) := by
    have hc : Continuous (fun e => r + C * (e^2 + p.δ * e)) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Ioi 0) (x := 0)
  apply ge_of_tendsto htend
  filter_upwards [Ioo_mem_nhdsGT ht] with e hε
  obtain ⟨q,hq,-,hd,hm,hs⟩ := Packet.exists_small_right G (-p.q) hε.1 u
  have hsep : Sep (p.profile G) (q.profile G) :=
    ⟨u,fun z hz => hu ⟨_,subset_closure hz,rfl⟩, fun _ hz => hs hz⟩
  have hwq : p.mass + q.mass < w := by unfold w; linarith [hε.2]
  have hl : ↑(mainTerm a w (p+q)) ≤ m.h w ((p+q).profile G) := by
    have hl := m.scaling.lower ((p+q).lsc_profile G)
      (show ((p+q).profile G).mass < w by rwa [Packet.mass_profile _ hG, Packet.mass_add])
    rw [Packet.mass_profile _ hG, Packet.comass_profile _ hG] at hl
    rw [mainTerm, Packet.q_add, hq, add_neg_cancel, norm_zero]
    simpa using hl
  have h1 := EReal.coe_le_coe_iff.mp (hl.trans (h p q w r hsep hwq he.le))
  refine le_trans (show 0 ≤ r + C * (q.δ^2 + p.δ * q.δ) by linarith only [h1]) ?_
  have := p.δ_nonneg
  have := q.δ_nonneg
  gcongr

end Model

public theorem numeric : Statement := by
  intro tr a G B R h c hramp hG hR hC hS
  exact Model.packetBound ⟨R, h, c, hC, hS⟩ hramp hG hR

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
