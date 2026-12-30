/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Input
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

/-!
# Profiles on a short band
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

/-- An admissible profile on an open strip. -/
structure Local (I : Band) (P : Profile G) : Prop where
  lsc : P.Lsc
  supp : P.support ⊆ I.strip

variable {I : Band} {P Q : Profile G}

namespace Local

lemma zero : Local I (0 : Profile G) := ⟨Profile.lsc_zero, by simp⟩

lemma add (hP : Local I P) (hQ : Local I Q) : Local I (P + Q) :=
  ⟨hP.lsc.add hQ.lsc, by rw [Profile.support_add]; exact union_subset hP.supp hQ.supp⟩

lemma sup (hP : Local I P) (hQ : Local I Q) : Local I (P ⊔ Q) :=
  ⟨hP.lsc.sup hQ.lsc, by rw [Profile.support_sup]; exact union_subset hP.supp hQ.supp⟩

lemma inf (hP : Local I P) (hQ : Local I Q) : Local I (P ⊓ Q) :=
  ⟨hP.lsc.inf hQ.lsc, (Profile.support_mono inf_le_left).trans hP.supp⟩

lemma scale (hP : Local I P) (r : ℝ) : Local I (P.scale r) := by
  refine ⟨hP.lsc.scale _, fun z hz => hP.supp ?_⟩
  intro h
  apply hz
  rw [Profile.scale_apply, h, mul_zero]

lemma mono (hP : Local I P) {J : Band} (h : I ≤ J) : Local J P :=
  ⟨hP.lsc, hP.supp.trans (Band.strip_mono h)⟩

lemma rt (hP : Local I P) (y : Z G) : Local (I.translate y.t) (P.rt y) :=
  ⟨hP.lsc.rt _, fun _ hz => (I.mem_strip_translate y).mpr (hP.supp hz)⟩

lemma box (hP : Local I P) : ∃ A : Box, P ≤ A.profile :=
  ⟨⟨I,P.height,P.height_nonneg⟩, (Box.le_profile_iff _).mpr ⟨hP.supp,P.le_height⟩⟩

end Local

section Square

/-- Monotone continuous zero-preserving transformation. -/
def post (f : ℝ → ℝ) (hf : Continuous f) (hm : Monotone f) (hz : f 0 = 0) (P : Profile G)
    : Profile G where
  toFun z := f (P z)
  nonneg z := hz.ge.trans (hm (P.nonneg z))
  measurable := hf.measurable.comp P.measurable
  bddAbove := Profile.bddAbove_of_le _ (fun z => hm (P.le_height z))
  hasCompactSupport := P.hasCompactSupport.comp_left hz

lemma Local.post (hP : Local I P) {f : ℝ → ℝ} (hf : Continuous f)
    (hm : Monotone f) (hz : f 0 = 0) : Local I (Energy.post f hf hm hz P) :=
  ⟨hf.comp_lowerSemicontinuous hP.lsc hm, fun _ h => hP.supp (fun h' => h ((congrArg f h').trans hz))⟩

def root : Profile G → Profile G :=
  post Real.sqrt Real.continuous_sqrt Real.sqrt_monotone Real.sqrt_zero

def square : Profile G → Profile G :=
  post
    (fun t => max t 0 ^ 2)
    (by fun_prop)
    (fun _ _ h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ h) _)
    (by simp)

lemma Local.root (hP : Local I P) : Local I (Energy.root P) :=
  hP.post _ _ _

lemma Local.square (hP : Local I P) : Local I (Energy.square P) :=
  hP.post _ _ _

@[simp] lemma root_apply (P : Profile G) (z : Z G) :
    root P z = Real.sqrt (P z) := rfl

@[simp] lemma square_apply (P : Profile G) (z : Z G) :
    square P z = P z ^ 2 := by
  change max (P z) 0 ^ 2 = _
  rw [max_eq_left (P.nonneg z)]

@[simp] lemma root_zero : root (0 : Profile G) = 0 := by ext; simp

@[simp] lemma root_square (P : Profile G) : root (square P) = P := by
  ext; simp [Real.sqrt_sq, P.nonneg]

@[simp] lemma root_rt (P : Profile G) (y : Z G) :
    root (P.rt y) = (root P).rt y := rfl

@[simp] lemma root_sup (P Q : Profile G) : root (P ⊔ Q) = root P ⊔ root Q :=
  Profile.ext fun _ => Real.sqrt_monotone.map_max

@[simp] lemma root_inf (P Q : Profile G) : root (P ⊓ Q) = root P ⊓ root Q :=
  Profile.ext fun _ => Real.sqrt_monotone.map_min

lemma root_scale (P : Profile G) {r : ℝ} (hr : 0 ≤ r) :
    root (P.scale r) = (root P).scale (Real.sqrt r) := by
  ext
  simp [Profile.scale_apply_of_nonneg, hr, Real.sqrt_mul]

end Square

private lemma root_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℝ) :
    2 * d * |Real.sqrt a - Real.sqrt b| ≤ |a - b| + d^2 := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this hb ha (le_of_not_ge h)
  have hs := Real.sqrt_le_sqrt h
  rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (Real.sqrt a - Real.sqrt b - d),
    mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg b)]

lemma Local.dist_root_sq (hP : Local I P) (hQ : Local I Q) :
    dist (Energy.root P) (Energy.root Q) ^ 2 ≤ dist P Q := by
  let U := Energy.root P
  let V := Energy.root Q
  let d := dist U V
  let s := I.strip (G := G)
  have h : 2*d * dist U V - dist P Q ≤ I.ell * d^2 := by
    rw [U.dist_eq, P.dist_eq, ← integral_const_mul]
    have hi := (U.integrable.sub V.integrable).abs.const_mul (2*d)
    have hj := (P.integrable.sub Q.integrable).abs
    simp only [Pi.sub_apply] at hi hj
    rw [← integral_sub hi hj, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) (by
      intro z hz
      have hp : P z = 0 := by_contra fun h => hz (hP.supp h)
      have hq : Q z = 0 := by_contra fun h => hz (hQ.supp h)
      simp [U, V, hp, hq])]
    have hc : IntegrableOn (fun _ => d^2) s (kappa G) :=
      integrableOn_const I.isBounded_strip.measure_lt_top.ne
    refine (integral_mono (hi.sub hj).integrableOn hc (fun z =>
      sub_le_iff_le_add'.mpr (root_bound (P.nonneg z) (Q.nonneg z) d))).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Band.kappa_real_strip]
  change d^2 ≤ _
  have hh := mul_le_mul_of_nonneg_right (show I.ell ≤ 1 by linarith [I.ell_le]) (sq_nonneg d)
  change 2*d*d - dist P Q ≤ _ at h
  linarith

lemma Local.dist_root (hP : Local I P) (hQ : Local I Q) :
    dist (Energy.root P) (Energy.root Q) ≤ Real.sqrt (dist P Q) :=
  Real.le_sqrt_of_sq_le (hP.dist_root_sq hQ)

lemma Local.mass_mul_comass_root (hP : Local I P) :
    (Energy.root P).mass * (Energy.root P).comass ≤ Real.exp 1 * P.comass := by
  have he : I.nuHi ≤ Real.exp 1 * I.nuLo := by
    rw [Band.nuHi, Band.nuLo, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [I.small])
  set U := Energy.root P
  calc
    _ ≤ U.mass * (I.nuHi * U.mass) := mul_le_mul_of_nonneg_left
      (U.comass_le fun z hz => (I.R_lt_nuHi (hP.root.supp hz)).le) U.mass_nonneg
    _ = I.nuHi * U.mass^2 := by ring
    _ ≤ Real.exp 1 * I.nuLo * P.mass := by
      have hm : U.mass^2 ≤ P.mass := by
        simpa only [root_zero, Profile.dist_zero] using hP.dist_root_sq Local.zero
      exact mul_le_mul he hm (sq_nonneg _) (I.nuHi_pos.le.trans he)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (P.le_comass fun z hz => (I.nuLo_lt_R (hP.supp hz)).le) (Real.exp_pos _).le

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
