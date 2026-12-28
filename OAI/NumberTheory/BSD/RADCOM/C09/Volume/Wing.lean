/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Shrink
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Link
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Focus
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Price
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Star
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.ProbeCouple
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Project

/-!
# From finite section laws to the width comparison
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

open OAI.NumberTheory.HeckeWeil.AR Sheet Filter MeasureTheory
open scoped Topology Classical Profile

section
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}

private lemma Weaver.Link.focus
    [W.Scaled] [R.Law] [R.HasTapes] [S.Basic]
    (h : L.Link R S) {w : ℝ} (hw : 0 < w) :
    ∃ F : ℕ → Profile G,
      (∀ᶠ i in atTop, S.regular (F i) ∧ 0 < (F i).mass) ∧
      (∀ ε > 0, ∀ᶠ i in atTop, (F i).ThinAt 1 ε) ∧
      Tendsto (fun i => (F i).mass) atTop (𝓝 0) ∧
      Tendsto (fun i => (F i).comass / (F i).mass) atTop (𝓝 1) ∧
      Tendsto (fun i => (∫ z, |z-w| ∂S.layer w 0 (F i)) / (F i).mass) atTop (𝓝 0) := by
  have hT := h.normal 0 w
  have we : (L.tape 0 w).width = w := max_eq_left hw.le
  let M := (W.η.ob (L.tape 0 w).obj).full
  have ml : len M = w := hT.rank_eq.trans we
  let e (i : ℕ) := 1 / (i+1:ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  unfold M at ml
  choose F hf using fun i => hT.exists_focus (by rwa [we]) 1 (e i) (by unfold e; positivity)
  have good : ∀ᶠ i in atTop, S.regular (F i) ∧ 0 < (F i).mass := by
    filter_upwards [he.eventually (gt_mem_nhds hw)] with i hi
    rw [h.regular]
    exact ⟨hT.toInput.regular (hf i).lsc
      ((hf i).mass_le.trans_lt (we.symm ▸ hi)) (hf i).reg, (hf i).mass_pos⟩
  refine ⟨F,good,fun ε hε => ?_, ?_, ?_, ?_⟩
  · filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
    exact (hf i).thin.mono (le_of_lt hi)
  · exact squeeze_zero (fun i => (hf i).mass_pos.le) (fun i => (hf i).mass_le) he
  · refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) he)
    rw [Real.dist_eq, div_sub_one (hf i).mass_pos.ne', abs_div, abs_of_pos (hf i).mass_pos,
        div_le_iff₀ (hf i).mass_pos]
    simpa using (hf i).comass_close
  · refine squeeze_zero' (.of_forall fun i => div_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (hf i).mass_pos.le) ?_ he
    filter_upwards [good] with i hi
    rw [div_le_iff₀ hi.2, h.layer 0 _ S.regular_zero hi.1 zero_le,
      hT.toBasic.ker_zero]
    simpa only [Z.R_one, one_mul, mul_one, inf_eq_right.mpr (hT.toBasic.ker_le _), ml, SLaw.dev]
      using (hf i).dev

end

namespace Sky
variable {ι : Type} {G : QGroup} {a : ℕ}
variable (S : Sky G a) [S.Basic]

private lemma raw_layer_err [Finite ι] {E : Edges ι (Profile G)} (hE : E.Lsc)
    (w : ι → ℝ) (i : ι) {F} (hF : S.regular F) {W : ℝ} (hW : F.mass < W) :
    (∫ z, S.raw E (w + atOne i z) ∂S.layer W 0 F) ≤
      F.mass * S.raw E (w + atOne i W) +
      (∫ z, |z-W| ∂S.layer W 0 F) * budget (verase w i) := by
  obtain ⟨hfin, hmass, hid, _⟩ :=
    Basic.layer_law S.regular_zero hF zero_le hW
  simp only [Profile.mass_zero, sub_zero] at hmass
  let μ := S.layer W 0 F
  have herr : Integrable (fun z => |z-W| * budget (verase w i)) μ :=
    (hid.sub (integrable_const W)).abs.mul_const _
  calc
    _ ≤ ∫ z, S.raw E (w + atOne i W) + |z-W| * budget (verase w i) ∂μ := by
      apply integral_mono (S.integrable_raw hE w i hid)
        ((integrable_const _).add herr)
      intro z
      exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
        ((S.widthFn_raw hE).secant_abs w i z W))
    _ = _ := by
      rw [integral_add (integrable_const _) herr,
        integral_const, smul_eq_mul, integral_mul_const]
      simp only [μ, hmass]

variable {C : Coh} [C.Core] [C.Scaled] {L : Weaver C G} {R : Rotor C G} [R.Law] [R.HasTapes]

private lemma finite_step (link : L.Link R S) [Finite ι]
    {E : Edges ι (Profile G)} (hE : E.All S.regular)
    {x y : ι} (hne : x ≠ y) {w : ι → ℝ} (hw : 0 ≤ w x)
    {P} (hP : S.regular P) {W : ℝ} (hW : P.mass < W)
    {Q : Profile G} (hQ : Q.Lsc) (hadd : (E + Edges.single x y Q).All S.regular)
    {F} (hF : S.regular F) (hle : F.mass < W) (rect : P.Rect (star Q) F)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb : W - P.mass ≤ n * F.mass) (hc : w y - E.cost y ≤ m * F.comass) :
    ((n:ℝ)+m-1)/(n*m) * S.raw (E.aug (atOne x P)) (vaug w W) ≤
      F.mass * S.raw (E + Edges.single x y Q) (w + atOne y W) +
      (∫ z, |z-W| ∂S.layer W 0 F) * budget (verase w y) := by
  apply (link.couple hE hne hw hP hW (Basic.regular_lsc hF) hn hm hb hc).trans
  refine le_trans ?_ (S.raw_layer_err (S.lsc_of_regular hadd) w y hF hle)
  let p := atOne x P
  let q := p + atOne y F
  have ep : p y = 0 := atOne_other hne.symm _
  have eq : q y = F := by simp [q, ep]
  have off (j) (hj : j ≠ y) : q j = p j := by simp [q, hj]
  have hr (j) (_ : j ≠ y) : (p j).Rect (Edges.single x y Q y j) (q y - p y) := by
    rw [ep, eq, tsub_zero]
    by_cases h : j = x
    · subst j
      rw [Edges.single_self_symm hne, show p x = P from atOne_self _ _]
      exact rect
    · have hz : Edges.single x y Q y j = 0 := by
        simp [Edges.single_apply, h, hne.symm]
      rw [hz]
      intro _ _ hp
      simp at hp
  have z := link.project y E _ hE (Edges.lsc_single x y hQ) hadd
    (Edges.erase_single_right ..) p q (S.regular_atOne x hP)
    (by rw [eq]; exact hF) off (by rw [ep]; exact zero_le) hr w (u := W)
    (by rw [eq]; exact hle)
  rw [ep, eq] at z
  exact z

private lemma limit_ceil {t : ℝ} (ht : 0 < t) {f : ℕ → ℝ}
    (hpos : ∀ᶠ i in atTop, 0 < f i) (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun i => (⌈t/f i⌉₊:ℝ) * f i) atTop (𝓝 t) := by
  have g := h.const_add t
  rw [add_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g ?_ ?_
  · filter_upwards [hpos] with i hi
    exact (div_le_iff₀ hi).mp (Nat.le_ceil _)
  · filter_upwards [hpos] with i hi
    calc
      _ ≤ (t/f i+1) * f i := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (div_nonneg ht.le hi.le)).le hi.le
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ hi.ne', one_mul]

private lemma scale_step {n m f D U V L : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hf : 0 < f)
    (h : (n+m-1)/(n*m) * U ≤ f * V + D * L) :
    (n*f + m*f - f) * U ≤ (n*f) * (m*f) * (V + D/f * L) := by
  calc
    _ = (n*m*f) * ((n+m-1)/(n*m) * U) := by field_simp
    _ ≤ (n*m*f) * (f * V + D * L) := by gcongr
    _ = _ := by field_simp

private lemma limit_step (link : L.Link R S) [Finite ι]
    {E : Edges ι (Profile G)} (hE : E.All S.regular)
    {x y : ι} (hne : x ≠ y) {w : ι → ℝ} (hw : 0 ≤ w x)
    {P} (hP : S.regular P) {W t u : ℝ}
    (et : W - P.mass = t) (ht : 0 < t)
    (eu : w y - E.cost y = u) (hu : 0 < u)
    {Q : Profile G} (hQ : Q.Lsc) (hadd : (E + Edges.single x y Q).All S.regular)
    (hbelow : Q ≪ₚ P) :
    (t+u) * S.raw (E.aug (atOne x P)) (vaug w W) ≤
      t * u * S.raw (E + Edges.single x y Q) (w + atOne y W) := by
  have hW : P.mass < W := sub_pos.mp (et.symm ▸ ht)
  have hW' := P.mass_nonneg.trans_lt hW
  obtain ⟨F,hpos,hthin,hmass,hratio,herr⟩ := link.focus hW'
  obtain ⟨δ,hδ,r⟩ := hbelow.rev.thin_rect (Basic.regular_lsc hP).rev
  have hf := hpos.mono (fun i hi => hi.2)
  have hg : ∀ᶠ i in atTop, 0 < (F i).comass := by
    filter_upwards [hf, hratio.eventually (lt_mem_nhds zero_lt_one)] with i hi h
    have : 0 < (F i).comass / (F i).mass := h
    rwa [lt_div_iff₀ hi, zero_mul] at this
  have tg : Tendsto (fun i => (F i).comass) atTop (𝓝 0) := by
    have h := hratio.mul hmass
    rw [mul_zero] at h
    exact h.congr' (hf.mono fun i hi => div_mul_cancel₀ _ hi.ne')
  have tn := limit_ceil ht hf hmass
  have tm : Tendsto (fun i => (⌈u / (F i).comass⌉₊:ℝ) * (F i).mass) atTop (𝓝 u) := by
    have h := (limit_ceil hu hg tg).div hratio one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hg,hf] with i hi hi'
    dsimp
    field_simp
  have tr := (herr.mul_const (budget (verase w y))).const_add
    (S.raw (E + Edges.single x y Q) (w + atOne y W))
  rw [zero_mul, add_zero] at tr
  have tl := (tn.add tm).sub hmass
  rw [sub_zero] at tl
  apply le_of_tendsto_of_tendsto (tl.mul_const _) ((tn.mul tm).mul tr)
  filter_upwards [hpos, hg, hmass.eventually (gt_mem_nhds hW'), hthin δ hδ]
    with i hi hc hle hd
  have rect : P.Rect (star Q) (F i) := by simpa using (r hd).rev
  have hn : 0 < ⌈t / (F i).mass⌉₊ := Nat.ceil_pos.mpr (div_pos ht hi.2)
  have hm : 0 < ⌈u / (F i).comass⌉₊ := Nat.ceil_pos.mpr (div_pos hu hc)
  apply scale_step (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm) hi.2
  apply S.finite_step link hE hne hw hP hW hQ hadd hi.1 hle rect hn hm
  · rw [et]; exact (div_le_iff₀ hi.2).mp (Nat.le_ceil _)
  · rw [eu]; exact (div_le_iff₀ hc).mp (Nat.le_ceil _)

variable [S.ShrinkLaw]

private lemma packet_step (link : L.Link R S) [Finite ι] (B : Edges ι Packet) (p : Packet)
    {x y : ι} (hne : x ≠ y) (w : ι → ℝ)
    {W t u : ℝ} (et : W - (p.profile G).mass = t) (ht : 0 < t)
    (eu : w y - (B.profile G).cost y = u) (hu : 0 < u) :
    (t+u) * S.raw ((B.profile G).aug (atOne x (p.profile G))) (vaug w W) ≤
      t * u * S.raw ((B + Edges.single x y p).profile G) (w + atOne y W) := by
  have hp := Basic.regular_profile (S := S) p
  rcases le_total (w x) 0 with h|hw
  · have hl := (B.profile_lsc G).aug (fun i =>
      Basic.regular_lsc (S.regular_atOne x hp i))
    rw [(S.widthFn_raw hl).vanish (i := Sum.inl x) h, mul_zero]
    exact mul_nonneg (mul_nonneg ht.le hu.le) (S.raw_nonneg _ _)
  apply ge_of_tendsto' ((ShrinkLaw.raw_shrink _ _).const_mul (t*u))
  intro n
  let q := p.shrink n
  have hz := S.profile_regular (B + Edges.single x y q)
  rw [Edges.profile_add, Edges.profile_single] at hz
  apply (S.limit_step link (S.profile_regular B) hne hw hp et ht eu hu
    (Packet.lsc_profile G q) hz (p.shrink_compactlyBelow G n)).trans
  refine mul_le_mul_of_nonneg_left
    (Basic.raw_le (Edges.profile_lsc _ _) (S.lsc_of_regular hz) ?_ _) (mul_nonneg ht.le hu.le)
  rw [Edges.shrink_add, Edges.shrink_single, Edges.profile_add, Edges.profile_single]
  intro i j
  rw [Edges.add_apply, Edges.add_apply]
  exact add_le_add_left ((B i j).profile_shrink_le G n) _

/-- Derive the width comparison on the same link that supplies the section bounds. -/
public theorem wing_layered (link : L.Link R S) : S.Layered where
  project := link.project
  width B k x y hne hy p t ht := by
    let w := k + B.fee + atOne x p.comass
    let W := t + p.mass
    have et : W - (p.profile G).mass = t := by
      rw [p.mass_profile S.full]
      exact add_sub_cancel_right _ _
    have hw : w y - (B.profile G).cost y = k y := by
      rw [B.cost_profile S.full]
      simp [w, hne.symm]
    have hW : (p.profile G).mass < W := sub_pos.mp (et.symm ▸ ht)
    have z := link.jensen (S.profile_regular B) x w (Basic.regular_profile p) hW
    rw [et] at z
    dsimp only at z
    have step :=
      (mul_le_mul_of_nonneg_left z (add_nonneg ht.le hy.le)).trans
        (S.packet_step link B p hne w et ht hw hy)
    rw [S.v_eq_raw, S.v_eq_raw, div_le_div_iff₀ hy (add_pos hy ht)]
    have e
        : k - atOne x (S.energy p t / t) + B.fee = w - atOne x (S.price W (p.profile G) / t) := by
      rw [energy, sub_div, mul_div_cancel_left₀ _ ht.ne', atOne_sub]
      dsimp [w, W]
      abel
    have e' : k + atOne y t + (B + Edges.single x y p).fee = w + atOne y W := by
      rw [Edges.fee_add, Edges.fee_single hne]
      dsimp [w, W]
      rw [atOne_add]
      abel
    rw [e, e']
    apply le_of_mul_le_mul_left _ ht
    rw [add_comm (k y) t]
    convert step using 1 <;> ring

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
