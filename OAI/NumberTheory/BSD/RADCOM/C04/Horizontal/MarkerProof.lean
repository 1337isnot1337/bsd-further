/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Kit
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Model
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Substitution
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Pencil
import OAI.NumberTheory.BSD.RADCOM.Pencil.Lattice
import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HFrame.MarkerProof

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter

/-! ## Criterion and ranks -/

private lemma exAt {T : Tower} {C : Sheet} [C.Length] [C.Ranked]
    {F : Pen T C} {A d s t}
    (act : F.Act) (ha : A ∈ F.dom) (hb : A+d ∈ F.dom) (hc : A+d+d ∈ F.dom)
    (hp : T.Pencil d s t)
    (mono : (F.col A d s t).Mono) (epi : (F.row A d s t).Epi)
    (rk : (F.obj A).rk + (F.obj (A+d+d)).rk = 2 * (F.obj (A+d)).rk) :
    F.ExAt A d s t := by
  refine ⟨⟨by simp, eq_of_len_eq ?_ ?_⟩, mono, epi⟩
  · rw [← Arr.comp_eq_zero_iff (by simp), Pen.row, Pen.col]
    rwₒ [Arr.copair_pair, Arr.neg_comp,
      act.map_square ha hb hb hc (by simpa using hp.left) (by simpa using hp.right)
        (by simp), Arr.add_comm_of, Arr.add_neg_arr]
    simp
  · rw [Arr.len_im, mono.len_eq, Pen.src_col]
    have e := (F.row A d s t).len_add_ker
    rw [epi.len_eq, Pen.src_row, Pen.tgt_row, Ob.rk_plus] at e
    linarith only [e, rk]

variable {A B d : HMat ℕ} {s : Finset ℕ}

open HMat in
private lemma det_step (ha : A.PD s) (hd : d.Step) :
    (A.restr s).det + ((A+d+d).restr s).det = 2 * ((A+d).restr s).det := by
  obtain ⟨x, c, hc, hx⟩ : ∃ (x : QCol s) (c : ℝ), 0 < c ∧ d.restr s = c • x.cov := by
    obtain ⟨_, u, q, _, hq, rfl⟩ := hd
    refine ⟨QMat.pick s * u.adj, q, by exact_mod_cast hq, ?_⟩
    rw [QMat.cov_mul, QMat.cov_adj, ← restr_eq, ← Rat.cast_smul_eq_qsmul ℝ, smul_restr]
  have h := ha.pd.restr
  have nonneg := quad_nonneg h.inv.nonneg x
  rw [add_restr, add_restr, hx, add_assoc _ (c • _), ← add_smul, det_update h.isUnit,
    det_update h.isUnit, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  ring

/-! ## Generic law -/

variable (W : Coh) [W.Coords] (T : Tower) [T.Levels] [T.Bridge] {x y : T.A}

private lemma integral (ha : A.PD s) (hb : B.PD s) (hx : x ∈ T.H (B-A)) :
    W.Integral (W.horiz T.E A) (W.horiz T.E B) (W.act T.E A B (T.baseMult (B-A) x)) := by
  simpa using W.integral_act ha hb (T.good_baseMult (hb.allowed.sub ha.allowed) hx)

private lemma eta (ha : A.PD s) (hb : B.PD s) (hx : x ∈ T.H (B-A)) :
    W.η.arr (W.mark T A B x) = W.act T.E A B (T.baseMult (B-A) x) :=
  (integral W T ha hb hx).eta_lift

private lemma map (ha : A.PD s) (hb : B.PD s) (hx : x ∈ T.H (B-A)) :
    (W.marker T s).gen.map A B x = W.act T.E A B (T.baseMult (B-A) x) :=
  eta W T ha hb hx

omit [T.Levels] in
private lemma one (ha : A.PD s) :
    W.act T.E A A (T.baseMult (A-A) 1) = (W.η.ob (W.horiz T.E A)).id := by
  rw [sub_self, ← W.act_one T.E ha]
  exact (W.act_congr ha ha (by rw [sub_self]; exact .one) T.baseMult_one.symm).symm

private lemma adm (ha : A.PD s) (hb : B.PD s) (hx : x ∈ T.H (B-A)) :
    LitMult.Adm (B-A) (T.baseMult (B-A) x) :=
  T.adm_baseMult (hb.allowed.sub ha.allowed) hx

variable [T.Laws]

private lemma gen_act (s) : (W.marker T s).gen.Act where
  toWidths := (Pen.pd_domain s).toWidths
  map_one ha := (map W T ha ha (by rw [sub_self]; exact T.one_mem)).trans (one W T ha)
  map_add ha hb hx hy := by
    rw [map W T ha hb hx, map W T ha hb hy, map W T ha hb (Submodule.add_mem _ hx hy),
      map_add, W.act_add ha hb (adm T ha hb hx) (adm T ha hb hy)]
  map_comp {A B C x y} ha hb hc hx hy := by
    have e : C-B+(B-A) = C-A := by abel
    have h := T.mul_mem hy hx
    have k := T.baseMult_mul hy hx
    rw [e] at h k
    rw [map W T hb hc hy, map W T ha hb hx, map W T ha hc h,
      W.act_comp ha hb hc (adm T ha hb hx) (adm T hb hc hy)]
    exact (W.act_congr ha hc (adm T ha hc h) k).symm

private lemma gen_linear (s) : (W.marker T s).gen.Linear where
  map_sca ha a := by
    have hx := T.one_mem
    rw [Algebra.algebraMap_eq_smul_one,
      map W T ha ha (by rw [sub_self]; exact Submodule.smul_mem _ _ hx), map_smul,
      W.act_smul _ ha ha (adm T ha ha (by rwa [sub_self])), one W T ha]
    exact Arr.smul_id _ _

section
variable (hp : T.Pencil d x y)
include hp

omit [T.Laws] in
private lemma bpf : ∀ᶠ D in divFilter, AG.Bpf (T.baseMult d x D) (T.baseMult d y D) := by
  filter_upwards [T.eventually_level hp.left, T.eventually_level hp.right] with D h k
  exact (T.levelSection_bpf h k).mpr hp.bpf

omit [T.Laws]

private lemma mono (ha : A.PD s) (hb : (A + d).PD s) :
    ((W.marker T s).gen.col A d x y).Mono := by
  have e : A+d-A = d := by abel
  have hx : x ∈ T.H (A+d-A) := e.symm ▸ hp.left
  have hy : y ∈ T.H (A+d-A) := e.symm ▸ hp.right
  rw [Pen.col, map W T ha hb hx, map W T ha hb hy]
  apply (valid_mul ha hb (adm T ha hb hx)).mono_pair W (valid_mul ha hb (adm T ha hb hy))
  rw [e]
  filter_upwards [bpf T hp] with D h z _ ex ey
  exact h.cancel (ex.trans (mul_zero _).symm) (ey.trans (mul_zero _).symm)

private lemma epi (ha : A.PD s) (hb : (A+d).PD s) (hc : (A+d+d).PD s)
    (hd : d.Width s) : ((W.marker T s).gen.row A d x y).Epi := by
  have hx := T.adm_baseMult hd.allowed hp.left
  have hy := T.adm_baseMult hd.allowed hp.right
  have cover := LitKernel.cover hc.width hd hd (by simpa using ha.pd) hx.mem hy.mem
    ((bpf T hp).mono fun _ h z => (h z).imp IsUnit.ne_zero IsUnit.ne_zero)
  have k := W.act_image_le hc (d := 0) (by rwa [sub_zero])
    (by intro i; fin_cases i <;> simpa using hb)
    LitMult.Adm.one (by intro i; fin_cases i; exact hx; exact hy) cover
  rw [sub_zero, W.act_one T.E hc, Ob.im_id] at k
  rw [Pen.row, map W T hb hc (x := x) (by simpa using hp.left),
    map W T hb hc (x := y) (by simpa using hp.right), add_sub_cancel_left]
  refine le_antisymm (Arr.im_le_full _) ?_
  rw [Arr.im_copair (by wt), Arr.im_neg]
  refine le_trans ?_ (k.trans ?_)
  · simp
  · refine Finset.sup_le (fun i _ => ?_)
    fin_cases i <;> simp

end

omit [T.Levels] [T.Laws] in
private lemma gen_rk (ha : A.PD s) :
    ((W.marker T s).gen.obj A).rk = (A.restr s).det :=
  W.r_horiz T.E ha

section
private lemma gen_ex (s) : (W.marker T s).gen.Ex := by
  have dm := Pen.pd_domain s
  refine Pen.ex_iff.mpr ⟨dm, gen_act W T s, ?_⟩
  intro A d x y ha hd h hp
  have hb := dm.add_step ha hd h
  have hc := dm.add_step hb hd h
  refine exAt (gen_act W T s) ha hb hc hp (mono W T hp ha hb)
    (epi W T hp ha hb hc (h.width hd)) ?_
  rw [gen_rk W T ha, gen_rk W T hb, gen_rk W T hc]
  exact det_step ha h

end

end OAI.NumberTheory.BSD.RADCOM.HFrame.MarkerProof

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open HFrame HFrame.MarkerProof LitMult Sheet Filter

variable (W : Coh) [W.Coords]
variable (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Levels] [T.Bridge] {x y : T.A}
variable {A B : HMat ℕ} {s : Finset ℕ}

public theorem eta_mark (ha : A.PD s) (hb : B.PD s) (hx : x ∈ T.H (B - A)) :
    W.η.arr (W.mark T A B x) = W.act T.E A B (T.baseMult (B - A) x) :=
  eta W T ha hb hx

variable [T.Laws]

public theorem marker_pd (s) : (W.marker T s).PD s where
  supp := rfl
  dom := rfl
  toEx := Pen.neutral_ex (fun _ ha => W.neutral_horiz T.E ha) (gen_ex W T s)
  toLinear := Pen.Bun.linear (fun _ ha => (W.neutral_horiz T.E ha).bundle) (gen_linear W T s)

public theorem marker_isOne : (W.marker T ∅).IsOne where
  supp := rfl
  dom := Pen.pdDom_empty
  obj := W.horiz_zero T.E
  toEx := (W.marker_pd T ∅).ex
  toLinear := (W.marker_pd T ∅).linear

public theorem marker_product {s t} (h : Disjoint s t) :
    (W.marker T (s ∪ t)).Product (W.marker T s) (W.marker T t) where
  supp := rfl
  disjoint := h
  dom := (Pen.hull_boxDom_pdDom h).symm
  mem ha hb := HMat.PD.add_union ha hb
  obj ha hb := W.horiz_add T.E ha hb h
  map := by
    intro A B C D x y ha hb hc hd hx hy
    rw [W.marker_map, W.marker_map, W.marker_map]
    have hs := HMat.PD.add_union ha hc
    have ht := HMat.PD.add_union hb hd
    apply (W.neutral_horiz T.E ht).bundle.ext (W.mark_on ..)
    · rw [W.horiz_add T.E ha hc h, W.horiz_add T.E hb hd h]
      wt
    · have hz := T.mul_mem hx hy
      have k := T.baseMult_mul hx hy
      rw [show B-A+(D-C) = B+D-(A+C) by abel] at hz k
      rw [W.η.arr_mulT, eta W T hs ht hz, eta W T ha hb hx, eta W T hc hd hy,
        ← W.act_tensor ha hb hc hd h (adm T ha hb hx) (adm T hc hd hy)]
      exact W.act_congr hs ht (adm T hs ht hz) k

omit [T.Laws] in
public theorem Map.arr_mark {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
    (ha : A.PD s) (hb : B.PD s) (hx : x ∈ T.H (B-A)) :
    F.c.arr (W.mark T A B x) = V.mark T A B x := by
  rw [Coh.mark, F.arr_lift (MarkerProof.integral W T ha hb hx), F.ob_horiz T.E ha,
    F.ob_horiz T.E hb, F.arr_act ha hb (adm T ha hb hx)]
  rfl

open CategoryTheory AG.Space Curve

omit [T.Laws] in
public theorem deck_mark {t : pt KB ⟶ T.E.world} (ha : A.PD s) (hb : B.PD s)
    (hx : x ∈ T.H (B-A)) (ht : IsOfFinAddOrder t) :
    W.deck T.E B t ⊚ W.mark T A B x = W.mark T A B x ⊚ W.deck T.E A t := by
  apply (bundle W T.E hb).ext (A := W.horiz T.E A) (by wt) (by wt)
  rwₒ [W.η.arr_compT, W.η.arr_compT, eta W T ha hb hx,
    deck_act W T.E ha hb (adm T ha hb hx) ht,
    W.act_congr ha hb ((adm T ha hb hx).deck ht)
      (LitMult.deck_baseMult T (hb.allowed.sub ha.allowed) hx ht)]

public theorem hpull_mark {t : Finset ℕ} {P : QMat ℕ ℕ}
    (ha : A.PD s) (hb : B.PD s) (hx : x ∈ T.H (B-A))
    (hp : P.Integral True color color) (h : s.card = t.card)
    (ha' : (A.pull P).PD t) (hb' : (B.pull P).PD t) :
    W.hpull T.E B P ⊚ W.mark T A B x =
      W.mark T (A.pull P) (B.pull P) (T.pull P x) ⊚ W.hpull T.E A P := by
  apply (bundle W T.E hb').ext (A := W.horiz T.E A) (by wt) (by wt)
  have hx' := T.pull_mem (hp.mono Color.intCoeff_subset) hx
  have k := T.baseMult_pull hp (hb.allowed.sub ha.allowed) hx
  rw [HMat.sub_pull] at hx' k
  rwₒ [W.η.arr_compT, W.η.arr_compT, eta W T ha hb hx, eta W T ha' hb' hx',
    hpull_act W T.E ha hb (adm T ha hb hx) hp h ha' hb',
    W.act_congr ha' hb' (adm T ha' hb' hx') k]

/-! ## Pullbacks and deck translations -/

public theorem hpull_comp (E : Curve) {A P Q} (hp : CanPull A P) (hq : CanPull (A.pull P) Q) :
    W.hpull E (A.pull P) Q ⊚ W.hpull E A P = W.hpull E A (P * Q) :=
  HFrame.hpull_comp W E hp hq

public theorem hpull_diagId (E : Curve) {s A} (ha : HMat.PD A s) :
    W.hpull E A (.diagId s) = (W.horiz E A).id :=
  HFrame.hpull_diagId W E ha

public theorem hpull_act {E : Curve} {s t A B} {P : QMat ℕ ℕ} {m : LitMult E}
    (ha : HMat.PD A s) (hb : HMat.PD B s) (hm : Adm (B - A) m)
    (hp : P.Integral True color color) (h : s.card = t.card)
    (ha' : (A.pull P).PD t) (hb' : (B.pull P).PD t) :
    W.η.arr (W.hpull E B P) ⊚ W.act E A B m =
      W.act E (A.pull P) (B.pull P) (LitMult.pull (B - A) P m) ⊚ W.η.arr (W.hpull E A P) :=
  HFrame.hpull_act W E ha hb hm hp h ha' hb'

public theorem deck_zero (E : Curve) {s A} (ha : HMat.PD A s) :
    W.deck E A 0 = (W.horiz E A).id :=
  HFrame.deck_zero W E ha

public theorem deck_add (E : Curve) {s A} {t u : pt KB ⟶ E.world} (ha : HMat.PD A s)
    (ht : IsOfFinAddOrder t) (hu : IsOfFinAddOrder u) :
    W.deck E A (t + u) = W.deck E A t ⊚ W.deck E A u :=
  HFrame.deck_add W E ha ht hu

public theorem deck_iso (E : Curve) {s A} {t : pt KB ⟶ E.world} (ha : HMat.PD A s)
    (ht : IsOfFinAddOrder t) : (W.deck E A t).Iso :=
  HFrame.deck_iso W E ha ht

public theorem deck_act {E : Curve} {s A B} {m : LitMult E} {t : pt KB ⟶ E.world}
    (ha : HMat.PD A s) (hb : HMat.PD B s) (hm : Adm (B - A) m) (ht : IsOfFinAddOrder t) :
    W.η.arr (W.deck E B t) ⊚ W.act E A B m =
      W.act E A B (LitMult.deck (B - A) t m) ⊚ W.η.arr (W.deck E A t) :=
  HFrame.deck_act W E ha hb hm ht

end OAI.NumberTheory.BSD.RADCOM.Coh
