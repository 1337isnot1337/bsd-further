/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Kit
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Send
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PatchFactor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HFrame

open Sheet Filter Budget Mold LitMult

variable (W : Coh) [W.Coords] {E : Curve}
variable {A B : HMat ℕ} {s : Finset ℕ}
variable {p : Nat.Primes} {h : ℝ}

-- abbreviate the finite-level action matrix
private abbrev matrix (A B : HMat ℕ) (m : LitMult E) :=
  mat E A B (HFrame.mul m)

private lemma low_of_bound {X Y : Mold} {M : X.Mat Y} {c : ℝ} {v : Abs (some p)}
    (g : ∀ᶠ D in divFilter, ∀ i j, v.abs (M D i j) ≤ Real.exp (c * D^2)) :
    Low v c (entries M) := by
  intro ε he
  filter_upwards [g] with D gd
  rintro _ ⟨i, j, rfl⟩
  refine (gd i j).trans (Real.exp_le_exp.mpr ?_)
  rw [dsq, mul_comm c]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (sq_nonneg _)

variable {ι : Type} [Fintype ι] {d : HMat ℕ} {m : LitMult E}
  {c : ι → HMat ℕ} {t : ι → LitMult E}

private lemma approximate {v : Abs (some p)} (hp : E.Good p)
    (ha : A.PD s) (hd : (A-d).PD s) (hc : ∀ i, (A-c i).PD s)
    (hm : Runs E (A-d) A (HFrame.mul m)) (ht : ∀ i, Runs E (A-c i) A (HFrame.mul (t i)))
    (hv : ImgLEAt v h A d m c t) :
    ∃ C : ∀ i, (sh E (A-d)).Mat (sh E (A-c i)), (∀ i, Low v 0 (entries (C i))) ∧
      Low v (-h) (entries (matrix (A-d) A m - ∑ i, matrix (A-c i) A (t i) ⊚ₘ C i)) := by
  let f D := (fr E (A-d) D).sec
  let Q D j (g : ι → E.world.Fn) :=
    (∀ i, (E.dLine D (A-c i)).Small v (g i)) ∧
    (E.dLine D A).LE v (m D * f D j - ∑ i, t i D * g i) (Real.exp (-h * D^2))
  let g D j := Classical.epsilon (Q D j)
  have hg : ∀ᶠ D in divFilter, ∀ j, Q D j (g D j) := by
    filter_upwards [hv, frame_for E hd, frame_loss_good E hd hp v] with D hv fd ld j
    exact Classical.epsilon_spec (p := Q D j) (hv (f D j) ⟨fd.sec_mem j, ld.sec j⟩)
  let C (i) : (sh E (A-d)).Mat (sh E (A-c i)) := fun D =>
    Matrix.of fun k j => (fr E (A-c i) D).coord (g D j i) k
  refine ⟨C, fun i => low_of_bound ?_, low_of_bound ?_⟩
  · filter_upwards [hg, frame_loss_good E (hc i) hp v] with D hg l k j
    have hs := (hg j).1 i
    exact (l.coord hs.1 hs.2 k).trans (by simp)
  · filter_upwards [hg, frame_for E hd, eventually_all.mpr (fun i => frame_for E (hc i)),
      hm, eventually_all.mpr ht, frame_loss_good E ha hp v] with D hg fd fc hm ht l k j
    have hs := (hg j).1
    have he := (hg j).2
    have hmem : m D * f D j - ∑ i, t i D * g D j i ∈ (E.dLine D A).sects :=
      Submodule.sub_mem _ (hm _ (fd.sec_mem j))
        (Submodule.sum_mem _ (fun i _ => ht i _ (hs i).1))
    have hcomp (i) :
        (matrix (A-c i) A (t i) ⊚ₘ C i) D k j = (fr E A D).coord (t i D * g D j i) k :=
      congrFun ((fc i).mat_mulVec_coord (fr E A D) (HFrame.mul (t i) D) (hs i).1) k
    have hs := l.coord hmem he k
    rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, one_mul] at hs
    rw [Pi.sub_apply, Finset.sum_apply, Matrix.sub_apply, Matrix.sum_apply]
    simp_rw [hcomp]
    exact hs

private lemma loc (S : Zone p) (ha : A.PD s) (hb : B.PD s) (hm : Adm (B-A) m) :
    (matrix A B m).Local S 0 := by
  refine ⟨(valid_mul ha hb hm).ok.toGood, fun v _ => ?_⟩
  obtain ⟨x, h⟩ := hm
  have i := (bounds_mul ha hb h).2
  simpa [Bill.atRP_apply] using i.pays.low i.based v

private lemma special (p : Nat.Primes) (hh : 0 ≤ h)
    (ha : A.PD s) (hb : B.PD s) (hm : Adm (B-A) m) :
    (W.place p).Specializes h (W.horiz E A) (W.horiz E B) (W.act E A B m) (W.actAt E p h A B m) ∧
    ∀ S : Zone p, W.part S ((W.place p).red h (W.horiz E B)) (W.actAt E p h A B m).im =
      ((W.place p).redArr h (e W E B)).map (W.patch S h 0 (matrix A B m)).im := by
  have z := (valid_mul ha hb hm).ok
  have l := loc (⊤ : Zone p) ha hb hm
  have spec := W.specializes_patch_zero hh z l
  have a := g_iso W E ha
  have b := g_iso W E hb
  have sa := (W.place p).specializes_arr hh a.left a.right (e_on W E ha)
  have sb := (W.place p).specializes_arr hh b.left b.right (e_on W E hb)
  have iso := (W.place p).iso_redArr h (e_iso W E ha)
  have he := W.extended p
  have inv := sa.inv he a.iso iso
  have sp : (W.place p).Specializes h (W.horiz E A) (W.horiz E B) (W.act E A B m)
      ((W.place p).redArr h (e W E B) ⊚ W.patch (⊤ : Zone p) h 0 (matrix A B m) ⊚
        ((W.place p).redArr h (e W E A)).inv) := by
    rw [Coh.act, send]
    exact sb.comp (spec.comp inv he) he
  refine ⟨sp.specializable.specializes, fun S => ?_⟩
  rw [Coh.actAt, sp.shadow, Arr.im_comp, iso.inv.epi.im_comp,
    W.part_map S ((W.place p).local_red hh _) ((W.place p).local_red hh _) sb.on',
    W.patch_specializes_zero S z l spec, Arr.im_comp]
  · rfl
  · exact inv.on'.tgt.trans spec.on'.src.symm

private lemma imageAt {S : Zone p} (hp : E.Good p) (hh : 0 ≤ h)
    (ha : A.PD s) (hd : (A-d).PD s) (hc : ∀ i, (A-c i).PD s)
    (hm : Adm d m) (ht : ∀ i, Adm (c i) (t i))
    (hv : ∀ v ∈ S, ImgLEAt v h A d m c t) :
    W.part S ((W.place p).red h (W.horiz E A)) (W.actAt E p h (A-d) A m).im ≤
      Finset.univ.sup fun i => (W.actAt E p h (A-c i) A (t i)).im := by
  have hm : Adm (A-(A-d)) m := by rwa [sub_sub_cancel]
  have ht (i) : Adm (A-(A-c i)) (t i) := by rw [sub_sub_cancel]; exact ht i
  have hraw : (W.patch S h 0 (matrix (A-d) A m)).im ≤
      Finset.univ.sup fun i => (W.patch S h 0 (matrix (A-c i) A (t i))).im := by
    refine W.patch_im_le_sup hh (loc S hd ha hm) (fun i _ => loc S (hc i) ha (ht i)) ?_
    intro v hs
    obtain ⟨C, lo, err⟩ := approximate hp ha hd hc (valid_mul hd ha hm).run
      (fun i => (valid_mul (hc i) ha (ht i)).run) (hv v hs)
    rw [zero_sub]
    exact ⟨C, fun i _ => lo i, err⟩
  rw [(special W p hh hd ha hm).2]
  refine (Arr.map_mono _ hraw).trans ?_
  rw [Arr.map_finset_sup]
  refine Finset.sup_mono_fun (fun i _ => ?_)
  rw [← (special W p hh (hc i) ha (ht i)).2]
  exact W.part_le S ((W.place p).local_red hh _) _

private lemma act_hsend (W : Coh) [W.Coords] (E : Curve) (A B m) :
    W.act E A B m = W.hsend E A B (mul m) := rfl

end OAI.NumberTheory.BSD.RADCOM.HFrame

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Filter LitMult HFrame

variable (W : Coh) [W.Coords]

/-! ## Objects -/

public theorem neutral_horiz (E : Curve) {s A} (ha : HMat.PD A s) : W.Neutral (W.horiz E A) :=
  HFrame.neutral_horiz W E ha

public theorem r_horiz (E : Curve) {s A} (ha : HMat.PD A s) :
    W.r (W.horiz E A) = (A.restr s).det :=
  HFrame.r_horiz W E ha

public theorem colors_horiz (E : Curve) {s A} (ha : HMat.PD A s) :
    (W.horiz E A).Colors ((↑) '' (s : Set ℕ)) :=
  colors W E ha

public theorem horiz_zero (E : Curve) : W.horiz E 0 = 1 := HFrame.horiz_zero W E

public theorem horiz_axis (E : Curve) (i : ℕ) {q : ℚ} (hq : 0 < q) :
    W.horiz E (q • HMat.diagId {i}) = W.unary i q :=
  HFrame.horiz_axis W E i hq

public theorem horiz_add (E : Curve) {s t A B} (ha : HMat.PD A s) (hb : HMat.PD B t)
    (h : Disjoint s t) : W.horiz E (A + B) = W.horiz E A * W.horiz E B :=
  HFrame.horiz_add W E ha hb h

/-! ## Multiplication -/

public theorem act_congr {E : Curve} {s A B} {m n : LitMult E} (ha : HMat.PD A s)
    (hb : HMat.PD B s) (hm : Adm (B - A) m) (h : m =ᶠ[divFilter] n) :
    W.act E A B m = W.act E A B n := by
  rw [act_hsend, act_hsend]
  apply (valid_mul ha hb hm).send_congr W
  filter_upwards [h] with D h v _
  change m D * v = n D * v
  rw [h]

public theorem act_one (E : Curve) {s A} (ha : HMat.PD A s) :
    W.act E A A 1 = (W.η.ob (W.horiz E A)).id := by
  have h : HFrame.mul (1 : LitMult E) = fun _ => LinearMap.id :=
    funext fun _ => LinearMap.ext (fun _ => one_mul _)
  rw [act_hsend, h, send_id W E ha]

public theorem act_add {E : Curve} {s A B} {m n : LitMult E} (ha : HMat.PD A s)
    (hb : HMat.PD B s) (hm : Adm (B - A) m) (hn : Adm (B - A) n) :
    W.act E A B (m + n) = W.act E A B m + W.act E A B n := by
  have h : HFrame.mul (m + n) = HFrame.mul m + HFrame.mul n :=
    funext fun _ => LinearMap.ext (fun _ => add_mul ..)
  rw [act_hsend, act_hsend, act_hsend, h]
  exact (valid_mul ha hb hm).send_add W (valid_mul ha hb hn)

public theorem act_smul {E : Curve} (x : KB) {s A B} {m : LitMult E} (ha : HMat.PD A s)
    (hb : HMat.PD B s) (hm : Adm (B - A) m) :
    W.act E A B (x • m) = x • W.act E A B m := by
  have h : HFrame.mul (x • m) = x • HFrame.mul m :=
    funext fun D => LinearMap.ext (fun a => smul_mul_assoc x (m D) a)
  rw [act_hsend, act_hsend, h]
  exact (valid_mul ha hb hm).send_smul W x

public theorem act_comp {E : Curve} {s A B C} {m n : LitMult E} (ha : HMat.PD A s)
    (hb : HMat.PD B s) (hc : HMat.PD C s) (hm : Adm (B - A) m) (hn : Adm (C - B) n) :
    W.act E B C n ⊚ W.act E A B m = W.act E A C (n * m) := by
  have h : HFrame.mul (n * m) = HFrame.comp (HFrame.mul n) (HFrame.mul m) :=
    funext fun _ => LinearMap.ext (fun _ => mul_assoc ..)
  rw [act_hsend, act_hsend, act_hsend, h]
  exact (valid_mul hb hc hn).send_comp W (valid_mul ha hb hm)

public theorem act_tensor {E : Curve} {s t A B C D} {m n : LitMult E} (ha : HMat.PD A s)
    (hb : HMat.PD B s) (hc : HMat.PD C t) (hd : HMat.PD D t) (h : Disjoint s t)
    (hm : Adm (B - A) m) (hn : Adm (D - C) n) :
    W.act E (A + C) (B + D) (m * n) = W.act E A B m * W.act E C D n := by
  have hk : Adm (B + D - (A + C)) (m * n) := by
    rw [add_sub_add_comm]
    exact hm.mul hn
  exact (valid_mul (ha.add_union hc) (hb.add_union hd) hk).send_tensor W
    (valid_mul ha hb hm) (valid_mul hc hd hn) ha hc h hb hd h
    (.of_forall (fun _ _ _ _ _ => mul_mul_mul_comm ..))

public theorem integral_act {E : Curve} {s A B c} {m : LitMult E} (ha : HMat.PD A s)
    (hb : HMat.PD B s) (hm : Good (B - A) m c) :
    W.Integral (W.horiz E A) ((W.place none).shift c (W.horiz E B)) (W.act E A B m) :=
  (valid_mul ha hb hm.adm).integral W (bounds_mul ha hb hm).2

public theorem spec_act {E : Curve} (p : Nat.Primes) {h s A B} {m : LitMult E} (hh : 0 ≤ h)
    (ha : HMat.PD A s) (hb : HMat.PD B s) (hm : Adm (B - A) m) :
    (W.place p).Specializes h (W.horiz E A) (W.horiz E B)
      (W.act E A B m) (W.actAt E p h A B m) :=
  (special W p hh ha hb hm).1

/-! ## Image transfer -/

public theorem act_image_le {E : Curve} {ι : Type} [Fintype ι]
    {s} {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult E} {t : ι → LitMult E}
    (ha : A.PD s) (hd : (A - d).PD s) (he : ∀ i, (A - e i).PD s)
    (hm : Adm d m) (ht : ∀ i, Adm (e i) (t i)) (h : ImgLE A d m e t) :
    (W.act E (A - d) A m).im ≤ Finset.univ.sup fun i => (W.act E (A - e i) A (t i)).im :=
  send_image_le W (valid_mul' ha hd hm) (fun i => valid_mul' ha (he i) (ht i))
    (range_sup hd he h)

public theorem actAt_image_le {E : Curve} {ι : Type} [Fintype ι]
    {p : Nat.Primes} {h} {S : Zone p}
    {s} {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult E} {t : ι → LitMult E}
    (hp : E.Good p) (hh : 0 ≤ h) (ha : A.PD s) (hd : (A - d).PD s) (he : ∀ i, (A - e i).PD s)
    (hm : Adm d m) (ht : ∀ i, Adm (e i) (t i)) (hv : ∀ v ∈ S, ImgLEAt v h A d m e t) :
    W.part S ((W.place p).red h (W.horiz E A)) (W.actAt E p h (A - d) A m).im ≤
      Finset.univ.sup fun i => (W.actAt E p h (A - e i) A (t i)).im :=
  imageAt W hp hh ha hd he hm ht hv

/-! ## Compatibility with maps -/

variable {W} {V : Coh} [V.Coords] (F : W.Map V) [F.Coords]

public theorem Map.ob_horiz (E : Curve) {s A} (ha : HMat.PD A s) :
    F.c.ob (W.horiz E A) = V.horiz E A :=
  HFrame.ob_horiz E F ha

public theorem Map.arr_act {E : Curve} {s A B} {m : LitMult E} (ha : HMat.PD A s)
    (hb : HMat.PD B s) (hm : Adm (B - A) m) :
    F.g.arr (W.act E A B m) = V.act E A B m :=
  (valid_mul ha hb hm).arr_send F

end OAI.NumberTheory.BSD.RADCOM.Coh
