/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Reduction
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.WinSpec
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-! Dual local laws: reduction, bars, slices, parts and restriction. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] {h s : ℝ}
  {A B : W.C.Ob} {X Y : W.G.Back.Cut} {U V : W.C.Back.Cut} {f : W.C.Back.Arr}

/-! ### Reduction -/

private lemma tape_back (v : W.Place) (hh : 0 ≤ h) (hu : U ≤ (v.bred h A).full) :
    (v.tape h).back.full ⊛ U = U := by
  have k := v.killed_red hh A
  have e : v.tape h * v.red h A = v.red h A := k.red_eq
  rw [← perp_orth hu, ← perp_full_mul _ (orth_le ..), k.tape_mul (orth_le ..), e]

section Reduction
variable (v : W.Place) (hh : 0 ≤ h)
include hh

@[wt] theorem strict_bred (A : W.C.Ob) : W.bmass.Strict (v.bred h A).full :=
  (v.tor_red hh A).strict_back

theorem bmass_bred (a : W.Bundle A) : W.bmass (v.bred h A).full = v.weight * h * W.r A := by
  rw [bred, bmass_full_back, v.d_red hh a]

omit hh in
@[wt] theorem bred_mul (_ : 0 ≤ h) (A B : W.C.Ob) :
    v.bred h (A * B) = v.bred h A * v.bred h B := by
  rw [bred, bred, bred, ← Ob.back_mul, red_mul_red]

omit hh in
@[wt] theorem apart_bred (_ : 0 ≤ h) (ap : A.Apart B) : (v.bred h A).Apart (v.bred h B) := by
  rw [bred, bred, apart_back, Apart, ← redArr_swap, ap.swap, redArr_id, red_mul_red]

omit hh in
theorem bredArr_mul (_ : 0 ≤ h) (f g : W.C.Back.Arr) :
    v.bredArr h (f * g) = v.bredArr h f * v.bredArr h g := by
  rw [bredArr, bredArr, bredArr, Arr.front_mul, ← Arr.back_mul, redArr_mul_redArr]

theorem bredArr_local (rf : f :ₒ v.bred h A ⟶ v.bred h B) : v.bredArr h f = f := by
  rw [bredArr, (v.killed_red hh _).redArr_eq (v.killed_red hh _) rf.front_eq, Arr.back_front]

theorem rmul_full_bred (hu : U ≤ (v.bred h A).full) (B : W.C.Ob) :
    U ⊛ B.back.full = U ⊛ (v.bred h B).full := by
  have ap := (v.central_tape h (v.red h A)).back
  rw [bred_eq, ← full_rmul_full, ← rmul_assoc hu le_rfl le_rfl, ap.symm.rmul_comm hu le_rfl,
    tape_back v hh hu]

theorem full_bred_rmul (A : W.C.Ob) (hv : V ≤ (v.bred h B).full) :
    A.back.full ⊛ V = (v.bred h A).full ⊛ V := by
  have ap := (v.central_tape h A).back
  rw [bred_eq, ap.eq, ← full_rmul_full, rmul_assoc le_rfl le_rfl hv, tape_back v hh hv]

end Reduction

/-! ### Bar -/

namespace Extended
variable {v : W.Place} (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X)
include e hh x

theorem bmass_bar : W.bmass (v.bar h A X) = v.weight * h * len X := by
  rw [bmass_orth (bar_le ..), e.orth_bar hh x, v.d_red hh x.bundle,
    e.charge_spec hh x.host, x.len_orth, mul_sub, sub_sub_cancel]

private lemma bar_mono_arr (b : W.Bundle B) (hf : f :ₒ A.back ⟶ B.back) (m : f.Mono) :
    (v.bredArr h f).map (v.bar h A X) = v.bar h B ((W.Harr f).map X) := by
  have y : W.BHost B ((W.Harr f).map X) := by wt
  refine (v.strict_bred hh _).eq_of_eq (bar_le ..) (e.map_bar hh x y hf le_rfl) ?_
  rwₒ [W.bmass.map_mono_arr, e.bmass_bar hh x, e.bmass_bar hh y, (W.mono_Harr m).len_map]

omit [W.Strict] in
theorem bar_inf_le (y : W.BHost A Y) : v.bar h A (X ⊓ Y) ≤ v.bar h A X ⊓ v.bar h A Y :=
  le_inf (e.bar_mono hh x inf_le_left) (e.bar_mono hh y inf_le_right)

omit [W.Strict] in
theorem le_bar_sup (y : W.BHost A Y) : v.bar h A X ⊔ v.bar h A Y ≤ v.bar h A (X ⊔ Y) :=
  sup_le (e.bar_mono hh (by wt) le_sup_left) (e.bar_mono hh (by wt) le_sup_right)

theorem gap_bar_le (y : W.BHost A Y) :
    W.bmass.gap (v.bar h A X) (v.bar h A Y) ≤ v.weight * h * gap X Y := by
  have z := (v.strict_bred hh A).mono_le (by wt) (e.bar_inf_le hh x y)
  rwₒ [Charge.gap, gap, mul_sub, ← e.bmass_bar hh x, ← e.bmass_bar hh (A := A)]
  exact sub_le_sub_left z _

theorem map_bar_of_iso (b : W.Bundle B) (hf : f :ₒ A.back ⟶ B.back) (i : f.Iso) :
    (v.bredArr h f).map (v.bar h A X) = v.bar h B ((W.Harr f).map X) :=
  e.bar_mono_arr hh x b hf i.1

end Extended

namespace Normal
variable {v : W.Place} (n : v.Normal) (hh : 0 ≤ h)
include n hh

theorem bmass_bred (a : W.Bundle A) : W.bmass (v.bred h A).full = h * W.r A := by
  rw [v.bmass_bred hh a, n.one, one_mul]

theorem bmass_bar (x : W.BHost A X) : W.bmass (v.bar h A X) = h * len X := by
  rw [n.toExtended.bmass_bar hh x, n.one, one_mul]

theorem gap_bar_le (x : W.BHost A X) (y : W.BHost A Y) :
    W.bmass.gap (v.bar h A X) (v.bar h A Y) ≤ h * gap X Y := by
  simpa only [n.one, one_mul] using n.toExtended.gap_bar_le hh x y

end Normal

/-! ### Slice -/

private lemma tail_on' (v : W.Place) (s h A) :
    v.tail s h A :ₒ v.bred h A ⟶ v.bline s * v.bred (h-s) A := by
  have t := (v.up_on (h-s) h A).back
  rw [shift, Ob.back_mul, show h - s - h = -s by abel] at t
  exact t

section Slice
variable (v : W.Place) (hs : 0 ≤ s) (le : s ≤ h)

@[wt] theorem src_tail (_ : 0 ≤ s) (_ : s ≤ h) (A : W.C.Ob) : (v.tail s h A).src = v.bred h A :=
  (v.tail_on' ..).src

@[wt] theorem tgt_tail (_ : 0 ≤ s) (_ : s ≤ h) (A : W.C.Ob) :
    (v.tail s h A).tgt = v.bline s * v.bred (h-s) A :=
  (v.tail_on' ..).tgt

theorem tail_nat (_ : 0 ≤ s) (_ : s ≤ h) (hf : f :ₒ A.back ⟶ B.back) :
    v.tail s h B ⊚ v.bredArr h f = (v.bline s).id * v.bredArr (h-s) f ⊚ v.tail s h A := by
  rw [tail, bredArr, ← back_comp, ← v.up_redArr _ _ hf.front_eq, back_comp, tail, bredArr,
    shiftArr, Arr.back_mul, show h - s - h = -s by abel, back_id, bline]

theorem paste_mul_right (_ : 0 ≤ s) (_ : s ≤ h) (A B : W.C.Ob) :
    v.paste s h (A*B) = v.paste s h A * B.back.id := by
  rw [paste, down_mul, Arr.back_mul, back_id, paste]

theorem paste_mul_left (_ : 0 ≤ s) (_ : s ≤ h) (A B : W.C.Ob) :
    v.paste s h (A*B) = A.back.id * v.paste s h B := by
  rw [paste, mul_down, Arr.back_mul, back_id, paste]

@[wt] theorem mono_paste (_ : 0 ≤ s) (_ : s ≤ h) (A : W.C.Ob) : (v.paste s h A).Mono :=
  (mono_back _).mpr (v.epi_down ..)

include hs

theorem paste_comp {t : ℝ} (lt : s ≤ t) (le : t ≤ h) (A : W.C.Ob) :
    v.paste t h A ⊚ v.paste s t A = v.paste s h A := by
  rw [paste, paste, ← back_comp, v.down_down hs lt le, paste]

include le

@[wt] theorem src_paste (A : W.C.Ob) : (v.paste s h A).src = v.bred s A :=
  (v.down_on hs le A).back.src

@[wt] theorem tgt_paste (A : W.C.Ob) : (v.paste s h A).tgt = v.bred h A :=
  (v.down_on hs le A).back.tgt

theorem paste_nat (hf : f :ₒ A.back ⟶ B.back) :
    v.bredArr h f ⊚ v.paste s h A = v.paste s h B ⊚ v.bredArr s f := by
  rw [bredArr, paste, ← back_comp, v.down_redArr hs le hf.front_eq, back_comp, paste, bredArr]

theorem shortExact_paste (a : W.Bundle A) : ShortExact (v.paste s h A) (v.tail s h A) := by
  rw [paste, tail, shortExact_back]
  have t := v.shortExact_up_down (sub_nonneg.mpr le) (sub_le_self _ hs) a
  rwa [sub_sub_cancel] at t

@[wt] theorem epi_tail (a : W.Bundle A) : (v.tail s h A).Epi := (v.shortExact_paste hs le a).epi

end Slice

/-! ### Parts -/

section Parts
variable (v : W.Place)

omit [W.Strict]

private lemma map_tail' (s h A U) :
    (v.tail s h A).map U = (v.bline s).full ⊛ v.tailPart s h A U :=
  (v.bline_rmul_neg_rmul s (map_le_full ..)).symm

theorem frontPart_mono (s h : ℝ) (A : W.C.Ob) : Monotone (v.frontPart s h A) :=
  fun _ _ e => comap_mono _ e

theorem tailPart_mono (s h : ℝ) (A : W.C.Ob) : Monotone (v.tailPart s h A) :=
  fun _ _ e => rmul_mono le_rfl (map_mono _ e)

theorem tailPre_mono (s h : ℝ) (A : W.C.Ob) : Monotone (v.tailPre s h A) :=
  fun _ _ e => comap_mono _ (rmul_mono le_rfl e)

theorem map_frontPart (s h : ℝ) (A : W.C.Ob) (U : W.C.Back.Cut) :
    (v.paste s h A).map (v.frontPart s h A U) = (v.paste s h A).im ⊓ U :=
  map_comap ..

variable [W.Strict] (hs : 0 ≤ s) (le : s ≤ h)
include hs le

@[wt] theorem frontPart_le (A : W.C.Ob) (U : W.C.Back.Cut) :
    v.frontPart s h A U ≤ (v.bred s A).full := by unfold frontPart; wt

@[wt] theorem tailPart_le (A : W.C.Ob) (U : W.C.Back.Cut) :
    v.tailPart s h A U ≤ (v.bred (h-s) A).full := by unfold tailPart; wt

@[wt] theorem tailPre_le (A : W.C.Ob) (V : W.C.Back.Cut) :
    v.tailPre s h A V ≤ (v.bred h A).full := by unfold tailPre; wt

theorem tailPart_le_iff (hu : U ≤ (v.bred h A).full) (hv : V ≤ (v.bred (h-s) A).full) :
    v.tailPart s h A U ≤ V ↔ U ≤ v.tailPre s h A V := by
  rwₒ [tailPre, ← map_le_iff_le_comap]
  constructor
  · intro e
    rw [map_tail']
    exact rmul_mono le_rfl e
  · intro e
    exact le_trans (rmul_mono le_rfl e) (v.bline_neg_rmul_rmul s hv).le

theorem tailPart_map (hf : f :ₒ A.back ⟶ B.back) (U : W.C.Back.Cut) :
    v.tailPart s h B ((v.bredArr h f).map U) = (v.bredArr (h-s) f).map (v.tailPart s h A U) := by
  rwₒ [tailPart, ← map_comp, v.tail_nat hs le hf, map_comp, map_tail',
    (v.flat_bline s).map_full_rmul, v.bline_neg_rmul_rmul s (map_le_full ..)]

theorem tailPre_comap (hf : f :ₒ A.back ⟶ B.back) (hv : V ≤ (v.bred (h-s) B).full) :
    v.tailPre s h A ((v.bredArr (h-s) f).comap V) =
      (v.bredArr h f).comap (v.tailPre s h B V) := by
  rwₒ [tailPre, ← comap_full_rmul, ← comap_comp, ← v.tail_nat hs le hf, comap_comp, tailPre]

variable (a : W.Bundle A)
include a

theorem tailPre_tailPart (hu : U ≤ (v.bred h A).full) :
    v.tailPre s h A (v.tailPart s h A U) = (v.paste s h A).im ⊔ U := by
  rwₒ [tailPre, ← map_tail', comap_map, inf_of_le_left, (v.shortExact_paste hs le a).eq]

theorem tailPart_tailPre (hv : V ≤ (v.bred (h-s) A).full) :
    v.tailPart s h A (v.tailPre s h A V) = V := by
  rwₒ [tailPart, tailPre, (v.epi_tail hs le a).map_comap, v.bline_neg_rmul_rmul _ hv]

theorem bmass_split (hu : U ≤ (v.bred h A).full) :
    W.bmass (v.frontPart s h A U) + W.bmass (v.tailPart s h A U) = W.bmass U := by
  have hu' := v.tailPart_le hs le A U
  rwₒ [frontPart, W.bmass.comap_mono_arr, (v.shortExact_paste hs le a).eq,
    ← v.bmass_bline_rmul s (v.tor_red (sub_nonneg.mpr le) A) hu', ← map_tail',
    inf_comm, add_comm, W.bmass.map]

end Parts

/-! ### Restriction -/

namespace Extended
variable {v : W.Place} (e : v.Extended) (hs : 0 ≤ s) (le : s ≤ h) (x : W.BHost A X)
include e hs le x

theorem frontPart_bar : v.frontPart s h A (v.bar h A X) = v.bar s A X := by
  rw [frontPart, paste, bar, ← (v.down_on hs le A).perp_map, e.down_spec hs le x.host, bar]

theorem tailPart_bar : v.tailPart s h A (v.bar h A X) = v.bar (h-s) A X := by
  have hk := sub_nonneg.mpr le
  rw [tailPart, tail, bar, ← (v.up_on ..).perp_comap, (e.dom x.host).up_spec hk (sub_le_self _ hs),
    show h - s - h = -s by abel, shiftCut, shift, perp_full_mul _ (e.spec_le hk x.host)]
  exact v.bline_neg_rmul_rmul s (bar_le ..)

end Extended
end OAI.NumberTheory.BSD.RADCOM.Coh.Place
