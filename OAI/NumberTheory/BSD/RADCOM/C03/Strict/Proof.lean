/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Signature
import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Inverse
import OAI.NumberTheory.BSD.RADCOM.C03.Strict.RoofStrict
import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Adjust
import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Lift
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Replace
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

local instance (W : Coh) : Std W where
  sub t m b := b.of_mono t m
  faithful p b := b.ext ⟨rfl,rfl⟩ (by wt)
  plus _ _ := W.bundle_plus
  of_zero := W.bundle_of_full
  of_mul h := h.of_mul

namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] [D.RightExact] [D.Rectangle]

theorem present (R : Draft W D) (h : R.bridge.Monoidal) :
    Nonempty (Replacement W) := by
  choose l t g using R.exists_inverseLink
  let s : W.C.idMap.LiftData R.J := ⟨l, fun _ => t _⟩
  suffices z : R.GoodCounit s.compare from z.replacement h
  refine ⟨s.isIso_compare, s.monoidal_compare, fun A => ?_⟩
  rwₒ [s.compare_app]
  exact g A

end Draft

namespace New

variable (W : Coh)

def adjust : (W.η.comp (J W)).Section where
  l := bridge
  src _ := bridge_src _

theorem ob (X : (D W).Ob) : (adjust W).replace.ob X = (lab X).l.tgt := rfl

theorem arr (f : (D W).Arr) : (adjust W).replace.arr f = generic f := by
  rwₒ [(adjust W).replace_arr (by wt : f :ₒ f.src ⟶ f.tgt)]
  exact bridge_arr f

theorem eta_add : (adjust W).replace.StrictAdd where
  zero := (ob W _).trans generic_zero
  fst _ _ _ _ := by rw [arr, generic_fst, ob, ob]
  snd _ _ _ _ := by rw [arr, generic_snd, ob, ob]

def draft : Draft W (D W) where
  J := J W
  eta := (adjust W).replace
  eta_add := eta_add W
  eta_mul := (adjust W).strictMul bridge_one (fun _ _ _ _ => bridge_mul ..)
  bridge := (adjust W).compare
  bridge_iso := (adjust W).isIso_compare
  roof := roof
  roof_tgt := tgt_roof
  roof_src := roof_src
  roof_epi := roof_epi
  roof_id := roof_id _
  rename e b hi s := by
    rw [ob] at s
    simp only [arr]
    exact rename e b hi s
  compare i e := by
    rw [arr, ob] at e
    exact compare i e
  roof_mul := roof_mul _ _
  roof_plus := roof_add

theorem present : Nonempty (Replacement W) :=
  (draft W).present (adjust W).monoidal_compare

end New

namespace Adjustment

variable {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V)

def sec : P.c.Section where
  l := P.link
  src _ := P.src_link _

theorem eta_compare (A) : V.η.arr (P.sec.compare.app A) = P.i A := by
  rwₒ [P.sec.compare_app]
  change V.η.arr (P.link A).iso = _
  rw [(P.aligned_link A).eqn, src_link]

theorem ob (A) : P.sec.replace.ob A = (P.link A).tgt := rfl

theorem arr {A B} {f : W.C.Arr} (t : f :ₒ A ⟶ B) :
    P.sec.replace.arr f = (P.link A).arr (P.link B) f :=
  P.sec.replace_arr t (by wt) (by wt)

theorem eta_ob (A) : V.η.ob (P.sec.replace.ob A) = P.g.ob (W.η.ob A) := by
  rw [ob, (P.aligned_link A).tgt, src_link]

/-- The replacement lies over `g` and preserves roofs, hence is strict. -/
theorem roofMap : RoofMap P.sec.replace P.g where
  ob := P.eta_ob
  arr f := by
    rw [P.arr (by wt : f :ₒ f.src ⟶ f.tgt)]
    exact (P.aligned_link _).arr (P.aligned_link _) (by wt)
  unit := by
    have t := P.eta_ob 1
    have u := congrArg V.η.arr P.sec.monoidal_compare.unit
    apply (P.can.iso 1).epi.cancel (by wt) (by wt)
    rwₒ [V.η.arr_compT, P.eta_compare, ← P.can.unit] at u
    rwₒ [u, ← id_one, id_comp]
  split A B := by
    have t := P.eta_ob (A * B)
    have u : (P.i (A * B)).tgt =
        V.η.ob (P.sec.replace.ob A) * V.η.ob (P.sec.replace.ob B) := by
      rw [tgt_i, W.η.ob_mulT, P.g.ob_mulT, P.eta_ob, P.eta_ob]
    have s := congrArg V.η.arr (P.sec.monoidal_compare.split A B (by wt) (by wt))
    apply (P.can.iso (A * B)).epi.cancel (by wt) (by wt)
    rwₒ [V.η.arr_compT, V.η.arr_compT, V.η.arr_mulT, P.eta_compare, P.eta_compare,
      P.eta_compare, ← P.can.split] at s
    rwₒ [s, id_comp]
  bundle A := by rw [ob, ← P.link_bundle, src_link]
  roof A := by
    change P.sec.replace.arr (Strict.roof A) = Strict.roof _
    rw [P.arr (show Strict.roof A :ₒ (Strict.roof A).src ⟶ A from
      ⟨rfl, Strict.roof_tgt _⟩), ob]
    exact P.roof_link _

def adjusted : W.Map V where
  c := P.sec.replace
  g := P.g
  cs' := P.roofMap.strict
  rk := P.can.rk
  eta_ob := P.roofMap.ob
  eta_arr := P.roofMap.arr
  d A := by
    rw [ob, ← V.d_iso (P.link A).iso_on (P.link A).isIso, P.can.d, src_link]
  bundle := (P.roofMap.bundle _).mpr
  roof := P.roofMap.roof

theorem adjust :
    ∃ (F : W.Map V) (τ : P.c.Trans F.c), F.Over P.g ∧ τ.IsIso ∧ τ.Monoidal ∧
      ∀ A, V.η.arr (τ.app A) = P.i A := by
  refine ⟨P.adjusted, P.sec.compare, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    P.sec.isIso_compare, P.sec.monoidal_compare, P.eta_compare⟩

end Adjustment

end OAI.NumberTheory.BSD.RADCOM.Coh.SF

namespace OAI.NumberTheory.BSD.RADCOM.Coh

public theorem exists_replacement (W : Coh) : Nonempty (Replacement W) :=
  SF.New.present W

public theorem CanAdjust.exists_map
    {W V : Coh} [W.Strict] [V.Strict]
    {c : W.C.Map V.C} [c.Total] [c.PP] [c.Sym]
    {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
    {i : W.C.Ob → V.G.Arr} (h : CanAdjust c g i) :
    ∃ (F : W.Map V) (τ : c.Trans F.c), F.Over g ∧ τ.IsIso ∧ τ.Monoidal ∧
      ∀ A, V.η.arr (τ.app A) = i A :=
  SF.Adjustment.adjust ⟨_,_,_,h⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
