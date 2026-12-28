/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Geometric
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Ribbon

/-!
# Identification of the central relation from pairwise incidence

Write each arrow below for its sum with the identity of X.
Pull the positive cut back along a to α and push it forward along f to Γ.
Push the negative cut forward along b to β. Incidence gives g(Γ) ≤ β.

Rank-nullity gives len Γ ≥ rk Y. The monomorphism g preserves length,
so incidence gives len Γ ≤ len β = rk X = rk Y. In a ranked sheet
the two bounds force ker f ≤ α and g(Γ) = β. Thus Γ is independent
of the positive direction and we can transport both degree bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
namespace Ribbon
variable {C : Sheet} [C.Length] {S : Shell C}

structure Patch (R : Ribbon C S.F) (d : Chart S ℝ) (X : S.F)
    (RP RN : Bool → C.Cut) : Prop where
  law : d.Law
  exact : R.Exact d
  ok : S.Ok X
  rank : (S.η R.Y).rk = (S.η X).rk
  pos (p) : Lace.Pos (S.η (R.P p)) (S.η X) (R.a p).im (RP p)
  neg (n) : Lace.Neg (S.η (R.N n)) (S.η X) (R.b n).ker (RN n)
  link (p n) : Lace.Link (S.η X) (R.c p n) (RP p) (RN n)
  regP (p) : d.Reg (S.plus (R.P p) X) (RP p)
  regN (n) : d.Reg (S.plus (R.N n) X) (RN n)
  degP (p) : 0 ≤ d.deg (S.plus (R.P p) X) (RP p)
  degN (n) : 0 ≤ d.deg (S.plus (R.N n) X) (RN n)

section Ops
-- Avoid inferring shell from R.X.
variable {F : Type 1} (R : Ribbon C F)

def posBackward (X : C.Ob) (RP : Bool → C.Cut) (p : Bool) : C.Cut :=
  (R.a p ⊞ X.id).comap (RP p)

def negForward (X : C.Ob) (RN : Bool → C.Cut) (n : Bool) : C.Cut :=
  (R.b n ⊞ X.id).map (RN n)

def central (X : C.Ob) (RP : Bool → C.Cut) (p : Bool) : C.Cut :=
  (R.f p ⊞ X.id).map (R.posBackward X RP p)

end Ops

namespace Patch
variable {R : Ribbon C S.F} {d : Chart S ℝ} {X : S.F}
  {RP RN : Bool → C.Cut}
  (h : R.Patch d X RP RN) (p n : Bool)

local notation "x" => S.η X
local notation "α" => R.posBackward x RP
local notation "β" => R.negForward x RN
local notation "Γ" => R.central x RP

include h

private theorem map_a : (R.a p ⊞ (x).id).map (α p) = RP p := by
  apply Arr.map_comap_of_le
  rw [Arr.im_plus, (h.exact.tight_a p).on.tgt, Ob.im_id, Ob.tgt_id, Ob.box_full_right]
  exact (Arr.map_le_iff_le_comap (h.pos p).host).mp (h.pos p).map

private theorem ker_b : (R.b n ⊞ (x).id).ker ≤ RN n := by
  rw [Arr.ker_plus, (h.exact.tight_b n).on.src, Ob.src_id, (x).mono_id.ker, Ob.box_bot_right]
  exact (h.neg n).map

private theorem tight {A B} {f : C.Arr} (hf : d.Tight A B f) :
    d.Tight (S.plus A X) (S.plus B X) (f ⊞ (x).id) :=
  hf.plus h.law (h.law.isom_id h.ok).toTight

theorem reg_a : d.Reg (S.plus (R.S p) X) (α p) :=
  (h.tight (h.exact.tight_a p)).comap h.law (h.regP p)

theorem reg : d.Reg (S.plus R.Y X) (Γ p) :=
  (h.tight (h.exact.tight_f p)).map h.law (h.reg_a p)

theorem link_g : Lace.Link x (R.g n) (Γ p) (β n) := by
  have aux {A B D} {f g : C.Arr} (hg : g :ₒ B ⟶ D) (hf : f :ₒ A ⟶ B) (U : C.Cut) :
      ((g ⊚ f) ⊞ (x).id).map U = (g ⊞ (x).id).map ((f ⊞ (x).id).map U) := by
    rw [← Arr.map_comp, Arr.plus_comp_plus (hf.tgt.trans hg.src.symm), Arr.id_comp] <;> rfl
  have ha := (h.exact.tight_a p).on
  have hc := h.exact.on_c p n
  rw [Lace.Link, central, ← aux (h.exact.tight_g n).on (h.exact.tight_f p).on,
    h.exact.eq, aux (h.exact.tight_b n).on (hc.comp ha), aux hc ha, h.map_a p]
  exact Arr.map_mono _ (h.link p n)

private theorem host_a : α p ≤ (R.f p ⊞ (x).id).src.full := by
  rw [(h.tight (h.exact.tight_f p)).on.src]
  exact h.law.le (h.reg_a p)

private theorem host : Γ p ≤ (R.g n ⊞ (x).id).src.full := by
  rw [(h.tight (h.exact.tight_g n)).on.src]
  exact h.law.le (h.reg p)

omit h in
private theorem len_ker (f : C.Arr) :
    len (f ⊞ (x).id).ker = len f.ker := by
  rw [Arr.ker_plus, (x).mono_id.ker, Ob.len_box f.ker_le_full bot_le, Cut.len_bot, add_zero]

/-- The pullback α has length equal to the rank of the source of f.
Its image loses the length of α ∩ ker f. The rank drops by the length
of the whole kernel. -/
private theorem balance :
    len (Γ p) + len (α p ⊓ (R.f p ⊞ (x).id).ker) = (x).rk + len (R.f p ⊞ (x).id).ker := by
  have ha := (h.exact.tight_a p).on
  have hf := (h.exact.tight_f p).on
  have ma := (h.exact.mono_a p).plus (x).mono_id
  have host : α p ≤ (R.a p ⊞ (x).id).src.full := Arr.comap_le_full _ _
  calc
    _ = len (α p) := (R.f p ⊞ (x).id).len_map_add (h.host_a p)
    _ = len (RP p) := by rw [← h.map_a p, ma.len_map host]
    _ = (S.η (R.S p)).rk := by rw [(h.pos p).len, Arr.len_im, (h.exact.mono_a p).len_eq, ha.src]
    _ = _ := by
      rw [len_ker, ← h.rank, ← hf.tgt, ← (h.exact.epi_f p).len_eq, Arr.len_add_ker, hf.src]

private theorem len_b : len (β n) = (x).rk := by
  have host : RN n ≤ (R.b n ⊞ (x).id).src.full := by
    rw [(h.tight (h.exact.tight_b n)).on.src]
    exact h.law.le (h.regN n)
  have e := (R.b n ⊞ (x).id).len_map_add host
  rw [inf_eq_right.mpr (h.ker_b n), len_ker, (h.neg n).len] at e
  exact add_right_cancel e

private theorem len_g : len ((R.g n ⊞ (x).id).map (Γ p)) = len (Γ p) :=
  ((h.exact.mono_g n).plus (x).mono_id).len_map (h.host p n)

theorem len_central : len (Γ p) = (x).rk := by
  apply le_antisymm
  · rw [← h.len_g p false, ← h.len_b false]
    exact len_mono (h.link_g p false)
  · exact (add_le_add_iff_right _).mp
      ((h.balance p).ge.trans (add_le_add le_rfl (len_mono inf_le_right)))

variable [C.Ranked]

private theorem ker_f : (R.f p ⊞ (x).id).ker ≤ α p := by
  have e := h.balance p
  rw [h.len_central p] at e
  exact inf_eq_right.mp (eq_of_len inf_le_right (add_left_cancel e).ge)

private theorem map_g : (R.g n ⊞ (x).id).map (Γ p) = β n := by
  apply eq_of_len (h.link_g p n)
  rw [h.len_g p n, h.len_central, h.len_b]

theorem central_eq : Γ false = Γ p := by
  have mg := (h.exact.mono_g false).plus (x).mono_id
  apply (mg.map_inj (h.host false false) (h.host p false)).mp
  rw [h.map_g, h.map_g]

omit h [C.Ranked] [C.Length] in
private theorem ker_comap {A B} {f : C.Arr} (hf : f :ₒ A ⟶ B) (V : C.Cut) :
    Lace.ker A x ((f ⊞ (x).id).comap V) = Lace.ker B x V := by
  rw [Lace.ker, ← Arr.comap_comp, Arr.plus_inr hf.src (x).src_id, hf.tgt]
  · simp [Lace.ker]
  · simp [hf.src]

theorem ker_eq :
    Lace.ker (S.η R.Y) x (Γ p) = Lace.ker (S.η (R.P p)) x (RP p) := by
  rw [← ker_comap (h.exact.tight_f p).on, central, Arr.comap_map_of_le (h.ker_f p) (h.host_a p)]
  exact ker_comap (h.exact.tight_a p).on _

omit h [C.Ranked] [C.Length] in
private theorem ran_map {A B} {f : C.Arr} (hf : f :ₒ A ⟶ B) (U : C.Cut) :
    Lace.ran B x ((f ⊞ (x).id).map U) = Lace.ran A x U := by
  rw [Lace.ran, Lace.ran, ← Arr.map_comp, Arr.snd_plus hf.tgt (x).tgt_id, hf.src]
  simp

omit [C.Ranked] in
theorem ran_eq :
    Lace.ran (S.η R.Y) x (Γ p) = Lace.ran (S.η (R.P p)) x (RP p) := by
  rw [central, ran_map (h.exact.tight_f p).on, ← h.map_a p, ran_map (h.exact.tight_a p).on]

omit [C.Ranked] in
private theorem deg_map {A B} {f : C.Arr} (hf : d.Tight A B f) {U : C.Cut}
    (hu : d.Reg (S.plus A X) U) (hk : (f ⊞ (x).id).ker ≤ U) :
    d.deg (S.plus B X) ((f ⊞ (x).id).map U) = d.deg (S.plus A X) U - d.deg A f.ker := by
  rw [(h.tight hf).deg_map h.law hu hk, Arr.ker_plus, hf.on.src, Ob.src_id, (x).mono_id.ker,
    h.law.deg_box (hf.ker h.law) (h.law.bot h.ok), h.law.deg_bot h.ok, add_zero]

theorem pos_bound (hp : d.deg (R.P p) (R.a p).im = 0) :
    d.d R.Y ≤ d.deg (S.plus R.Y X) (Γ false) := by
  have ha := h.exact.tight_a p
  have hf := h.exact.tight_f p
  have e := (h.tight ha).deg_map_mono h.law ((h.exact.mono_a p).plus (x).mono_id) (h.reg_a p)
  rw [h.map_a] at e
  rw [ha.deg_im_mono h.law (h.exact.mono_a p)] at hp
  rw [h.central_eq p, central, h.deg_map hf (h.reg_a p) (h.ker_f p), ← e,
    hf.deg_ker_epi (h.exact.epi_f p), hp, zero_sub, sub_neg_eq_add]
  exact le_add_of_nonneg_left (h.degP p)

theorem neg_bound (hn : d.deg (R.N n) (R.b n).ker = 0) :
    0 ≤ d.deg (S.plus R.Y X) (Γ false) := by
  have hg := h.tight (h.exact.tight_g n)
  rw [← hg.deg_map_mono h.law ((h.exact.mono_g n).plus (x).mono_id) (h.reg false),
    h.map_g, negForward, h.deg_map (h.exact.tight_b n) (h.regN n) (h.ker_b n), hn, sub_zero]
  exact h.degN n

end Patch
end Ribbon
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
