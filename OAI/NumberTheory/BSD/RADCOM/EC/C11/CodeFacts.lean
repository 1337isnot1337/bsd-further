/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Code
import OAI.NumberTheory.BSD.RADCOM.EC.C11.PicDiv
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Sample
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Wide
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
import OAI.NumberTheory.BSD.RADCOM.EC.H.KoszulSections
import OAI.NumberTheory.BSD.RADCOM.EC.H.Zero
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Provider
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.RR

/-! Section and code facts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

section

variable {L : Line M} {d : ℤ}

lemma code_detect (h : IsTwist L d) {u} (hu : u ∈ code L)
    {S : Finset Γ} (hS : d < S.card) (hz : ∀ x ∈ S, u x = 0) : u = 0 := by
  obtain ⟨s,hs,rfl⟩ := mem_code.mp hu
  obtain ⟨_,ha⟩ := h.hasDiv
  have hd : Degree (.id KB) L d := ⟨_,ha⟩
  have e : (⟨s,hs⟩ : L.sects) = 0 :=
    hd.detect hS (funext fun x => by
      change s (value (tor x)) = 0
      rw [value_tor]; exact hz _ x.2)
  rw [show s = 0 from congrArg Subtype.val e, map_zero]

private lemma divide_divS {s : M.Fn} (hs : s ∈ L.sects) {D : Finset Γ}
    (hz : ∀ x ∈ D, evalT s x = 0) :
    ∃ a ∈ (L - divL D).sects, s = divS D * a := by
  simpa only [divL, divS, pointL_eq, pointS_eq, pow_one, one_smul] using
    Curve.divide_many_field torpt torpt_injective (fun _ => 1) D hs
      (fun _ hx => (Curve.van_one_iff_eval _ hs).mpr (hz _ hx))

lemma code_div (h : IsTwist L d) {D : Finset Γ} (hD : (D.card : ℤ) = d)
    {u} (hu : u ∈ code L) (hz : ∀ x, u x = 0 ↔ x ∈ D)
    {G : Line M} {v} (hv : v ∈ code (L+G)) (hzv : ∀ x ∈ D, v x = 0) :
    ∃ w ∈ code G, u * w = v := by
  obtain ⟨s,hs,rfl⟩ := mem_code.mp hu
  obtain ⟨t,ht,rfl⟩ := mem_code.mp hv
  obtain ⟨a,ha,rfl⟩ := divide_divS hs (fun _ => (hz _).mpr)
  obtain ⟨b,hb,rfl⟩ := divide_divS ht hzv
  have htw := h.sub (isTwist_divL D)
  rw [hD, sub_self] at htw
  have un : IsUnit a := htw.isUnit ha (by
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset D
    intro e
    exact hx ((hz x).mp (by rw [e, mul_zero, map_zero]; rfl)))
  have ha' : a ∈ (L+G-divL D-G).sects := by rwa [sub_right_comm, add_sub_cancel_right]
  obtain ⟨w,hw⟩ := (Line.Γequiv ha' un).surjective ⟨b,hb⟩
  refine ⟨_,evalT_mem w.property,?_⟩
  have : a * w.val = b := congrArg Subtype.val hw
  rw [← map_mul, mul_assoc, this]

end

lemma code_finite {L : Line M} {d} (h : IsTwist L d) : Module.Finite KB (code L) :=
  let := h.finite
  Module.Finite.of_surjective _ (evalTLin_surjective L)

lemma code_finrank {L : Line M} {d} (h : IsTwist L d) (hd : 0 < d) :
    Module.finrank KB (code L) = d.toNat :=
  (LinearEquiv.ofBijective _ (evalTLin_bijective L)).finrank_eq.symm.trans (h.finrank_sects hd)

lemma surf_finrank {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B) :
    Module.finrank KB (codeP L) = B.det.toNat :=
  (LinearEquiv.ofBijective _ (evalTsLin_bijective L)).finrank_eq.symm.trans
    (L.equivH0.finrank_eq.trans (h.pos hp).2)

lemma surf_pencil {H L : Line surf} {B} (h : IsMat (L - H) B) (hd : BinPos B)
    {p q s : surf.Fn} (hp : p ∈ H.sects) (hq : q ∈ H.sects) (hpq : IsCoprime p q)
    (hs : s ∈ (L + H).sects) : ∃ u ∈ L.sects, ∃ v ∈ L.sects, p * u + q * v = s :=
  Line.pencil_surj hp hq hpq ((h.pos hd).1 1 (by decide)) hs

lemma sect_ext {L : Line M} {s t : M.Fn} (hs : s ∈ L.sects) (ht : t ∈ L.sects)
    (h : evalT s = evalT t) : s = t := by
  have e : (⟨s,hs⟩ : L.sects) = ⟨t,ht⟩ := (evalTLin_bijective L).1 (Subtype.ext h)
  exact congrArg Subtype.val e

lemma code_ext {L : Line M} {d} (h : IsTwist L d)
    {u v} (hu : u ∈ code L) (hv : v ∈ code L)
    {S : Finset Γ} (hS : d < S.card) (he : ∀ x ∈ S, u x = v x) : u = v :=
  sub_eq_zero.mp (code_detect h ((code L).sub_mem hu hv) hS
    (fun x hx => sub_eq_zero.mpr (he x hx)))

lemma codeP_detect [Fintype I] {L : Line (mp I)} {B} (h : IsMat L B)
    {u} (hu : u ∈ codeP L) {S : I → Finset Γ}
    (hS : ∀ i, B i i < (S i).card) (hz : ∀ x, (∀ i, x i ∈ S i) → u x = 0) :
    u = 0 := by
  classical
  suffices hall : ∀ t : Finset I, ∀ x, (∀ i ∉ t, x i ∈ S i) → u x = 0 from
    funext fun x => hall Finset.univ x (by simp)
  intro t
  induction t using Finset.induction with
  | empty => simpa using hz
  | @insert i t _ ih =>
    intro x hx
    let a := Function.update x i 0
    let w : I → ℤ := Pi.single i 1
    have hpath : u ∘ pathT a w = 0 := by
      apply code_detect (h.pull_path a w) (codeP_path hu a w) (S := S i)
      · rw [qval_single]; exact hS i
      intro y hy
      apply ih
      intro j hj
      rcases eq_or_ne j i with rfl | hn
      · simpa [pathT, a, w] using hy
      · simpa [pathT, a, w, hn] using hx j (by simpa [hn] using hj)
    have hpt : pathT a w (x i) = x := by
      funext j
      rcases eq_or_ne j i with rfl | hn
      · simp [pathT, a, w]
      · simp [pathT, a, w, hn]
    rw [← hpt]
    exact congrFun hpath _

lemma surf_detect {L : Line surf} {B} (h : IsMat L B)
    {u} (hu : u ∈ codeP L)
    {S T : Finset Γ} (hS : B 0 0 < S.card) (hT : B 1 1 < T.card)
    (hz : ∀ x ∈ S, ∀ y ∈ T, u ![x,y] = 0) : u = 0 := by
  apply codeP_detect h hu (S := ![S,T])
  · intro i; fin_cases i
    · exact hS
    · exact hT
  intro x hx
  rw [show x = ![x 0,x 1] by funext i; fin_cases i <;> rfl]
  exact hz _ (hx 0) _ (hx 1)

lemma code_neg {L : Line M} {d} (h : IsTwist L d) (hd : d < 0) :
    code L = ⊥ :=
  eq_bot_iff.mpr fun _ hu => code_detect h hu (S := ∅) (by simpa using hd) (by simp)

lemma code_pencil {H L : Line M} {d} (h : IsTwist (L-H) d) (hd : 0 < d)
    {p q : M.Fn} (hp : p ∈ H.sects) (hq : q ∈ H.sects) (hpq : IsCoprime p q)
    {s} (hs : s ∈ code (L+H)) :
    ∃ u ∈ code L, ∃ v ∈ code L, evalT p * u + evalT q * v = s := by
  obtain ⟨s,hs',rfl⟩ := mem_code.mp hs
  obtain ⟨u,hu,v,hv,rfl⟩ := Line.pencil_surj hp hq hpq
    (h.hasDiv.choose_spec.acyclic hd 1 (by decide)) hs'
  exact ⟨_,evalT_mem hu,_,evalT_mem hv,by rw [map_add, map_mul, map_mul]⟩

lemma code_boost {L : Line M} {d} (h : IsTwist L d) (hd : 2 ≤ d) (S : Finset Γ) :
    ∃ D : Finset Γ, (D.card : ℤ) = d ∧ Disjoint D S ∧
      ∃ u ∈ code L, ∀ x, u x = 0 ↔ x ∈ D := by
  obtain ⟨D,hD,dis,s,hs,hz⟩ := h.boost hd S
  exact ⟨D,hD,dis,_,evalT_mem hs,hz⟩

end OAI.NumberTheory.BSD.RADCOM.C11EC
