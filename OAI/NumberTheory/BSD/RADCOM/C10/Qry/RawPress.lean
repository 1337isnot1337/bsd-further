/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Fresh
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.StarBasic
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Fits
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost
public import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Defs
import OAI.NumberTheory.BSD.RADCOM.HMat.HBlock

/-!
# Raw pressure

Before passing to equivalence by the probe link to old anchors,
keep the query concrete, allowing any overlap with the anchor support
of terms. Use raw pressure `s.R X q p t`, the PP rank prediction for
*this* query signal. `RawPress` laws will follow directly from the pressure
limit calculation; from them we will prove independence.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Filter Topology

variable {I J : Type}

/-- Column of limiting quaternions. -/
def sigCol [Finite I] (q : I → Signal) : QCol I :=
  .ofMatrix (Matrix.of fun i _ => (q i).q)

@[simp] theorem sigCol_apply [Finite I] (q : I → Signal) (i j) :
    sigCol q i j = (q i).q := rfl

theorem Ind.col_eq [Finite I] (v : Ind I) : v.col = sigCol v.ask := rfl

theorem sigCol_comp [Finite I] [Finite J] (q : J → Signal) (f : I → J) :
    sigCol (q ∘ f) = QMat.select f * sigCol q := by
  exact QMat.ext fun i j => by rw [QMat.select_mul_apply]; rfl

theorem sigCol_extend [Finite I] [Finite J] (f : I ↪ J)
    {q : I → Signal} {q' : J → Signal}
    (h : ∀ i, q' (f i) = q i) (h' : ∀ j ∉ Set.range f, q' j = 0) :
    sigCol q' = (QMat.select f).adj * sigCol q := by
  -- Projecting onto the range of f fixes the zero-extended signal.
  rw [← show q' ∘ f = q from funext h, sigCol_comp, ← QMat.mul_assoc,
    QMat.adj_mul_select f.injective (Set.finite_range f).coe_toFinset.symm, eq_comm,
    QMat.diagId_mul_eq_self]
  intro j k hj
  rw [Set.Finite.mem_toFinset]
  by_contra hn
  exact hj (by simp [h' j hn])

theorem Ind.col_map [Finite I] [Finite J] (v : Ind I) (f : I ↪ J) :
    (v.map f).col = (QMat.select f).adj * v.col :=
  sigCol_extend f (fun _ => f.injective.extend_apply ..)
    (fun _ hj => Function.extend_apply' _ _ _ hj)

namespace PinEmb

variable {K : Type} {P : Pins I} {Q : Pins J} [Finite I]

def noPin (Q : Pins J) (f : I ↪ J) : PinEmb (.empty I) Q :=
  ⟨f, show Empty ↪ Q.J from Function.Embedding.ofIsEmpty,
    QMat.ext fun _ j => Empty.elim j⟩

theorem sum_noPin [Finite K] {e : PinEmb P Q} {f : K ↪ J}
    (hs : Split e.anc f) (hp : Function.Surjective e.pin) :
    PinSum e (noPin Q f) :=
  ⟨hs, fun _ j => Empty.elim j, fun j => .inl (hp j)⟩

theorem sum_inl (P : Pins I) (J : Type) [Finite J] :
    PinSum (P.mapEmb (.inl : I ↪ I ⊕ J)) (noPin _ .inr) :=
  sum_noPin (Split.inl_inr ..) Function.surjective_id

end PinEmb

namespace Kit

theorem M_select (s : Kit) [Finite I] (X : HMat J) (f : I → J) (q : QCol I) :
    s.M (X.select f) q = s.M X ((QMat.select f).adj * q) := by
  unfold M; simp only [HMat.quad, qmat_simp, QMat.mul_assoc]

theorem M_nonneg (s : Kit) {X : HMat I} (hx : 0 ≤ X) (q : QCol I) :
    0 ≤ s.M X q :=
  mul_nonneg (Nat.cast_nonneg _) (HMat.quad_nonneg hx q)

section

variable (s : Kit) [Fintype I] {P : Pins I} {Y : s.N.Ob}

/-- Pressure for this query. Positive-width formula using PP rank. -/
def R (X : HMat I) (q : I → Signal) {ι : Type} [Fintype ι]
    (p : Pens ι (Term s P Y)) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    Classical.epsilon fun a =>
      ∀ (v : Ind I), v.ask = q → v.b = s.M X v.col + t →
        ∀ k lo, Fits lo p.w v.h → (s.star v k p lo).rk X = a

theorem R_zero (X : HMat I) (q : I → Signal) {ι : Type} [Fintype ι]
    (p : Pens ι (Term s P Y)) {t : ℝ} (ht : t ≤ 0) : s.R X q p t = 0 := ite_eq_left ht

end

/-- Raw pressure rules supplied by the limit calculation. -/
class RawPress (s : Kit) : Prop where
  star_raw {I ι : Type} [Fintype I] [Fintype ι] {P : Pins I} {Y : s.N.Ob} {X} (hx : P.Legal X)
      {v : Ind I} (p : Pens ι (Term s P Y)) {t : ℝ} (hb : v.b = s.M X v.col + t)
      {lo : ι → ℝ} (fit : Fits lo p.w v.h) (k : ℕ) :
    (s.star v k p lo).rk X = s.R X v.ask p t
  R_spectator {I J K ι : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype ι]
      {P : Pins I} {Q : Pins J} {T : Pins K} {e : PinEmb P T} {f : PinEmb Q T}
      (u : PinSum e f) {Y : s.N.Ob}
      {X} (hx : P.Legal X) {Z} (hz : Q.Legal Z) (q : K → Signal)
      {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    s.R (u.anc.block X Z) q (p.map (·.lift e)) t = s.R X (q ∘ e.anc) p t
  R_amp {I ι : Type} [Fintype I] [Fintype ι] {P : Pins I} {Y : s.N.Ob}
      {X} (hx : P.Legal X) (q) {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) (Z : s.N.Ob) :
    s.R X q (p.map (·.amp Z)) t = s.R X q p t * Z.rk
  R_scale {I ι : Type} [Fintype I] [Fintype ι] {P : Pins I} {Y : s.N.Ob}
      {X} (hx : P.Legal X) (q : I → Signal) {p : Pens ι (Term s P Y)} (hp : p.Nonneg)
      (t) {c : ℝ} (hc : 0 < c) :
    ∃ q', (∀ i, q i = 0 → q' i = 0) ∧ sigCol q' = c • sigCol q ∧
      s.R X q' (p.scale (c ^ 2)) (c ^ 2 * t) = c ^ 2 * s.R X q p t
  opt_R {I ι : Type} [Fintype I] [Fintype ι] {P : Pins I} {Y : s.N.Ob}
      {X} (hx : P.Legal X) (q) {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    ∃ (g : GapProfile (fun U : Term s P Y => U.rk X)) (d : ℝ), d ≤ 0 ∧
      s.R X q p t = d + g.payoff p t ∧
      ∀ {κ : Type} [Fintype κ] {p' : Pens κ (Term s P Y)}, p'.Nonneg →
        ∀ r : ℝ, d + g.payoff p' r ≤ s.R X q p' r

export RawPress (star_raw R_spectator R_amp R_scale opt_R)

variable {ι : Type} [Fintype ι] {s : Kit} [Fintype I] [Fintype J]
  {P : Pins I} {Q : Pins J} {Y : s.N.Ob} {X : HMat I} {t : ℝ}

theorem exists_raw_setting (q : I → Signal) {p : Pens ι (Term s P Y)} (hp : p.Nonneg)
    (hx : P.Legal X) (ht : 0 ≤ t) :
    ∃ v : Ind I, v.ask = q ∧ v.b = s.M X v.col + t ∧ ∃ lo, Fits lo p.w v.h := by
  have hb : 0 ≤ s.M X (sigCol q) + t := add_nonneg (s.M_nonneg hx.pos.nonneg _) ht
  exact ⟨⟨q, _, max _ p.mass, hb, le_max_left _ _⟩, rfl, rfl,
    Fits.pack hp (le_max_right _ _)⟩

variable [s.RawPress] [s.PPRank]

theorem R_nonneg (hx : P.Legal X) (q) {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    0 ≤ s.R X q p t := by
  rcases le_total t 0 with ht | ht
  · exact (s.R_zero X q p ht).ge
  obtain ⟨v, rfl, hb, lo, fit⟩ := exists_raw_setting q hp hx ht
  rw [← star_raw hx p hb fit 0]
  exact Term.rk_nonneg hx _

omit [s.PPRank] in
/-- With no penalties either block is a spectator. Compare to the same
unconstrained block instead of computing an absolute pressure. -/
theorem R_empty_transfer (hx : P.Legal X) {Z} (hz : (Pins.empty I).Legal Z) (q : I → Signal)
    (Y : s.N.Ob) (t : ℝ) :
    s.R X q (Pens.empty (L := Term s P Y)) t =
      s.R Z q (Pens.empty (L := Term s (.empty I) Y)) t := by
  have u := PinEmb.sum_inl P I
  have a := R_spectator u hx hz (Sum.elim q q) (p := Pens.empty (L := Term s P Y))
    (fun i => nomatch i) t
  have b := R_spectator u.symm hz hx (Sum.elim q q) (p := Pens.empty (L := Term s (.empty I) Y))
    (fun i => nomatch i) t
  refine a.symm.trans (Eq.trans ?_ b)
  rw [Split.block, Split.block, add_comm]
  congr 1
  exact Pens.ext rfl (Subsingleton.elim _ _)

omit [s.PPRank] in
private theorem rk_session (hx : P.Legal X) {Z} (hz : (Pins.empty I).Legal Z)
    (v : Ind I) (k : ℕ) (Y : s.N.Ob) :
    (s.session P v k Y).rk X =
      s.R Z v.ask (Pens.empty (L := Term s (.empty I) Y)) (v.b - s.M X v.col) := by
  have hb : v.b = s.M X v.col + (v.b - s.M X v.col) := by ring
  rw [← R_empty_transfer hx hz, ← star_raw hx _ hb (Fits.empty (lo := 0)) k, star,
    Finset.univ_eq_empty, Finset.inf_empty, inf_top_eq]

theorem R_lift [s.PPLaw] [s.PlugLaw] {X' : HMat J} (hx : Q.Legal X')
    {e : PinEmb P Q} (he : e.Free) {q : I → Signal} {q' : J → Signal}
    (h : ∀ i, q' (e.anc i) = q i) (h' : ∀ j ∉ Set.range e.anc, q' j = 0)
    {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    s.R X' q' (p.map (·.lift e)) t = s.R (X'.select e.anc) q p t := by
  rcases le_total t 0 with ht | ht
  · rw [R_zero _ _ _ _ ht, R_zero _ _ _ _ ht]
  obtain ⟨v, rfl, hb, lo, fit⟩ := exists_raw_setting q hp (hx.select e) ht
  have hb' : (v.map e.anc).b = s.M X' (v.map e.anc).col + t := by
    rw [Ind.col_map, ← M_select, ← hb]
    rfl
  have heq : q' = (v.map e.anc).ask := by
    ext1 j
    by_cases hj : j ∈ Set.range e.anc
    · obtain ⟨i, rfl⟩ := hj
      rw [h]
      exact (e.anc.injective.extend_apply ..).symm
    · rw [h' j hj]
      exact (Function.extend_apply' v.ask (0 : J → Signal) _ hj).symm
  rw [← star_raw (hx.select e) p hb fit 0, ← Term.rk_lift hx he, lift_star, Term.rk_cast,
    star_raw hx _ hb' fit, heq]

omit [s.RawPress] [s.PPRank] in
private theorem star_lift_factor (e : PinEmb P Q) (v : Ind J) (k)
    (p : Pens ι (Term s P Y)) (lo) :
    ∃ U : Term s P (Y * s.full v k),
      s.star v k (p.map (·.lift e)) lo = s.session Q v k Y ⊓ U.lift e := by
  refine ⟨Finset.univ.inf (fun i : ι => ?_), ?_⟩
  · exact ((p.tgt i).amp (s.window v k (lo i) (lo i + p.w i))).comap _
      (Y.id * s.project v k (lo i) (lo i + p.w i))
  · rw [Finset.apply_inf_eq_inf_comp (fun U : Term s P (Y * s.full v k) => U.lift e)
      (Term.lift_inf e) (Term.lift_top e)]
    rfl

variable [s.PPLL]

private theorem rk_star_lift_eq {X₁ X₂ : HMat J} (hx₁ : Q.Legal X₁) (hx₂ : Q.Legal X₂)
    {e : PinEmb P Q} (he : e.Free) (v : Ind J)
    (heq : X₁.select e.anc = X₂.select e.anc)
    (dom : ∀ r : ℝ, 0 < r → ∃ Z : HMat J, X₁ ≤ Z ∧ X₂ ≤ Z ∧
      Z.select e.anc = X₂.select e.anc + r • (1 : HMat I) ∧
      s.M Z v.col = s.M X₁ v.col ∧ s.M Z v.col = s.M X₂ v.col)
    (p : Pens ι (Term s P Y)) (lo) :
    (s.star v 0 (p.map (·.lift e)) lo).rk X₁ = (s.star v 0 (p.map (·.lift e)) lo).rk X₂ := by
  obtain ⟨U, h⟩ := star_lift_factor e v 0 p lo
  rw [h]
  let V := s.session Q v 0 Y
  let W := U.lift e
  have ht : Tendsto (fun r : ℝ => W.rk X₂ - U.rk (X₂.select e.anc + r • (1 : HMat I)))
      (𝓝[>] 0) (𝓝 0) := by
    rw [show W.rk X₂ = U.rk (X₂.select e.anc) by exact Term.rk_lift hx₂ he U]
    nth_rw 3 [← sub_self (U.rk (X₂.select e.anc))]
    apply tendsto_const_nhds.sub
    apply (U.continuousAt_rk (hx₂.select e)).tendsto.comp (g := _) (f := fun r => X₂.select e.anc + r • 1)
    have hc : Continuous (fun r : ℝ => X₂.select e.anc + r • 1) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

  suffices |(V ⊓ W).rk X₁ - (V ⊓ W).rk X₂| ≤ (0 : ℝ) by
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨Z, h₁, h₂, hZ, hm₁, hm₂⟩ := dom r hr
  have hz := hx₁.mono h₁
  rw [← hZ, ← Term.rk_lift hz he]
  have hw : W.rk X₁ = W.rk X₂ := by
    dsimp [W]
    rw [Term.rk_lift hx₁ he, Term.rk_lift hx₂ he, heq]
  have mono X (hx : Q.Legal X) (hle : X ≤ Z) (hm : s.M Z v.col = s.M X v.col) :
      0 ≤ (V ⊓ W).rk X - (V ⊓ W).rk Z ∧
      (V ⊓ W).rk X - (V ⊓ W).rk Z ≤ W.rk X - W.rk Z := by
    have hv : V.rk Z = V.rk X := by
      have h₀ := hx.select (PinEmb.noPin Q (.refl J))
      rw [rk_session hz h₀, rk_session hx h₀, hm]
    constructor
    · exact sub_nonneg.mpr ((V ⊓ W).antitoneOn_rk hx hz hle)
    · have := (V ⊔ W).antitoneOn_rk hx hz hle
      linarith [Term.rk_val hx V W, Term.rk_val hz V W]
  obtain ⟨a,b⟩ := mono X₁ hx₁ h₁ hm₁
  obtain ⟨c,d⟩ := mono X₂ hx₂ h₂ hm₂
  change _ ≤ W.rk X₂ - W.rk Z
  rw [abs_le]
  constructor <;> linarith

/-- Comparing covariances. The limiting query column vanishes on old anchors;
and change covariance only on cross terms, preserving the probe link. -/
theorem R_cross {X₁ X₂ : HMat J} (hx₁ : Q.Legal X₁) (hx₂ : Q.Legal X₂)
    {e : PinEmb P Q} (he : e.Free) {q : J → Signal} (B : QMat I J)
    (hz : QMat.select e.anc * sigCol q = 0)
    (hB : B * (QMat.select e.anc).adj = 0)
    (hlink : B * sigCol q = 0)
    (hd : X₁.mat - X₂.mat = (QMat.select e.anc).adj * B + B.adj * QMat.select e.anc)
    {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    s.R X₁ q (p.map (·.lift e)) t = s.R X₂ q (p.map (·.lift e)) t := by
  rcases le_total t 0 with ht | ht
  · rw [R_zero _ _ _ _ ht, R_zero _ _ _ _ ht]
  have hp' : (p.map (·.lift e)).Nonneg := hp
  obtain ⟨v, rfl, hb, lo, fit⟩ := exists_raw_setting q hp' hx₂ ht
  rw [← Ind.col_eq] at hz hlink
  have hd' := sub_eq_iff_eq_add'.mp hd
  have hBa : QMat.select e.anc * B.adj = 0 := by
    simpa [qmat_simp] using congrArg QMat.adj hB
  have hm : s.M X₁ v.col = s.M X₂ v.col := by
    rw [M, M]; simp only [HMat.quad, hd', qmat_simp, QMat.mul_assoc, hz, hlink]
  have heq : X₁.select e.anc = X₂.select e.anc := by
    apply HMat.ext
    simp only [qmat_simp, hd', QMat.mul_assoc, hB, QMat.mul_assoc_of_eq hBa]
  rw [← star_raw hx₂ _ hb fit 0, ← star_raw hx₁ _ (hb.trans (by rw [hm])) fit 0]
  refine rk_star_lift_eq hx₁ hx₂ he v heq ?_ p lo
  intro r hr
  let Z := X₂ + r • (QMat.select e.anc).sq + r⁻¹ • B.sq
  have hzm : s.M Z v.col = s.M X₂ v.col := by
    unfold M Z
    simp only [HMat.quad, qmat_simp, QMat.mul_assoc, hz, hlink]
  refine ⟨Z, ?_, ?_, ?_, hzm.trans hm.symm, hzm⟩
  · have : Z - X₁ = r⁻¹ • (r • QMat.select e.anc - B).sq := by
      unfold Z
      apply HMat.ext
      simp only [qmat_simp, hd', inv_mul_cancel₀ hr.ne', inv_mul_cancel_left₀ hr.ne']
      abel
    rw [← sub_nonneg, this]
    exact smul_nonneg (inv_pos.mpr hr).le (QMat.sq_nonneg _)
  · exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (smul_nonneg hr.le (QMat.sq_nonneg _)))
      (smul_nonneg (inv_pos.mpr hr).le (QMat.sq_nonneg _))
  · unfold Z
    apply HMat.ext
    simp only [qmat_simp, QMat.mul_assoc, QMat.select_mul_adj e.anc.injective,
      QMat.mul_assoc_of_eq hBa]

end Kit
end OAI.NumberTheory.BSD.RADCOM.C10
