/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Mint
public import OAI.NumberTheory.RankCircuits.XL.Seed.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Dance Filter

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {S : Finset Nat.Primes} (b : Breath L S)

def Token.lift (i : K →+* L) : Token K →+ Token L :=
  MonoidHom.toAdditive (Units.map i.toMonoidHom)

omit [NumberField K] [NumberField L] in
lemma Token.lift_raw (i : K →+* L) (x : Token K) : raw (x.lift i) = i x.raw := rfl

namespace Cover
variable {i : K →+* L} {Q : Subgroup (Deck L)} (h : Cover i Q)

omit [NumberField K] in
lemma secure (h : Cover i Q) (x : Token K) (hx : x.lift i ∈ b.U) :
    (⟨x.lift i,hx⟩ : b.U) ∈ b.action.fixed Q :=
  fun g hg ↦ Subtype.ext (Token.ext (h.fix g hg x.raw))

variable (σ : b.action.Plus Q →+ faces.Plus Q)

def signet (h : Cover i Q) (σ : b.action.Plus Q →+ faces.Plus Q) :
    D K →+ b.Mint Q σ :=
  (b.coin Q σ).comp ((tracks.plus Q).comp
    (((fly i).codRestrict (tracks.fixed Q) (h.fly_fixed)).comp (lay S)))

lemma signet_zero (J : D K) :
    h.signet b σ J = 0 ↔
      ∃ x : b.action.fixed Q, σ (b.action.plus Q x) = 0 ∧
        fly i (lay S J) - b.ink x.val ∈ (tracks.sweep Q).range := by
  let w : tracks.fixed Q := ⟨_,h.fly_fixed (lay S J)⟩
  change b.coin Q σ (tracks.plus Q w) = 0 ↔ _
  rw [b.coin_zero]
  have e (x) : b.high Q (b.action.plus Q x) = tracks.plus Q w ↔
      fly i (lay S J) - b.ink x.val ∈ (tracks.sweep Q).range := by
    rw [eq_comm,b.high_plus,← sub_eq_zero,← map_sub,plus_zero]; rfl
  constructor
  · rintro ⟨a,ha,ea⟩
    obtain ⟨x,rfl⟩ := b.action.plus_surj Q a
    exact ⟨x,ha,(e x).mp ea⟩
  · rintro ⟨x,hx,ex⟩; exact ⟨_,hx,(e x).mpr ex⟩

lemma signet_onto (a) : ∃ J, Away (over K S) J ∧ h.signet b σ J = a := by
  obtain ⟨z,rfl⟩ : ∃ z, b.coin Q σ z = a := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨x,rfl⟩ := tracks.plus_surj Q z
  obtain ⟨J,e⟩ := h.descend _ x.prop
  exact ⟨J.val,J.prop,congrArg (b.coin Q σ) (congrArg (tracks.plus Q)
    (Subtype.ext (show fly i (lay S _) = _ by rwa [lay_self])))⟩

lemma signet_split (v : V K) (gv : Glassy L v.p) (s : Split i v) :
    h.signet b σ v.atom = 0 := by
  obtain ⟨w,rfl⟩ := below_surj i v
  refine (h.signet_zero ..).mpr ⟨0,by simp,lay S w.atom,?_⟩
  simp [h.fly_split S gv w (by simp) s]

lemma signet_div (g : ClearSky L S) (x : Token K) (hx : x.lift i ∈ b.U)
    (z : σ (b.action.plus Q ⟨_,h.secure b x hx⟩) = 0) :
    h.signet b σ (divAdd x) = 0 := by
  refine (h.signet_zero ..).mpr ⟨_,z,?_⟩
  rw [div_token,g.fly_div]
  exact (show _ - lay S (divisor (i x.raw)) ∈ _ by rw [sub_self]; exact zero_mem _)

lemma quotient (g : ClearSky L S) :
    IsSmoothQuot (A := b.Mint Q 0) (over K S) (h.signet b 0) :=
  ⟨(softSmooth (A := b.Mint Q 0) _).mpr (by
    obtain ⟨r,hr,a⟩ := b.open_ball
    exact ⟨r,hr,fun x hx ↦ h.signet_div b 0 g x (a _ (by
      simpa [Token.lift_raw] using hx.map i)) rfl⟩), h.signet_onto b 0⟩

variable [IsTotallyComplex K]
include h

lemma uniform (g : ClearSky L S) (d : ℕ+) {τ} (gen : Subgroup.zpowers τ = Q) :
    Nat.card (b.Mint Q 0) = Nat.card Q ∧
    Nat.card ((b.turn d).Plus Q) = Nat.card Q := by
  have q := h.quotient b g
  have := q.finite
  have surj : Function.Surjective (0 : b.action.Plus Q →+ faces.Plus Q) := by
    intro x
    refine ⟨0,(plus_trivial ?_ x).symm⟩
    intro w m
    exact ⟨_,rims.sweep_slice Q w ((rims.row_fixed ..).mp m) (fun _ _ ↦ h.rims_free _)⟩
  have up := h.upper q ((V.p_cofinite.eventually (glassy L)).mono fun _ gv ↦
    h.signet_split b 0 _ gv)
  obtain ⟨n,t,e⟩ := b.sharp d Q 0 gen surj up
  have : Subsingleton (b.high Q).ker := ⟨fun _ _ ↦ t rfl⟩
  exact ⟨n,e.trans (by rw [Nat.card_unique (α := (b.high Q).ker),mul_one])⟩

lemma rigid (g : ClearSky L S) (d : ℕ+) {τ} (gen : Subgroup.zpowers τ = Q)
    (z) (comm : ∀ t ∈ Q, Commute z t)
    (x : b.Registry d) (zero : (b.turn d).sweep Q x = 0) :
    b.turn d z x - x ∈ ((b.turn d).delta τ).range := by
  -- The integer coordinate alone accounts for all the negative defects.
  obtain ⟨f, read⟩ := b.defectEmbedding d Q gen
  let e (n : ZMod (Nat.card Q)) := f (n, 0)
  have inj : Function.Injective e := fun _ _ h ↦ congrArg Prod.fst (f.injective h)
  have onto : Function.Surjective e := by
    refine (inj.bijective_of_nat_card_le ?_).surjective
    rw [← defect_size _ _ gen, (h.uniform b g d gen).2, Nat.card_zmod]
  have coord (c : ((b.turn d).sweep Q).ker) (y : Cardboard L S) (l : b.U × ℤ)
      (hy : b.record d y = c.val) (hl : b.print d l = cardboard.sweep Q y) :
      (b.turn d).minus Q τ c = e l.2 := by
    obtain ⟨n, hn⟩ := onto ((b.turn d).minus Q τ c)
    have en : n = (l.2 : ZMod (Nat.card Q)) := read (n, 0) c y l hn hy hl
    exact hn.symm.trans (congrArg e en)
  -- Translating a lift by z preserves its integer coordinate.
  obtain ⟨y, hy⟩ := (b.short d).surj x
  obtain ⟨l, hl⟩ := ((b.short d).exact (cardboard.sweep Q y)).mp (by
    rw [(b.short d).right.map_sweep, hy, zero])
  let c : ((b.turn d).sweep Q).ker := ⟨x, zero⟩
  let zc : ((b.turn d).sweep Q).ker := ⟨b.turn d z x, by
    rw [AddMonoidHom.mem_ker, ← central_sweep _ _ comm, zero, map_zero]⟩
  apply ((b.turn d).minus_zero Q τ (zc - c)).mp
  rw [map_sub, coord c y l hy hl, coord zc (cardboard z y) (b.motion z l)
    (((b.short d).right z y).trans (congrArg (b.turn d z) hy))
    (by rw [(b.short d).left, hl, cardboard.central_sweep Q comm])]
  exact sub_self _

end Cover

end OAI.NumberTheory.RankCircuits.XL.Seed
