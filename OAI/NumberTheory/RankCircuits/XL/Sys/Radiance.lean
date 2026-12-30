/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Alternating
public import OAI.NumberTheory.RankCircuits.XL.Sys.Spectral
public import OAI.NumberTheory.RankCircuits.XL.Classic.Recital

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter

lemma ink_continuousSMul (p : Primes) : ContinuousSMul ℤ_[p] (QL p) := by
  constructor
  simp only [Algebra.smul_def]
  exact ((ink_continuous p).comp continuous_fst).mul continuous_snd

attribute [local instance] ink_continuousSMul

namespace Bay

variable {p : Primes} {b : Bay p} {S : Submodule ℤ_[p] b.H}

lemma Post.portrait (h : b.Post S) {α : GQ → QL p} {x : b.sea}
    (m : x ∈ Wave.over (QL p) S) (n : x ≠ 0) (e : ∀ g, b.lap g x = α g • x) :
    ∃ V : b.packets, V.tr = α := by
  have c : Continuous α := h.sense.continuous_eigen b.tr h.closed b.smooth m n e
  have r g : Reduces (α g) (b.anchor.bar.tr g) :=
    (b.reduces_trace g).of_near ((b.mist g).near h.sense (h.closed g) m n (e g))
  refine Mirror.portrait b.anchor (DistribMulAction.toModuleEnd _ _) _ c r (b.glows α)
    (fun f y hy g => ?_) (fun g y hy => (b.lap_apply' _ _).symm.trans (hy g)) ?_
  · have : b.lap g (f • y) = f • b.lap g y :=
      Wave.ext fun _ => b.ringing.move _ _ _
    change b.lap g (f • y) = α g • f • y
    rw [this, hy g, smul_comm f]
  · exact fun z => n (show x ∈ (⊥ : Submodule (QL p) b.sea) from z.le e)

lemma Post.trim (h : b.Post S) :
    ∀ᶠ q in cofinite, Trim (b.lap (Fr q)) (Wave.over (QL p) S) := by
  obtain ⟨_,g,l⟩ := h.level
  filter_upwards [Classic.simple b.large b.diagnostic g, g.eventually_top,
    eventually_cofinite_ne p] with q ss top ne
  intro a x y hx hy e d
  refine Wave.out_injective (ss a x.out y.out (fun z => l (hx z)) (fun z => l (hy z))
    (fun z => ?_) (fun z => ?_))
  · rw [Wave.out_apply, ← b.es ne (Fixed.sph (l (hx z)) top)]
    exact DFunLike.congr_fun (sub_eq_iff_eq_add'.mp e) z
  · rw [Wave.out_apply, ← b.es ne (Fixed.sph (l (hy z)) top)]
    exact DFunLike.congr_fun d z

lemma Post.radiance (h : b.Post S) (B : Submodule (QL p) b.sea)
    (hit : ∀ V, ∀ x ∈ Wave.over (QL p) S, x ≠ 0 → b.Eigen V x → x ∈ B) :
    Wave.over (QL p) S ≤ B := by
  refine h.sense.spectral b.ringing.comm h.closed
    {g | Trim (b.lap g) (Wave.over (QL p) S)} (fun _ ht => ht) ?_ B ?_
  · intro g xs _
    obtain ⟨q,t,e⟩ := b.replace_Fr g xs h.trim
    exact ⟨Fr q,t,fun _ hx => (e _ hx).symm⟩
  intro x α hx n e
  obtain ⟨V,rfl⟩ := h.portrait hx n e
  exact hit V x hx n e

variable (b)

lemma tr_gq (g f : GQ) (x : b.H) :
    b.tr g (f • x) = f • b.tr g x := b.ringing.move _ _ _

lemma tr_comm (g f : GQ) : Commute (b.tr g) (b.tr f) := b.ringing.comm _ _

lemma lap_gq (g f : GQ) (x : b.sea) :
    b.lap g (f • x) = f • b.lap g x :=
  Wave.ext fun _ => b.tr_gq _ _ _

lemma lap_frob {q} (h : q ≠ p) {x : b.sea} (hx : Sph q x) :
    b.lap (loc q (frob q)) x = Hec q x :=
  Wave.ext fun z => by rw [lap_sample, Wave.hec_apply, b.es h (Wave.sph.mp hx z)]

variable {b} {V : b.packets} {x : b.sea}

lemma Eigen.gq (hx : b.Eigen V x) (f : GQ) : b.Eigen V (f • x) :=
  fun _ => by rw [lap_gq, hx, smul_comm]

lemma Eigen.frob (hx : b.Eigen V x) {q} (h : q ≠ p) (hs : Sph q x) :
    Hec q x = V.trFr q • x := (b.lap_frob h hs).symm.trans (hx _)

variable {S : Submodule ℤ_[p] b.H}

lemma Post.induct (hp : b.Post S) (P : b.sea → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (hit : ∀ W, ∀ y ∈ Wave.over (QL p) S, y ≠ 0 → b.Eigen W y → P y)
    {y} (hy : y ∈ Wave.over (QL p) S) : P y := by
  let B : Submodule (QL p) b.sea := {
    carrier := {x | ∀ a : QL p, P (a • x)}
    zero_mem' := fun _ => by simpa
    add_mem' := fun h k a => by rw [smul_add]; exact add _ _ (h a) (k a)
    smul_mem' := fun _ _ h _ => by rw [smul_smul]; exact h _
  }
  have le := hp.radiance B (fun W z hz _ e a => by
    by_cases h : a • z = 0
    · rwa [h]
    exact hit _ _ ((Wave.over _ S).smul_mem a hz) h (e.smul a))
  simpa using le hy 1

lemma Post.detect (hp : b.Post S) (hs : Spills S) (P : b.H → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (hit : ∀ W, ∀ y ∈ Wave.over (QL p) S, y ≠ 0 → b.Eigen W y → P (y 1))
    {x} (hx : x ∈ S) : P x := by
  obtain ⟨_, hy, rfl⟩ := hs.envelope hx
  exact hp.induct (fun y => P (y 1)) zero (fun _ _ => add _ _) hit hy

lemma Post.vanish (hp : b.Post S) (hs : Spills S)
    (hit : ∀ W, ¬ b.Occurs S W) {x} (hx : x ∈ S) : x = 0 :=
  hp.detect hs (· = 0) rfl (by rintro _ _ rfl rfl; exact add_zero _)
    (fun W y hy n e => (hit W ⟨y,hy,n,e⟩).elim) hx

end Bay

lemma Plays.song {p : Primes} {V : GRep p} {x} (h : Plays V x) :
    ∃ (b : Bay p) (W : b.packets) (y : b.sea),
      W.Fits V ∧ y ≠ 0 ∧ b.Eigen W y ∧ ∀ z, (y z).val = x z := by
  obtain ⟨b,rfl,f⟩ := Bay.supply V h.odd h.irred
  obtain ⟨W,g⟩ := f.packet b.seed rfl
  have l z : ∃ y : b.H, y.val = x z :=
    (SymH.exists_val _).mpr ⟨h.centered z,h.hecke.mono fun _ k => nilAt.of_eigen (k z)⟩
  choose v e using l
  let y : b.sea := ⟨{
    toFun := v
    map_add' := fun _ _ => SymH.val_injective (by rw [map_add, e, e, e, map_add])
    map_smul' := fun _ _ => SymH.val_injective (by rw [map_smul, e, e, map_smul]; rfl)
  }⟩
  have e : ∀ z, (y z).val = x z := e
  refine ⟨b,W,y,g,fun z => h.nonzero (LinearMap.ext fun u => by rw [← e,z]; simp),?_,e⟩
  intro t
  rw [g.tr, Wave.ink_smul]
  classical
  refine Wave.ext fun z => ?_
  obtain ⟨q,hq,s,d⟩ := b.replace_seed t {y z} (b.floats (y z)) h.hecke
  change b.tr t (y z) = b.seed.tr t • y z
  rw [s _ (by simp), d]
  apply SymH.val_injective
  rw [SymH.val_Hec, map_smul, e, hq z]
