/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Sonar
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Runoff
public import OAI.NumberTheory.RankCircuits.XL.Sys.Spectral
public import OAI.NumberTheory.RankCircuits.XL.Classic.Recital

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

open Fiber

variable {p q l : Primes}

lemma transfer_det (i) : (Hecke.transfer l i).det = uniformizer l := by
  cases i <;> simp [Hecke.transfer, Hecke.alpha, Hecke.beta]

namespace Bay
variable (b : Bay p)

lemma in_alt (ne : q ≠ l) {x : b.H} (hx : Inert q x) :
    Hec l (Hec l x) - (l.val + 1) • (l.val + 1) • x ∈ Alt q b.H := by
  have cnt (y : b.H) : (l.val+1) • y = ∑ _ : Option (Fin l.val), y := by simp
  rw [Hec_formula, Hec_formula, cnt x, cnt, ← Finset.sum_sub_distrib]
  refine (Alt q b.H).sum_mem fun i _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (Alt q b.H).sum_mem fun j _ => ?_
  let z := (GL2.scalar (uniformizer l))⁻¹
  have zfix : hereG l z • x = x := by
    rw [map_inv, inv_smul_eq_iff]
    exact (x.centered _ (Zq_mem_center l)).symm
  have d := Alt.diff (g := hereG l (Hecke.transfer l i * Hecke.transfer l j * z))
    (evG_hereG_ne ne _) ?_ hx
  · rwa [map_mul, map_mul, mul_smul, zfix, mul_smul] at d
  intro r
  by_cases h : r = l
  · subst r
    simp [transfer_det, z, sq]
  · simp [h]

variable [Sea] [Chebot] [Width] [Cofree]

lemma unroll (lp : l ≠ p) (a : ℤ_[p]) (ha : IsUnit (b.seed.trFr l - a))
    {x : b.H} (hx : Inert q x) (sx : Sph l x) :
    ∃ y, Inert q y ∧ Sph l y ∧ Hec l y - a • y = x := by
  have u : IsUnit (a - b.seed.tr (Fr l)) := by simpa using! ha.neg
  have m := b.mist (Fr l)
  obtain ⟨y,e⟩ := m.surjective u x
  change b.tr _ y - a • y = x at e
  have sy : Sph l y := by
    intro k _
    apply m.injective u
    change b.tr _ _ - a • hereK l k • y = b.tr _ _ - a • y
    rw [tr_ga, ← smul_comm (hereK l k) a y, ← smul_sub, e, sx.eq]
  refine ⟨y, fun t h => ?_, sy, (b.es lp sy) ▸ e⟩
  apply m.injective u
  change b.tr _ _ - a • loc q t • y = b.tr _ _ - a • y
  have he : b.tr (Fr l) (loc q t • y) = loc q t • b.tr (Fr l) y :=
    b.ringing.move _ _ _
  rw [he, smul_comm a, ← smul_sub, e, hx t h]

lemma alt {x : b.H} (hx : Inert q x) : x ∈ Alt q b.H := by
  obtain ⟨l, ⟨hp,hm⟩, lp, lq, sx⟩ := ((b.skews knows).and_eventually
    ((eventually_cofinite_ne p).and ((eventually_cofinite_ne q).and (eventually_sph x)))).exists
  obtain ⟨_,hy,sy,rfl⟩ := b.unroll lp _ hp hx sx
  obtain ⟨z,hz,-,rfl⟩ := b.unroll lp _ hm hy sy
  rw [neg_smul, sub_neg_eq_add, Hec_add, Hec_smul, smul_add,
    ← sub_sub, add_sub_cancel_right, ← Nat.cast_succ,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact b.in_alt lq.symm hz
end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

lemma ink_continuousSMul (p : Primes) : ContinuousSMul ℤ_[p] (QL p) := by
  constructor
  simp only [Algebra.smul_def]
  exact ((ink_continuous p).comp continuous_fst).mul continuous_snd

attribute [local instance] ink_continuousSMul

namespace Bay

variable {p : Primes} {b : Bay p} {S : Submodule ℤ_[p] b.H}
variable [Chebot] [Cofree] [Width] [Sea]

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

variable [Cross.Fan] [Analytic.Lantern]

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

theorem flowing (b : Bay p) : Flow b where
  diagnostic := b.diagnostic
  floats := b.floats
  spills := b.spills
  es := b.es
  ringing := b.ringing
  alt := b.alt
  spectral := Post.radiance

end Bay

variable [Chebot] [Cofree] [Width] [Sea]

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

theorem water [Cross.Fan] [Analytic.Lantern] : Current where
  flow := Bay.flowing
  plays := Plays.song
