/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.Transfer
import OAI.NumberTheory.BSD.RADCOM.ST.PNT
public import OAI.NumberTheory.RankCircuits.XL.Seed.Load
import all OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian
open Real Filter Set Topology
open OAI.NumberTheory.RankCircuits DirSeries XL.Seed
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open scoped Classical
namespace OAI.NumberTheory.BSD.RADCOM.Chebot
/-- Replace all higher powers at once. Their logarithmic derivative is
absolutely convergent in a neighborhood of the boundary. -/
private lemma prime_boundary {m : Nat.Primes → ℝ} {C : ℝ}
    (hw : Tauberian.Weight m C) (h : Score (fun p => ↑(m p)) 1) : Boundary m := by
  obtain ⟨E,hE,eq⟩ := h
  let A : Echo := ⟨fun q => if q.2 = 1 then ↑(m q.1) else 0, C, hw.c, fun q => by
    dsimp
    split
    · simpa [Real.norm_eq_abs, abs_of_nonneg (hw.nn _)] using hw.bound q.1
    · simpa using hw.c⟩
  have val (q : PP) : A q = if q.2 = 1 then ↑(m q.1) else 0 := rfl
  have ht : (E - A).Load 0 := Echo.load_small (eq.mono fun p hp => by rw [Echo.sub_apply, val, hp]; simp)
  have ha : A.Load 1 := by simpa using hE.sub ht
  obtain ⟨F,hF,hA⟩ := ha
  refine ⟨F,hF,fun s hs => ?_⟩
  rw [← hA s hs]
  have inj : Function.Injective (fun p : Nat.Primes => ((p,1) : PP)) :=
    fun _ _ e => congrArg Prod.fst e
  refine ((inj.hasSum_iff ?_).mpr (A.slope_hasSum hs)).congr_fun fun p => ?_
  · rintro ⟨p,k⟩ hk
    have hn : k ≠ 1 := fun he => hk ⟨p,by simp [he]⟩
    simp [val, hn]
  · simp [val, wt, ppn, PP.p, PP.k, PNT.logp, mul_assoc]

/-- Convert the existing finite-quotient score to a logarithmic density. -/
public lemma of_score {G : Type} [Group G] [Fintype G]
    (f : Nat.Primes → G) (g : G)
    (h : Score (fun p => ∑ x, if x⁻¹ * f p * x = g then 1 else 0) 1) :
    LogDensity (hits f g) 1 := by
  let S := fun p => Finset.univ.filter fun x => x⁻¹ * f p * x = g
  let m := fun p => ((S p).card : ℝ)
  have hw : Tauberian.Weight m (Fintype.card G) :=
    ⟨fun _ => Nat.cast_nonneg _,fun p => Nat.cast_le.mpr (Finset.card_le_univ _),
      Nat.cast_nonneg _⟩
  have hm : Score (fun p => ↑(m p)) 1 := by
    refine h.congr (Eventually.of_forall fun p => ?_)
    simp [m,S]
  have he : hits f g = fun p => m p * pWeight p := by
    funext p
    rw [hits, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [he]
  apply logDensity_of_prime_sums hw.nn
  refine ((hw.theta_tendsto (prime_boundary hw hm)).comp tendsto_exp_atTop).congr fun t ↦ ?_
  have eq : primes ⌊exp t⌋₊ = PNT.primesLE t := by
    ext p
    rw [mem_primes, Nat.le_floor_iff (exp_pos _).le, PNT.mem_primesLE, PNT.logp,
      log_le_iff_le_exp (by exact_mod_cast p.property.pos)]
  simp only [Function.comp_apply, Tauberian.theta, eq, logPrime]

end OAI.NumberTheory.BSD.RADCOM.Chebot
