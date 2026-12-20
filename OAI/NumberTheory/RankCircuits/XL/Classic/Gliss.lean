/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Classic.Resultant
public import OAI.NumberTheory.RankCircuits.XL.Cross.Fan
public import OAI.NumberTheory.RankCircuits.XL.Classic.Baton
public import OAI.NumberTheory.RankCircuits.XL.Classic.Chord
public import OAI.NumberTheory.RankCircuits.XL.Auto.Spherical
public import OAI.NumberTheory.RankCircuits.XL.Classic.Ear

/-! Characteristic-zero linear tests on families. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Auto North
open Nat (Primes)

variable {p : Primes}

namespace Ear

def pull (a : QL p) (e : Ear p) : Ear p :=
  e ∘ₗ Algebra.lmul ℤ_[p] (QL p) a

theorem pull_apply (a) (e : Ear p) (b) : pull a e b = e (a*b) := rfl

/-- Additive test, linear in precomposition. -/
def LinearTest (l : Ear p →+ ℂ) : Prop :=
  ∀ (a : QL p) e, l (pull a e) = (beam p).symm a * l e

theorem test (e : Ear p) (h : ∀ l, LinearTest l → l e = 0) : e = 0 := by
  let : SMul (QL p) (Ear p) := ⟨pull⟩
  have act (a : QL p) (g : Ear p) (x) : (a • g) x = g (a*x) := rfl
  let : Module (QL p) (Ear p) :=
    { smul := pull
      one_smul := fun _ => LinearMap.ext fun _ => by simp [act]
      mul_smul := fun a b e => LinearMap.ext fun x => by simp [act,mul_assoc,mul_left_comm]
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      add_smul := fun a b e => LinearMap.ext fun x => by simp [act,add_mul]
      zero_smul := fun _ => LinearMap.ext fun _ => by simp [act] }
  refine (Module.forall_dual_apply_eq_zero_iff (QL p) e).mp (fun l => ?_)
  apply (beam p).symm.injective
  rw [map_zero]
  refine h ((beam p).symm.toAlgHom.toAddMonoidHom.comp l.toAddMonoidHom) ?_
  intro a g
  change (beam p).symm (l (a • g)) = _
  rw [map_smul, smul_eq_mul, map_mul]
  rfl

end Ear
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end

/-! Semisimplicity for large-prime Hecke on classical forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

namespace Music
open Floor
open scoped ComplexConjugate

variable {f t : Music} {q : Primes}

theorem Cusp.chord_hec (hf : Cusp f) (sf : Sph q f) (st : Sph q t) :
    chord f (Hec q t) = (q.val + 1 : ℂ) * chord f (Wq q 1 • t) := by
  have he (k : Kq q) (y : Music) : hf.chordL (hereK q k • y) = hf.chordL y := by
    change chord f _ = _
    rw [adjoint, ← map_inv, sf _ (by trivial)]
    rfl
  change hf.chordL _ = _ * hf.chordL _
  rw [← st.lower_one_W, Lower_one, map_sum]
  simp_rw [he]; simp

theorem Cusp.adjoint_hec (hf : Cusp f) (ht : Cusp t)
    (sf : Sph q f) (st : Sph q t) (z : Zq q • f = f) :
    chord f (Hec q t) = conj (chord t (Hec q f)) := by
  rw [hf.chord_hec sf st, ht.chord_hec st sf, map_mul, conj_chord, adjoint]
  have h : (Wq q 1)⁻¹ • f = Wq q 1 • f := by
    rw [inv_smul_eq_iff, ← mul_smul, Wq_sq, pow_one, mul_smul, sf _ (by trivial), z]
  rw [h]; simp

theorem jordan {x y : Music} (hx : Cusp x) (hy : Cusp y)
    (sx : Sph q x) (sy : Sph q y) (z : Zq q • y = y)
    {a : ℂ} (tx : Hec q x = a • x + y) (ty : Hec q y = a • y) : y = 0 := by
  by_contra h
  have hn : chord y y ≠ 0 := mt hy.neglect h
  have hpair (t : Music) (ht : Cusp t) (st : Sph q t) :
      hy.chordL (Hec q t) = conj a * hy.chordL t := by
    apply (hy.adjoint_hec ht sy st z).trans
    change conj (ht.chordL _) = _
    rw [ty, map_smul, smul_eq_mul, map_mul, ← show chord t y = ht.chordL y from rfl, conj_chord]
    rfl
  have ha : a = conj a := by
    apply mul_right_cancel₀ hn
    simpa only [ty, map_smul, smul_eq_mul] using! hpair y hy sy
  have herr := hpair x hx sx
  rw [tx, map_add, map_smul, smul_eq_mul, ← ha, add_eq_left] at herr
  exact hn herr

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end

/-! Jordan criterion on coefficients after washing. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

def rinse (r : Primes) : Module.End ℂ Music :=
  HecL r ℂ - ((r : ℂ)+1) • LinearMap.id

theorem rinse_apply (r) (f : Music) : rinse r f = Hec r f - ((r : ℂ)+1) • f := rfl

theorem hec_rinse (q r : Primes) (f : Music) :
    Hec q (rinse r f) = rinse r (Hec q f) := by
  rw [rinse_apply, rinse_apply, Hec_sub, Hec_smul, Hec_comm]

theorem z_rinse (q r : Primes) (f : Music) :
    Zq q • rinse r f = rinse r (Zq q • f) := by
  rw [rinse_apply, rinse_apply, smul_sub, smul_comm (Zq q) (_ : ℂ)]
  congr 1
  simp only [Hec_formula, Finset.smul_sum, ← mul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [Subgroup.mem_center_iff.mp (Zq_mem_center q)]

variable {N : ℕ} {q r : Primes} {f : Music}

theorem Sheet.rinse_sheet (hf : Sheet N f) (hr : ¬ r.val ∣ N) :
    Sheet N (rinse r f) :=
  (hf.hec hr).sub (hf.smul ((r : ℂ)+1))

variable [NeZero N]

theorem Sheet.rinse_first (hf : Sheet N f) (r : Primes) :
    note 1 (rinse r f) = note r.val f - (r.val+1 : ℕ) • note 1 f := by
  rw [rinse_apply, map_sub, map_smul, hec_note hf, ite_eq_right r.prop.not_dvd_one]
  simp

theorem rinse_jordan
    {x y : ℕ → ℂ} {a : ℂ} (hx : Records N x) (hy : Records N y)
    (c : Crisp N q) (hr : ¬ r.val ∣ N) (h : r.val ≡ 1 [MOD N])
    (tx : ∀ n, a * x n + y n = x (q.val*n) +
      if q.val ∣ n then q.val • x (n/q.val) else 0)
    (ty : ∀ n, a * y n = y (q.val*n) + if q.val ∣ n then q.val • y (n/q.val) else 0) :
    y r.val = (r.val+1 : ℕ) • y 1 := by
  obtain ⟨f,hf,rfl⟩ := ofRecords hx
  obtain ⟨g,hg,rfl⟩ := ofRecords hy
  obtain ⟨ex,_⟩ := c.pitch hf ((hf.smul a).add hg) (fun n _ => by
    simpa [note_eq] using tx n)
  obtain ⟨ey,z⟩ := c.pitch hg (hg.smul a) (fun n _ => by
    simpa [note_eq] using ty n)
  have hz : rinse r g = 0 := jordan (x := rinse r f) (a := a) (wash_full hf.full h)
    (wash_full hg.full h) ((hf.rinse_sheet hr).sphere c.away) ((hg.rinse_sheet hr).sphere c.away)
    (by rw [z_rinse,z]) (by rw [hec_rinse,ex,map_add,map_smul]) (by rw [hec_rinse,ey,map_smul])
  exact sub_eq_zero.mp ((hg.rinse_first r).symm.trans (by rw [hz,map_zero]))

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end

/-! Semisimplicity tests on characteristic-zero families. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto Cross
open Analytic North

namespace Gliss

variable {p q r : Primes} {t : Primes → ℤ_[p]} {M B N K : ℕ}

abbrev Tide (p : Primes) (t : Primes → ℤ_[p]) := QL p →ₗ[ℤ_[p]] SymH p t
def stays (M : ℕ) (x : Tide p t) : Prop := ∀ a, Fixed (Level.full M) (x a)

variable (P : Page p t M B N)

def b (x : Tide p t) (n : ℕ) : Ear p := P.b n ∘ₗ x

def Stage (p : Primes) (t : Primes → ℤ_[p]) (M B N K : ℕ) : Prop :=
  ∀ (P : Page p t M B N) (x : Tide p t), stays M x →
    ∀ l : Ear p →+ ℂ, Records K (fun n => l (b P x n))

theorem stage [Lantern] (p : Primes) (t : Primes → ℤ_[p]) (M B N)
    (ha : ∀ q : Primes, B < q.val → ¬ q.val ∣ M) (hN : 0 < N) :
    ∃ K, 0 < K ∧ Stage p t M B N K := by
  obtain ⟨K,hK,T⟩ := tiles_modular N hN
  refine ⟨K,hK, ?_⟩
  intro P x hx l
  refine T (fun z => l (P.weight z ∘ₗ x)) ?_ ?_ _ ?_
  · intro z hz
    push Not at hz
    rw [P.vanish z hz, LinearMap.zero_comp, map_zero]
  · intro z w h
    exact congrArg l (LinearMap.ext fun a => P.periodic _ (hx a) h)
  · intro n
    have e : (if 2 ∣ n then b P x (n/2) else 0) =
        ∑ z ∈ tiles n, sign z • (P.weight z ∘ₗ x) := by
      apply LinearMap.ext; intro a
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      rw [← P.expand _ (fun q hq => (hx a).sph (Level.full_of_not_dvd (ha q hq)))]
      split <;> rfl
    simpa only [apply_ite l,map_zero,map_sum,map_zsmul] using congrArg l e

variable {x y : Tide p t} {a : QL p}

theorem b_pitch (hq : B < q.val) (tx : ∀ i, Hec q (x i) = x (a*i) + y i)
    {l : Ear p →+ ℂ} (hl : Ear.LinearTest l) (n : ℕ) :
    (beam p).symm a * l (b P x n) + l (b P y n) = l (b P x (q.val*n)) +
      if q.val ∣ n then q.val • l (b P x (n/q.val)) else 0 := by
  have e : Ear.pull a (b P x n) + b P y n = b P x (q.val*n) +
      if q.val ∣ n then q.val • b P x (n/q.val) else 0 := by
    apply LinearMap.ext; intro i
    simp only [LinearMap.add_apply, Ear.pull_apply, b, LinearMap.comp_apply, ← map_add, ← tx]
    rw [P.hecke q hq]
    split <;> rfl
  simpa only [map_add,apply_ite l,map_zero,map_nsmul,hl a] using congrArg l e

open Music

theorem washed [NeZero K] (h : Stage p t M B N K)
    (hx : stays M x) (hy : stays M y)
    (hq : B < q.val) (c : Crisp K q)
    (tx : ∀ i, Hec q (x i) = x (a*i) + y i) (ty : ∀ i, Hec q (y i) = y (a*i))
    (hr : B < r.val) (ha : ¬ r.val ∣ K) (hm : r.val ≡ 1 [MOD K]) (i) :
    P.b 1 (Hec r (y i) - (r.val+1 : ℕ) • y i) = 0 := by
  have e : b P y r.val - (r.val+1 : ℕ) • b P y 1 = 0 := by
    refine Ear.test _ fun l hl => ?_
    rw [map_sub, map_nsmul, sub_eq_zero]
    refine rinse_jordan (h P _ hx l) (h P _ hy l) c ha hm (b_pitch P hq tx hl) (fun n => ?_)
    have z : b P 0 n = 0 := LinearMap.comp_zero _
    simpa only [z,map_zero,add_zero] using
      (b_pitch P hq (x := y) (a := a) (y := 0) (by simpa) hl n)
  rw [map_sub, map_nsmul, P.hecke r hr, mul_one, ite_eq_right r.prop.not_dvd_one, add_zero]
  exact LinearMap.congr_fun e i

end Gliss
end OAI.NumberTheory.RankCircuits.XL.Classic
