/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Spark

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

structure Loop (p : Nat.Primes) where
  e : ℕ
  d : ℕ
  size : e = d * ((p : ℕ) - 1)
  tame : ¬ (p : ℕ) ∣ e

namespace Loop
variable (L : Loop p)

lemma ne : L.e ≠ 0 := level_ne_zero L.tame

lemma d_pos : 0 < L.d := Nat.pos_of_ne_zero fun h => L.ne (by rw [L.size,h,zero_mul])

def cut := L.d * (p : ℕ)

lemma cut_eq : L.cut = L.d + L.e := by
  rw [cut,L.size,← mul_one_add]
  congr 1
  have := p.2.pos
  omega

def H : Subgroup (G p) where
  carrier := {g | g ∈ inertia p ∧ North.tame p L.e g = 0}
  one_mem' := ⟨one_mem _, tame_one _ _⟩
  mul_mem' := by
    rintro g h ⟨gi, hg⟩ ⟨hi, hh⟩
    exact ⟨mul_mem gi hi, by rw [tame_mul gi hi, hg, hh, zero_add]⟩
  inv_mem' := by
    rintro g ⟨gi, hg⟩
    exact ⟨inv_mem gi, by rw [tame_inv gi, hg, neg_zero]⟩

lemma wild_le : wild p ≤ L.H :=
  fun _ hg => ⟨wild_le_inertia p hg, tame_wild hg _⟩

lemma ω_eq {g : G p} (hg : g ∈ L.H) : ω p g = 1 := by
  have d : ((p : ℕ)-1) ∣ L.e := by rw [L.size]; exact dvd_mul_left _ _
  apply (algebraMap (F p) (kL p)).injective
  rw [ω_cycl, cycl₁_inertia p hg.1, ← tame_cast L.tame d, hg.2,
    map_zero, ZMod.val_zero, pow_zero, map_one]

instance : L.H.Normal where
  conj_mem h hh g := by
    have hi : g * h * g⁻¹ ∈ inertia p := Subgroup.Normal.conj_mem inferInstance _ hh.1 _
    refine ⟨hi, ?_⟩
    obtain ⟨x, hx⟩ := exists_radical p L.ne
    have hy : (g⁻¹) x ^ L.e = (p : ℕ) := by rw [← map_pow, hx, map_natCast]
    rw [tame_eq_iff hi L.tame hx, ZMod.val_zero, pow_zero, one_mul, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, tame_action hh.1 L.tame hy, hh.2, ZMod.val_zero, pow_zero, one_mul,
      ← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl

/-- Refine to kill a finite tame action. -/
lemma refine (S : Set (G p)) (ho : IsOpen S) (hw : (wild p : Set (G p)) ⊆ S) :
    ∃ L : Loop p, (L.H : Set (G p)) ⊆ S := by
  by_contra hn
  suffices ∃ g ∈ inertia p, g ∈ Sᶜ ∧ ∀ n, ¬(p : ℕ) ∣ n → North.tame p n g = 0 by
    obtain ⟨g,gi,hg,h⟩ := this
    exact hg (hw (wild_of_tame gi h))

  apply joint_tame ho.isClosed_compl (fun _ => 0) (fun _ _ _ _ => map_zero _)
  intro n nd
  have nt : ¬(p : ℕ) ∣ n * ((p : ℕ)-1) := by
    rw [p.2.dvd_mul]
    have := p.2.two_le
    exact not_or.mpr ⟨nd,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  let L : Loop p := ⟨_,n,rfl,nt⟩
  obtain ⟨g,hg,ng⟩ := Set.not_subset.mp (fun h => hn ⟨L,h⟩)
  exact ⟨g,hg.1,ng, by rw [← tame_cast L.tame (dvd_mul_right _ _), hg.2, map_zero]⟩

/-- Left translation by inertia permutes these inertia representatives modulo `L.H`. -/
lemma tame_representatives :
    ∃ t : ZMod L.e → G p, (∀ i, t i ∈ inertia p) ∧
      ∀ g ∈ inertia p, ∃ σ : Equiv.Perm (ZMod L.e), ∀ i, ∃ h : L.H, g * t i = t (σ i) * h.val := by
  choose t ht he using tame_onto L.tame
  refine ⟨t, ht, fun g hg => ⟨Equiv.addLeft (North.tame p L.e g), fun i => ?_⟩⟩
  let j := North.tame p L.e g + i
  have hm : (t j)⁻¹ * (g * t i) ∈ L.H := by
    refine ⟨mul_mem (inv_mem (ht j)) (mul_mem hg (ht i)), ?_⟩
    rw [tame_mul (inv_mem (ht j)) (mul_mem hg (ht i)), tame_inv (ht j),
      tame_mul hg (ht i), he, he]
    exact neg_add_cancel j
  exact ⟨⟨_, hm⟩, (mul_inv_cancel_left (t j) (g * t i)).symm⟩

lemma norm_e {x : QL p} (hx : x ≠ 0) (h : ∀ g : L.H, g.val x = x) :
    ∃ n : ℤ, ‖x‖ ^ L.e = ‖((p : ℕ) : QL p)‖ ^ n := by
  let : NeZero L.e := ⟨L.ne⟩
  obtain ⟨t, -, ht⟩ := L.tame_representatives
  let y := ∏ i, t i x
  have hy : ‖y‖ = ‖x‖ ^ L.e := by
    simp only [y, norm_prod, norm_gloc, Finset.prod_const, Finset.card_univ, ZMod.card]
  rw [← hy]
  have yn : y ≠ 0 := norm_pos_iff.mp (hy.symm ▸ pow_pos (norm_pos_iff.mpr hx) L.e)
  apply unram_zpow yn
  intro g hg
  obtain ⟨σ, hσ⟩ := ht g hg
  unfold y
  rw [map_prod]
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  obtain ⟨k, hk⟩ := hσ i
  rw [← AlgEquiv.mul_apply, hk, AlgEquiv.mul_apply, h]

end Loop
end OAI.NumberTheory.RankCircuits.XL.Pit
