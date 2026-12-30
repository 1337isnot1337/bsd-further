/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Shield

/-!
# Distinguished representatives

For a horizontal class, fixed level and exponent, choose a light
representative with leading coefficient one. Among those bounded
at all cusps by a fixed bound, maximize the q-order. The result is
unique (for that bound). This will be used for descent.


-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open Nat (Primes)
open UpperHalfPlane Filter
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped Manifold

variable {p : Primes} {w v : V p} {f g : QG → Divs p}
variable {N k : ℕ} {x y : X} {F G : ℍ → ℂ}

namespace FieldChart

def Cover (x : X) (B : ℝ) : Prop := ∀ γ, far (sgAct γ x) ≤ B

lemma cover_exists (x : X) : ∃ B, 1 ≤ B ∧ Cover x B := by
  obtain ⟨B,hB⟩ := ((finite_sg_orbit x).image far).bddAbove
  exact ⟨max 1 B,le_max_left .., fun γ =>
    (hB (Set.mem_image_of_mem far ⟨γ,rfl⟩)).trans (le_max_right ..)⟩

variable [NeZero N] {B : ℝ}

lemma shell_large (hl : Light x) (hn : x ≠ 0) :
    1 ≤ far (∏ y ∈ shell x, y) := by
  by_contra! h
  have l : Light (∏ y ∈ shell x, y) := lightAlg.prod_mem (by
    intro y hy
    obtain ⟨γ,rfl⟩ := mem_shell.mp hy
    exact hl.rat _)
  have ne : ∏ y ∈ shell x, y ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro y hy
    obtain ⟨γ,rfl⟩ := mem_shell.mp hy
    exact (map_ne_zero _).mpr hn)
  obtain ⟨c,hc⟩ := l.constant_level_one (full_one_iff.mpr <| by
    intro γ; rw [map_prod]; exact prod_shell id _ γ) h.le
  rw [← hc] at ne h
  exact h.ne (far_const ((map_ne_zero _).mp ne))

lemma cover_lower (N : ℕ) [NeZero N] (hb : 1 ≤ B) :
    ∃ i : ℤ, ∀ x ∈ full N, Light x → x ≠ 0 → Cover x B → notch N ^ i ≤ far x := by
  classical
  obtain ⟨s,hs⟩ := finite_sg N
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B ^ s.card) (notch_gt N)
  refine ⟨-(k:ℤ),fun x hx hl hn c => ?_⟩
  have size : ((shell x).erase x).card ≤ s.card := by
    refine (Finset.card_le_card (Finset.erase_subset ..)).trans ?_
    have sub := shell_subset hx hs
    rw [← Finset.coe_image,Finset.coe_subset] at sub
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  rw [zpow_neg,zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos (one_pos.trans (notch_gt N)) k)]
  apply (shell_large hl hn).trans
  rw [map_prod, ← Finset.mul_prod_erase _ _ (mem_shell_self _)]
  apply mul_le_mul_of_nonneg_left _ (far.nonneg _)
  refine le_trans ?_ ((pow_le_pow_right₀ hb size).trans hk.le)
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun y _ => far.nonneg y)
  intro y hy
  obtain ⟨γ,rfl⟩ := mem_shell.mp (Finset.mem_of_mem_erase hy)
  exact c γ

structure Bottom (N k : ℕ) (w : V p) (x : X) (B : ℝ) : Prop extends Shield N k w x where
  cover : Cover x B
  clean : shine x = 1
  minimal {y : X} : Shield N k w y → Cover y B → far x ≤ far y

omit [NeZero N] in
lemma Shield.clean (s : Shield N k w x) (cx : Cover x B) :
    ∃ y, Shield N k w y ∧ Cover y B ∧ shine y = 1 ∧ far y = far x := by
  let d := (shine x)⁻¹
  have xn := (map_ne_zero shine).mpr s.rep.ne
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq d (Nat.pos_of_ne_zero (pp_nz p k))
  have dn : d ≠ 0 := inv_ne_zero xn
  have cn : constX c ≠ 0 := (map_ne_zero _).mpr (fun h => dn (by rw [← hc,h,zero_pow (pp_nz p k)]))
  refine ⟨x * constX d, ?_,?_,?_,by rw [map_mul,far_const dn,mul_one]⟩
  · rw [← hc,map_pow]
    exact ⟨s.rep.shift cn,s.horiz.mul (.nth (constX_mem_full ..) cn),
      s.light.mul ((Light.const _).pow _)⟩
  · intro γ
    rw [sgAct,map_mul,ratAct_const,map_mul,far_const dn,mul_one]
    exact cx γ
  · rw [map_mul,shine_const]
    exact mul_inv_cancel₀ xn

lemma Shield.bottom (s : Shield N k w x) :
    ∃ y B, Bottom N k w y B := by
  obtain ⟨B,hb,cx⟩ := cover_exists x
  let P := fun i : ℤ => ∃ y, Shield N k w y ∧ Cover y B ∧ far y = notch N ^ i
  obtain ⟨low,b⟩ := cover_lower N hb
  have bd (i) : P i → low ≤ i := by
    rintro ⟨y,sy,cy,e⟩
    rw [← (zpow_right_strictMono₀ (notch_gt N)).le_iff_le, ← e]
    exact b y sy.horiz.mem sy.light sy.rep.ne cy
  obtain ⟨j,hj⟩ := far_range s.horiz.mem s.rep.ne
  obtain ⟨i,⟨y,sy,cy,ey⟩,m⟩ := Int.exists_least_of_bdd ⟨low,bd⟩ ⟨j,x,s,cx,hj⟩
  obtain ⟨z,sz,cz,nz,ez⟩ := sy.clean cy
  refine ⟨z,B,sz,cz,nz,fun {u} su cu => ?_⟩
  obtain ⟨a,ea⟩ := far_range su.horiz.mem su.rep.ne
  rw [ez,ey,ea]
  exact (zpow_right_strictMono₀ (notch_gt N)).monotone (m a ⟨u,su,cu,ea⟩)

open HahnSeries

private lemma Rooted.expansion_ne {n} (r : Rooted N n x F) : expansion N F ≠ 0 := by
  have h := (r.lace.read r.horiz.mem r.light r.root).ne.mpr r.horiz.ne
  exact fun e => h (by rw [e, zero_pow r.ne])

/-- At fixed width and exponent, compare the representatives by the orders of their roots. -/
private lemma Rooted.far_le_iff {n} (r : Rooted N n x F) (t : Rooted N n y G) :
    far x ≤ far y ↔ (expansion N G).orderTop ≤ (expansion N F).orderTop := by
  rw [(r.lace.read r.horiz.mem r.light r.root).far_eq r.horiz.ne,
    (t.lace.read t.horiz.mem t.light t.root).far_eq t.horiz.ne,
    zpow_le_zpow_iff_right₀ (notch_gt N), neg_le_neg_iff, order_pow, order_pow,
    (nsmul_right_strictMono r.ne).le_iff_le,
    ← order_eq_orderTop_of_ne_zero t.expansion_ne,
    ← order_eq_orderTop_of_ne_zero r.expansion_ne, WithTop.coe_le_coe]

private lemma Lace.expansion_sub (h : Lace N F) (g : Lace N G) (c : ℂ) :
    expansion N (F - c • G) = expansion N F - c • expansion N G :=
  (h.expands.has.sub (g.expands.has.smul c)).eq

private lemma Rooted.far_sub_le {n z} (r : Rooted N n x F) (t : Rooted N n y G)
    {c : ℂ} (q : Rooted N n z (F - c • G)) :
    far z ≤ max (far x) (far y) := by
  rw [le_max_iff, q.far_le_iff r, q.far_le_iff t, ← min_le_iff, r.lace.expansion_sub t.lace]
  have h := orderTop_le_orderTop_smul c (expansion N G)
  exact (min_le_min le_rfl h).trans min_orderTop_le_orderTop_sub

/-- Cancel the leading term at infinity when the two representatives have equal size. -/
private lemma Rooted.cancel_lead {n} (r : Rooted N n x F) (t : Rooted N n y G)
    (e : far x = far y) :
    ∃ c : ℂ, (expansion N F).orderTop < (expansion N (F - c • G)).orderTop := by
  have ho := ((t.far_le_iff r).mp e.ge).antisymm ((r.far_le_iff t).mp e.le)
  let c := (expansion N F).leadingCoeff / (expansion N G).leadingCoeff
  have hg := leadingCoeff_ne_zero.mpr t.expansion_ne
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr r.expansion_ne) hg
  refine ⟨c, ?_⟩
  rw [r.lace.expansion_sub t.lace, ← single_zero_mul_eq_smul,
    ← order_eq_orderTop_of_ne_zero r.expansion_ne]
  apply le_orderTop_of_leadingCoeff_eq (order_eq_orderTop_of_ne_zero r.expansion_ne).symm
  · rw [orderTop_mul, orderTop_single hc, WithTop.coe_zero, zero_add,
      ← ho, order_eq_orderTop_of_ne_zero r.expansion_ne]
  · rw [leadingCoeff_mul, leadingCoeff_of_single]
    exact (div_mul_cancel₀ _ hg).symm

omit [NeZero N] in
private lemma Rooted.prop_eq {n} (r : Rooted N n x F) (t : Rooted N n y G)
    (hx : shine x = 1) (hy : shine y = 1) (c : ℂ) (e : F = c • G) : x = y := by
  have l := (Light.const (c^n)).mul t.light
  have he : x = constX (c^n) * y := by
    rw [← r.light.shape_face,← l.shape_face,
      (Light.const _).face_mul t.light,face_const,← r.root,← t.root,e]
    congr 1
    funext z
    exact mul_pow ..
  rw [he,map_mul,shine_const,hy,mul_one] at hx
  rw [he,hx,map_one,one_mul]

lemma Bottom.rigid (hN : 3 ≤ N) (b : Bottom N k w x B)
    (s : Shield N k w y) (c : Cover y B) (hy : shine y = 1)
    (e : far x = far y) : x = y := by
  obtain ⟨F,r⟩ := b.toShield.root
  obtain ⟨G,t⟩ := s.root
  obtain ⟨f,pf,l,d⟩ := r.pattern
  have loop := d.loop r b.rep
  have d' := (t.tight s.rep pf loop).2
  obtain ⟨z, cancel⟩ := r.cancel_lead t e
  apply r.prop_eq t b.clean hy z
  rw [← sub_eq_zero]
  by_contra hn
  obtain ⟨rep, q⟩ := (d.sub (d'.smul z)).growth_at l hN
    (r.lace.sub (t.lace.smul z)) hn loop
  -- Subtraction preserves the bound at every cusp, but raises the order at infinity.
  have cover : Cover _ B := fun γ =>
    ((r.rotate γ).far_sub_le (c := z) (t.rotate γ) (q.rotate γ)).trans
      (max_le (b.cover γ) (c γ))
  have m := b.minimal ⟨rep, q.horiz, q.light⟩ cover
  exact cancel.not_ge ((r.far_le_iff q).mp m)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
