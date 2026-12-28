/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Condition
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Nice
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Optimize game cost and select interpolation parameters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Set
open scoped BigOperators

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d}

variable [LinearOrder I] [Fintype I]

structure Plan (W : Arena E G) (η : ℝ) where
  hits : G.Hits t.τ
  A : Corner R
  s : I → ℕ
  good : I → Prop
  x : ℕ
  z : ℕ
  away : Away A.zone x z
  nice : Nice W good A s
  most : 𝔼 i, mark (¬good i) ≤ t.ξ
  κ : ℝ
  rate : ℝ
  hκ : 0 < κ
  code : ∃ n k : ℕ, 0 < k ∧ k ≤ n ∧ 1 ≤ κ ^ 2 * n ∧ k / (n : ℝ) = rate
  low (U : Cut R) : U.Local ({x,z}ᶜ) → rate * mass U ≤ W.mean s x z U
  high : W.mean s x z A.cut ≤ (rate + κ) * mass A.cut
  diag : 1 ≤ size I * t.ξ
  sparse : (t.d : ℝ) ^ 2 ≤ size I * κ
  sat : κ + 6 * κ ≤ η * rate ^ 2
  ok : 5 * g.ρ / size (Sel L t.d) + 3 * κ ≤ 20 * g.ρ * rate

variable [Nonempty I]

omit [LinearOrder I] in
private lemma enclose (s : I → ℕ) {x z} (h : Away (range s) x z)
    {U : Cut R} (hl : U.Local ({x,z}ᶜ)) (hp : 0 < mass U) :
    ∃ A : Corner R, Away A.zone x z ∧ (∀ i, s i ∈ A.zone) ∧ U = A.cut := by
  have sub : range s ⊆ ({x,z} : Set ℕ)ᶜ :=
    subset_compl_iff_disjoint_right.mpr h.disj.symm
  obtain ⟨p,loc,proj⟩ := hl.proj ((range_nonempty s).mono sub)
  obtain ⟨r,rsub,fin,lr⟩ := Lab.shrink loc
  rw [← proj.im_eq,mass_im] at hp
  have union := union_subset sub rsub
  refine ⟨⟨range s ∪ r, p, (finite_range _).union fin, lr.mono subset_union_right,
    proj.idem, hp⟩,
    ⟨fun hx ↦ union hx (.inl rfl),fun hz ↦ union hz (.inr rfl),h.ne⟩,
    fun i ↦ Or.inl (mem_range_self _), proj.im_eq.symm⟩

private lemma Arena.nice (W : Arena E G)
    {A : Corner R} {s : I → ℕ} (inj : Function.Injective s) (hs : ∀ i, s i ∈ A.zone)
    {x z} (h : Away A.zone x z)
    (small : size (Sel L t.d) * W.mean s x z A.cut ≤ (1 + t.z * t.ξ) * mass A.cut) :
    ∃ good, Nice W good A s ∧ 𝔼 i, mark (¬good i) ≤ t.ξ := by
  let f i := W.cost s x z A.cut i - mass A.cut
  refine ⟨fun i ↦ f i ≤ t.z * mass A.cut,
    ⟨inj,hs,?_⟩, ?_⟩
  · intro u v i hi ha
    rw [W.cost_same hs ha h]
    exact hi
  refine markov (f := f) (mul_pos t.hz A.mass_pos) (fun i ↦ sub_nonneg.mpr (W.lower ..))
    (fun _ hn ↦ (not_le.mp hn).le) ?_
  unfold f
  rw [Finset.expect_sub_distrib, Fintype.expect_const, ← W.cost_mean]
  linarith only [small]

variable [Nonempty L]

/-- Use a code length divisible by the number of row choices. The universal
lower rate is then a grid point. Take the largest grid rate that works on
every local cut. The next rate fails on a cut of positive mass. -/
private lemma Arena.grid_min (W : Arena E G) {s : I → ℕ} {x z : ℕ}
    {U : Cut R} (loc : U.Local ({x, z}ᶜ)) (pos : 0 < mass U) {κ : ℝ} (hκ : 0 < κ) :
    ∃ a : ℝ, 1 / size (Sel L t.d) ≤ a ∧
      (∃ n k : ℕ, 0 < k ∧ k ≤ n ∧ 1 ≤ κ ^ 2 * n ∧ k / (n : ℝ) = a) ∧
      (∀ V : Cut R, V.Local ({x, z}ᶜ) → a * mass V ≤ W.mean s x z V) ∧
      ∃ V : Cut R, V.Local ({x, z}ᶜ) ∧ 0 < mass V ∧ W.mean s x z V ≤ (a + κ) * mass V := by
  let S := size (Sel L t.d)
  have hs : 0 < S := size.pos _
  have small : 0 < min κ (κ ^ 2) * S := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (min κ (κ ^ 2) * S))
  have mp := (div_pos zero_lt_one small).trans hm
  let n := Fintype.card (Sel L t.d) * m
  have hn : (n : ℝ) = S * m := Nat.cast_mul _ _
  have np : (0 : ℝ) < n := (mul_pos hs mp).trans_eq hn.symm
  have step : 1 / (n : ℝ) ≤ min κ (κ ^ 2) := by
    rw [div_le_iff₀ np, hn, ← mul_assoc]
    exact ((div_lt_iff₀' small).mp hm).le

  -- The grid starts at zero and contains the rate 1 / S at index m.
  have start : (m : ℝ) / n = 1 / S := by
    rw [hn, ← mul_div_mul_right 1 S mp.ne', one_mul]
  let valid : Set ℕ :=
    {k | ∀ V : Cut R, V.Local ({x, z}ᶜ) → k / (n : ℝ) * mass V ≤ W.mean s x z V}
  have first : m ∈ valid := by
    intro V _
    rw [start, one_div, inv_mul_le_iff₀ hs]
    exact W.low ..
  have bound : n ∈ upperBounds valid := by
    intro k hk
    have le := (hk U loc).trans (W.high ..)
    have rate := (mul_le_mul_iff_left₀ pos).mp (le.trans_eq (one_mul _).symm)
    exact_mod_cast (div_le_one np).mp rate
  obtain ⟨k, low, greatest⟩ :=
    BddAbove.exists_isGreatest_of_nonempty (S := valid) ⟨n, bound⟩ ⟨m, first⟩
  have mk : m ≤ k := greatest first

  -- Failure at k + 1 gives the required near-minimizer.
  have fail : k + 1 ∉ valid := fun h => (Nat.lt_succ_self k).not_ge (greatest h)
  simp only [valid, mem_ofPred_eq] at fail
  push Not at fail
  obtain ⟨V, lv, hv⟩ := fail
  rw [Nat.cast_add, Nat.cast_one, add_div] at hv
  have gap := (low V lv).trans_lt hv
  rw [add_mul, lt_add_iff_pos_right] at gap
  have pv := pos_of_mul_pos_right gap (by positivity)
  obtain ⟨mesh, large⟩ := le_min_iff.mp step
  refine ⟨k / (n : ℝ), start.ge.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr mk) np.le),
    ⟨n, k, (Nat.cast_pos.mp mp).trans_le mk, bound low, (div_le_iff₀ np).mp large, rfl⟩,
    low, V, lv, pv, ?_⟩
  exact hv.le.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl mesh) pv.le)

private lemma make_plan (E : Input t R) (hits : G.Hits t.τ)
    {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (gap : size (Sel L t.d) * κ ≤ t.z * t.ξ / 2)
    (tiny : size (Sel L t.d) * κ ≤ g.ρ)
    (sat : 7 * κ ≤ η * (1 / size (Sel L t.d)) ^ 2)
    (diag : 1 ≤ size I * t.ξ) (sparse : (t.d:ℝ)^2 ≤ size I * κ) :
    ∃ W : Arena E G, Nonempty (Plan W η) := by
  have hs := size.pos (Sel L t.d)
  obtain ⟨s,inj,_⟩ := Colors.fresh finite_empty I
  obtain ⟨x,z,h⟩ := Away.fresh (finite_range s)
  obtain ⟨W,U,loc,pos,feas⟩ := E.feasible G inj h
  obtain ⟨a, ha, code, low, V, lv, pv, high⟩ := W.grid_min (s := s) loc pos hκ
  have base : size (Sel L t.d) * a ≤ 1 + t.z * t.ξ / 2 := by
    refine le_of_mul_le_mul_right (le_trans ?_ feas) pos
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (low U loc) hs.le
  obtain ⟨A,away,inside,rfl⟩ := enclose s h lv pv
  obtain ⟨good,nice,most⟩ := W.nice inj inside away (by
    refine (mul_le_mul_of_nonneg_left high hs.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [base,gap]) pv.le)
  refine ⟨W, ⟨⟨hits,A,s,good,x,z,away,nice,most,κ,a,hκ,code,low,high,diag,sparse,?_,?_⟩⟩⟩
  · rw [show κ + 6*κ = 7*κ by ring]
    exact sat.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha _) hη.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by have := g.hρ; positivity))
  refine le_of_mul_le_mul_left ?_ hs
  rw [mul_add, mul_div_cancel₀ _ hs.ne', mul_left_comm _ (20 * g.ρ), mul_div_cancel₀ _ hs.ne']
  linarith only [tiny,g.hρ]

theorem Input.plan (E : Input t R) {η : ℝ} (hη : 0 < η)
    : ∃ (J : Type) (_ : LinearOrder J) (_ : Fintype J) (_ : Nonempty J) (G : Web J t.d)
        (W : Arena E G),
      Nonempty (Plan W η) := by
  let S := size (Sel L t.d)
  have hs : 0 < S := size.pos _
  have hp : 0 < t.z * t.ξ / 2 := half_pos (mul_pos t.hz t.hξ)
  have hq : 0 < η * (1 / S) ^ 2 := by positivity
  obtain ⟨κ, hκ, gap, tiny, sat⟩ :=
    ((Tiny.mul S hp).and ((Tiny.mul S g.hρ).and (Tiny.mul 7 hq))).pick
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / t.ξ) ((t.d : ℝ) ^ 2 / κ))
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hn.le
  have : 0 < (n : ℝ) := lt_of_lt_of_le (div_pos zero_lt_one t.hξ) h₁
  let : Nonempty (Fin n) := ⟨⟨0, Nat.cast_pos.mp this⟩⟩
  obtain ⟨G, hits⟩ := t.web (Fin n)
  refine ⟨
    Fin n,
    inferInstance,
    inferInstance,
    inferInstance,
    G,
    make_plan E hits hη hκ gap tiny sat ?_ ?_
  ⟩
  · simpa [size] using (div_le_iff₀ t.hξ).mp h₁
  · simpa [size] using (div_le_iff₀ hκ).mp h₂

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
