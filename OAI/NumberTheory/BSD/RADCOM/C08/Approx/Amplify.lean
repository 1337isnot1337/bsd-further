/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Mix
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Kernel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open scoped BigOperators
open Set

/--
An interpolation-repair specification.
* `A` is shared cut on `core`, `B` auxiliary cut on `wing`.
* `m` is model we want to repair.
* Probes use little shared space (`patch`).
* `rate` the chosen code rate, κ tiny (according to desired
  commutation error), ζ controls approximation to model.
-/
structure Frame (R : Type*) [Ring R] [Lab R] (I : Type) [Fintype I] where
  core : Set ℕ
  wing : Set ℕ
  A : R
  B : R
  m : R
  patch : I → Set ℕ
  rate : ℝ
  κ : ℝ
  ζ : ℝ
  cutA : IsIdempotentElem A
  cutB : IsIdempotentElem B
  locA : On core A
  locB : On wing B
  locM : On (core ∪ wing) m
  preserveM : Cut.map m (im (A * B)) ≤ im (A * B)
  core_fin : core.Finite
  wing_fin : wing.Finite
  apart : Disjoint core wing
  patch_core (i) : patch i ⊆ core
  κ_pos : 0 < κ

namespace Frame
variable {R : Type*} [Ring R] [Lab R] {I : Type} [Fintype I]
variable (F : Frame R I)

def J := im (F.A * F.B)

theorem locJ : F.J.Local (F.core ∪ F.wing) :=
  ((F.locA.mono subset_union_left).mul (F.locB.mono subset_union_right)).im

structure Zone (s : Set ℕ) : Prop where
  finite : s.Finite
  fresh : Disjoint (F.core ∪ F.wing) s

def field (s : Set ℕ) := F.core ∪ (F.wing ∪ s)
def region (s : Set ℕ) (i : I) := F.patch i ∪ (F.wing ∪ s)

theorem field_mono {s t : Set ℕ} (h : s ⊆ t) : F.field s ⊆ F.field t :=
  union_subset_union Subset.rfl (union_subset_union Subset.rfl h)

theorem region_mono {s t : Set ℕ} (h : s ⊆ t) (i : I) : F.region s i ⊆ F.region t i :=
  union_subset_union Subset.rfl (union_subset_union Subset.rfl h)

/-- Input rows over `i : I`: u probe, v inserted prediction. `s` fresh colors. -/
structure Seed (s : Set ℕ) (u v : I → R) : Prop extends F.Zone s where
  loc_u (i) : On (F.region s i) (u i)
  loc_v (i) : On (F.wing ∪ s) (v i)
  wing_v (i) : F.B * v i = v i
  high : 𝔼 i, out (u i) F.J ≤ (F.rate + F.κ) * mass F.J
  err : 𝔼 i, out (u i * (v i - F.m)) F.J ≤ F.ζ * mass F.J
  low (W : Cut R) : W.Local sᶜ → F.rate * mass W ≤ 𝔼 i, out (u i) W

structure Play (s : Set ℕ) (u v : R) : Prop extends F.Zone s where
  loc_u : On (F.field s) u
  loc_v : On (F.wing ∪ s) v
  mix : Mix (F.region s) s u
  wing_v : F.B * v = v
  high : out u F.J ≤ (F.rate + F.κ) * mass F.J
  err : out (u * (v - F.m)) F.J ≤ F.ζ * mass F.J

structure Row (s : Set ℕ) (u v : R) : Prop extends F.Play s u v where
  low (W : Cut R) : W.Local sᶜ → F.rate * mass W ≤ out u W

structure Block (s : Set ℕ) (u v e : R) : Prop extends F.Play s u v where
  idem : IsIdempotentElem e
  loc : On s e
  live : s.Nonempty
  rank : rk e = F.rate
  kernel (W : Cut R) : W.Local sᶜ → mass (W ⊓ im e ⊓ ker u) ≤ F.κ * mass W

variable {F} {s t : Set ℕ}

theorem Zone.core (h : F.Zone s) : Disjoint F.core s := h.fresh.mono_left subset_union_left
theorem Zone.wing (h : F.Zone s) : Disjoint F.wing s := h.fresh.mono_left subset_union_right

theorem Zone.away (h : F.Zone s) : F.core ∪ F.wing ⊆ sᶜ := fun _ hx hy =>
  disjoint_left.mp h.fresh hx hy

section
variable {K : Type*} [Fintype K] {j : ℕ}

/-- Lift estimates into internal cell colors. -/
theorem intoPlay
    (C : Cells R K j) {u v : K → R}
    (z : F.Zone (insert j s)) (hd : F.field s ⊆ {j}ᶜ)
    (lu : ∀ i, On (F.field s) (u i)) (lv : ∀ i, On (F.wing ∪ s) (v i))
    (wing_v : ∀ i, F.B * v i = v i)
    (mix : Mix (F.region (insert j s)) (insert j s) (C.roll u))
    (high : 𝔼 i, out (u i) F.J ≤ (F.rate + F.κ) * mass F.J)
    (err : 𝔼 i, out (u i * (v i - F.m)) F.J ≤ F.ζ * mass F.J)
    : F.Play (insert j s) (C.roll u) (C.roll v) := by
  have h0 : F.core ∪ F.wing ⊆ {j}ᶜ :=
    (union_subset_union Subset.rfl subset_union_left).trans hd
  have hb := F.locB.mono (subset_union_right.trans h0)
  have hu i := (lu i).mono hd
  have hv i := (lv i).mono (subset_union_right.trans hd)
  have hs := subset_insert j s
  have hj := mem_insert j s
  refine ⟨z, C.roll_on (.inr (.inr hj)) (fun i => (lu i).mono (F.field_mono hs)),
    C.roll_on (.inr hj) (fun i => (lv i).mono (union_subset_union Subset.rfl hs)),
    mix, ?_, ?_, ?_⟩
  · rw [← C.roll_const F.B, C.roll_mul (fun _ => hb)]
    exact congrArg C.roll (funext wing_v)
  · rw [C.out_roll hu (F.locJ.mono h0)]
    exact high
  · rw [← C.roll_const F.m, C.roll_sub, C.roll_mul hu,
      C.out_roll (fun i => (hu i).mul ((hv i).sub (F.locM.mono h0))) (F.locJ.mono h0)]
    exact err

end

theorem wing_subset (F : Frame R I) (s) : F.wing ∪ s ⊆ F.field s := subset_union_right

theorem region_subset (F : Frame R I) (s) (i) : F.region s i ⊆ F.field s :=
  union_subset_union (F.patch_core _) Subset.rfl

theorem Zone.freshColor (z : F.Zone s) : ∃ j, F.field s ⊆ {j}ᶜ ∧ F.Zone (insert j s) := by
  obtain ⟨j, hj⟩ := (F.core_fin.union (F.wing_fin.union z.finite)).exists_notMem
  refine ⟨j, ?_, z.finite.insert j, ?_⟩
  · intro x hx he
    rw [mem_singleton_iff] at he
    exact hj (he ▸ hx)
  · rw [disjoint_left]
    intro x hx h
    rcases h with rfl | h
    · exact hj ((union_subset_union Subset.rfl subset_union_left) hx)
    · exact disjoint_left.mp z.fresh hx h

theorem Seed.toRow [HasCodes R] [Nonempty I] {u v : I → R} (h : F.Seed s u v)
    : ∃ t a b, F.Row t a b := by
  obtain ⟨j, hd, z⟩ := h.toZone.freshColor
  obtain ⟨C⟩ := HasCodes.cells (R := R) I j
  have lu i := (h.loc_u i).mono (F.region_subset ..)
  have hu i := (lu i).mono hd
  have hs := subset_insert j s
  have hj := mem_insert j s
  have mix : Mix (F.region (insert j s)) (insert j s) (C.roll u) :=
    Mix.selector C hu hj fun i => (h.loc_u i).mono (F.region_mono hs i)
  refine ⟨_, _, _, intoPlay C z hd lu h.loc_v h.wing_v mix h.high h.err, ?_⟩
  intro W hW
  rw [C.out_roll hu (hW.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hj)))]
  exact h.low W (hW.mono (compl_subset_compl.mpr hs))

theorem Row.move
    {a b : R} (h : F.Row s a b)
    (σ : Equiv.Perm ℕ)
    (fix : EqOn σ id (F.core ∪ F.wing)) (fresh : Disjoint (F.core ∪ F.wing) (σ '' s))
    : F.Row (σ '' s) (ren σ a) (ren σ b) := by
  have ms : MapsTo σ s (σ '' s) := mapsTo_image ..
  have ff {t : Set ℕ} (ht : t ⊆ F.core ∪ F.wing) : MapsTo σ t t := fun _ hx => by
    rw [fix (ht hx)]; exact hx
  have mv := (ff subset_union_right).union_union ms
  refine ⟨
    ⟨
      ⟨h.finite.image _, fresh⟩,
      h.loc_u.move ((ff subset_union_left).union_union mv),
      h.loc_v.move mv,
      h.mix.move (fun i => (ff ((F.patch_core i).trans subset_union_left)).union_union mv) ms,
      ?_,
      ?_,
      ?_
    ⟩,
    ?_
  ⟩
  · rw [← F.locB.fixed (fix.mono subset_union_right), ← map_mul, h.wing_v]
  · nth_rw 1 [← F.locJ.fixed fix]
    rw [out.move]
    exact h.high
  · rw [← F.locM.fixed fix, ← map_sub, ← map_mul]
    nth_rw 1 [← F.locJ.fixed fix]
    rw [out.move]
    exact h.err
  · intro W hW
    have mh : MapsTo σ.symm (σ '' s)ᶜ sᶜ := by
      intro x hx hx'
      exact hx ⟨_, hx', σ.apply_symm_apply _⟩
    have lo := h.low _ (hW.move mh)
    rw [Cut.mass_move, ← out.move σ, Cut.move_symm] at lo
    exact lo

/-- Many independent rows. -/
theorem Row.copies {a b : R} (h : F.Row s a b) (n : ℕ)
    : ∃ (zone : Fin n → Set ℕ) (u v : Fin n → R),
      (∀ i, F.Row (zone i) (u i) (v i)) ∧ Pairwise (fun i j => Disjoint (zone i) (zone j)) := by
  obtain ⟨σ, fix, fresh, pair⟩ :=
    Colors.copies (F.core_fin.union F.wing_fin) h.finite h.fresh (Fin n)
  exact ⟨_, _, _, fun i => h.move _ (fix i) ((fresh i).mono_left subset_union_left), pair⟩

/-- Use the variance at the specified rate when the rows are already fixed. -/
theorem amplifyRows_of_variance
    [HasCodes R]
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (budget : F.rate * (1 - F.rate) ≤ 4 * F.κ ^ 2 * n)
    (rate : k / (n : ℝ) = F.rate)
    (zone : Fin n → Set ℕ) (u v : Fin n → R) (row : ∀ i, F.Row (zone i) (u i) (v i))
    (pair : Pairwise (fun i j => Disjoint (zone i) (zone j)))
    : ∃ s a b e, F.Block s a b e := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have zu : F.Zone (⋃ i, zone i) :=
    ⟨finite_iUnion fun i => (row i).finite, disjoint_iUnion_right.mpr fun i => (row i).fresh⟩
  obtain ⟨j, hd, z⟩ := zu.freshColor
  obtain ⟨C⟩ := HasCodes.code (R := R) j hn hk
  have hj := mem_insert j (⋃ i, zone i)
  have all i := subset_iUnion zone i
  have mono i := (all i).trans (subset_insert j _)
  have lu i := (row i).loc_u.mono (F.field_mono (all i))
  have lv i := (row i).loc_v.mono (union_subset_union Subset.rfl (all i))
  have hu i := (lu i).mono hd
  have play :=
    intoPlay C.toCells z hd lu lv (fun i => (row i).wing_v)
      (Mix.average C.toCells hu hj (fun i => (row i).mix.mono (F.region_mono (mono i)) (mono i)))
      (Finset.expect_le Finset.univ_nonempty fun i _ => (row i).high)
      (Finset.expect_le Finset.univ_nonempty fun i _ => (row i).err)
  refine ⟨
    _,
    _,
    _,
    _,
    play,
    C.code_idem,
    C.code_loc.mono (singleton_subset_iff.mpr hj),
    ⟨_, hj⟩,
    C.code_mass.trans rate,
    ?_
  ⟩
  intro W hW
  have hrow i : C.cell i * C.roll u = u i * C.cell i :=
    (cell_sum C.meas u i).trans ((C.loc i).comm (hu i) disjoint_compl_right).eq
  refine Kernel.bound_of_variance C _ _ u hrow
    (fun i => (zone i)ᶜ)
    ?_ ?_
    (fun i => hW.mono (compl_subset_compl.mpr (mono i)))
    (hW.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hj))) ?_ hn hk F.κ_pos.le ?_
  · exact fun i h => hd (.inr (.inr (all i h))) rfl
  · intro i j ne
    apply (row j).loc_u.mono
    rw [field, ← union_assoc]
    exact union_subset (row i).away (fun _ hj hi => disjoint_left.mp (pair ne) hi hj)
  · rw [rate]
    exact fun i => (row i).low
  · rw [rate]
    exact budget

theorem amplifyRows
    [HasCodes R]
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (large : 1 ≤ F.κ ^ 2 * n) (rate : k / (n : ℝ) = F.rate)
    (zone : Fin n → Set ℕ) (u v : Fin n → R) (row : ∀ i, F.Row (zone i) (u i) (v i))
    (pair : Pairwise (fun i j => Disjoint (zone i) (zone j)))
    : ∃ s a b e, F.Block s a b e := by
  exact amplifyRows_of_variance hn hk (Kernel.variance_of_large large F.rate) rate zone u v row pair

theorem Seed.amplify
    [HasCodes R] [Nonempty I]
    {u v : I → R} (h : F.Seed s u v)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (large : 1 ≤ F.κ ^ 2 * n) (rate : k / (n : ℝ) = F.rate)
    : ∃ t a b e, F.Block t a b e := by
  obtain ⟨_, _, _, row⟩ := h.toRow
  obtain ⟨_, _, _, rows, pair⟩ := row.copies n
  exact amplifyRows hn hk large rate _ _ _ rows pair

/-- A seed cannot demand more output than the mass of the top cut. -/
theorem Seed.rate_le_one [Nonempty I] {u v : I → R} (h : F.Seed s u v) : F.rate ≤ 1 := by
  have bound := (h.low ⊤ Cut.local_top).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ => out.le (u i) ⊤)
  simpa only [mass_top, mul_one] using bound

/-- Only the rational rate is prescribed. A common multiple supplies enough
independent rows without changing that rate. -/
theorem Seed.amplify_of_rate
    [HasCodes R] [Nonempty I]
    {u v : I → R} (h : F.Seed s u v)
    {n k : ℕ} (hn : 0 < n) (rate : k / (n : ℝ) = F.rate)
    : ∃ t a b e, F.Block t a b e := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : k ≤ n := by
    exact_mod_cast (div_le_one hn').mp (rate.le.trans h.rate_le_one)
  have scale : 0 < F.κ ^ 2 * n := mul_pos (pow_pos F.κ_pos 2) hn'
  obtain ⟨l, hl⟩ := exists_nat_gt (1 / (F.κ ^ 2 * n))
  have hl' : 0 < (l : ℝ) := (div_pos zero_lt_one scale).trans hl
  have hlNat : 0 < l := by exact_mod_cast hl'
  refine h.amplify (Nat.mul_pos hn hlNat) (Nat.mul_le_mul_right l hk) ?_ ?_
  · rw [Nat.cast_mul, ← mul_assoc, mul_comm _ (l : ℝ)]
    exact ((div_lt_iff₀ scale).mp hl).le
  · rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hl'.ne', rate]

end Frame
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
