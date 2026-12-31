/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Bin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable
  {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

/-- Fixed by the pⁿ-th powers. -/
def Period (D : ι → End ℤ_[p] H) (n : ℕ) (x : H) : Prop := ∀ i, ((D i + 1) ^ (p.val ^ n)) x = x

lemma Period.next (hx : Period D n x) : Period D (n+1) x := by
  intro i
  rw [pow_succ, pow_mul]
  suffices h : ∀ k : ℕ, (((D i + 1) ^ (p.val ^ n)) ^ k) x = x from h p.val
  intro k
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, End.mul_apply, hx i, ih]

/-- The period test only needs torsion of the augmentation images. -/
lemma period_iff_kill_of_torsion_diff (hx : ∀ i, p.val • D i x = 0) :
    Period D n x ↔ ∀ i, (D i ^ (p.val ^ n)) x = 0 :=
  forall_congr' fun i => OrbitDifference.period_iff_kill (D i) p.property (hx i) n

lemma period_iff_kill (hx : p.val • x = 0) :
    Period D n x ↔ ∀ i, (D i ^ (p.val ^ n)) x = 0 := by
  apply period_iff_kill_of_torsion_diff
  intro i
  rw [← map_nsmul, hx, map_zero]

lemma Cool.period_of (hx : Cool D d x) (z : p.val • x = 0) (hd : d ≤ p.val ^ n) :
    Period D n x := by
  apply (period_iff_kill z).mpr
  intro i
  exact cool_zero_iff.mp ((hx.iterate i _).mono (by omega))

/-- Bounded torsion, periodic part. -/
def vault (D : ι → End ℤ_[p] H) (m n : ℕ) : Submodule ℤ_[p] H where
  carrier := {x | p.val ^ m • x = 0 ∧ Period D n x}
  zero_mem' := ⟨smul_zero _, fun _ => map_zero _⟩
  add_mem' hx hy :=
    ⟨by rw [smul_add, hx.1, hy.1, add_zero], fun i => by rw [map_add, hx.2 i, hy.2 i]⟩
  smul_mem' _ _ hx := ⟨by rw [smul_comm, hx.1, smul_zero], fun i => by rw [map_smul, hx.2 i]⟩

lemma mem_vault : x ∈ vault D m n ↔ p.val ^ m • x = 0 ∧ Period D n x := Iff.rfl

lemma mem_vault_one : x ∈ vault D 1 n ↔ p.val • x = 0 ∧ Period D n x := by
  rw [mem_vault, pow_one]

/-- Centrality one-period back. -/
def Cadence (D : ι → End ℤ_[p] H) : Prop :=
  ∀ ⦃n x⦄,
    Period D (n + 1) x
      → ∀ i j, ((D i + 1) ^ (p.val ^ n)) (D j x) = D j (((D i + 1) ^ (p.val ^ n)) x)

lemma Cadence.holds (c : Cadence D) : Holds D (vault D m n) := by
  intro j x hx
  obtain ⟨z, u⟩ := mem_vault.mp hx
  exact ⟨by rw [← map_nsmul, z, map_zero],
    fun i => by rw [c u.next i j, u i]⟩

/-- If a central operator on M has nth power zero, a depth bound d on its
kernel in M gives the bound d * n on M. -/
lemma depth_of_kernel (hm : Holds D M) (T : End ℤ_[p] H)
    (stable : ∀ x ∈ M, T x ∈ M)
    (central : ∀ x ∈ M, ∀ i, T (D i x) = D i (T x))
    (nil : ∀ x ∈ M, (T ^ n) x = 0)
    (base : ∃ d, ∀ x ∈ M ⊓ LinearMap.ker T, Cool D d x) :
    ∃ d, ∀ x ∈ M, Cool D d x := by
  obtain ⟨d, hd⟩ := base
  have commute (x) (hx : x ∈ M) (l) : T (word D l x) = word D l (T x) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [word_cons, End.mul_apply, End.mul_apply, ← ih]
      cases i with
      | none => simp [End.natCast_apply]
      | some i => exact central _ (hm.read l hx) i
  refine ⟨d * n, fun x hx => ?_⟩
  have z := nil x hx
  clear nil
  induction n generalizing x with
  | zero =>
    rw [pow_zero, End.one_apply] at z
    rw [z]
    exact cool_zero _ _
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at z
    have hy := ih (T x) (stable x hx) z
    -- After d * n letters the image of x lies in the kernel of T.
    rw [Nat.mul_succ, Nat.add_comm, cool_add_iff]
    intro l hl
    exact hd _ ⟨hm.read l hx, LinearMap.mem_ker.mpr ((commute x hx l).trans (hy l hl))⟩

lemma Cadence.bound_one [Fintype ι] (c : Cadence D) (n : ℕ) :
    ∃ d, ∀ x ∈ vault D 1 n, Cool D d x := by
  classical
  induction n with
  | zero =>
    refine ⟨1, fun x hx => ?_⟩
    obtain ⟨z, u⟩ := mem_vault_one.mp hx
    exact cool_one_iff'.mpr ⟨z, by simpa using (period_iff_kill z).mp u⟩
  | succ n ih =>
    -- On p-torsion the common kernel of the powers D i ^ (p^n) has period dividing p^n.
    -- At level n + 1 these powers are central, so we can remove one condition at a time.
    let T (i : ι) := D i ^ (p.val ^ n)
    have lift (s : Finset ι) (M : Submodule ℤ_[p] H) (hm : Holds D M)
        (sub : M ≤ vault D 1 (n+1))
        (base : ∃ d, ∀ x ∈ M, (∀ i ∈ s, T i x = 0) → Cool D d x) :
        ∃ d, ∀ x ∈ M, Cool D d x := by
      induction s using Finset.induction_on generalizing M with
      | empty => simpa using base
      | @insert i s _ step =>
        have central (x) (hx : x ∈ M) (j) : T i (D j x) = D j (T i x) := by
          obtain ⟨z, u⟩ := mem_vault_one.mp (sub hx)
          have zy := (mem_vault_one.mp (sub (hm j hx))).1
          unfold T
          rw [← char_p z D, ← char_p zy D, map_sub, c u i j]
        refine depth_of_kernel (n := p.val) hm (T i) ?_ central ?_ ?_
        · intro x hx
          simpa only [word_replicate, letter_some] using
            hm.read (List.replicate (p.val ^ n) (some i)) hx
        · intro x hx
          obtain ⟨z, u⟩ := mem_vault_one.mp (sub hx)
          unfold T
          rw [← pow_mul, ← pow_succ]
          exact (period_iff_kill z).mp u i
        · refine step _ ?_ (inf_le_left.trans sub) ?_
          · rintro j x ⟨hx, hk⟩
            refine ⟨hm j hx, LinearMap.mem_ker.mpr ?_⟩
            rw [central x hx j, LinearMap.mem_ker.mp hk, map_zero]
          · obtain ⟨d, hd⟩ := base
            refine ⟨d, fun x hx rest => hd x hx.1 ?_⟩
            exact (Finset.forall_mem_insert _ _ _).mpr ⟨hx.2, rest⟩
    obtain ⟨d, hd⟩ := ih
    refine lift Finset.univ _ c.holds le_rfl ⟨d, fun x hx kernel => hd x ?_⟩
    have z := (mem_vault_one.mp hx).1
    exact mem_vault_one.mpr ⟨z, (period_iff_kill z).mpr (fun i => kernel i (Finset.mem_univ i))⟩

lemma Cadence.bound [Fintype ι] (c : Cadence D) (m n : ℕ) :
    ∃ d, ∀ x ∈ vault D m n, Cool D d x := by
  refine depth_of_kernel (n := m) c.holds (p.val : End ℤ_[p] H) ?_ ?_ ?_ ?_
  · intro x hx
    rw [End.natCast_apply]
    exact (vault D m n).nsmul_mem hx _
  · intro x _ i
    simp [End.natCast_apply]
  · intro x hx
    rw [← Nat.cast_pow, End.natCast_apply]
    exact hx.1
  · obtain ⟨d, hd⟩ := c.bound_one n
    refine ⟨d, fun x hx => hd x (mem_vault_one.mpr ⟨?_, hx.1.2⟩)⟩
    simpa only [End.natCast_apply] using LinearMap.mem_ker.mp hx.2

end OAI.NumberTheory.RankCircuits.XL.Iw
