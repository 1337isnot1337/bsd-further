/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Double

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

variable (j : Shift J) (m : ℕ)

abbrev B (σ : Gal(K/ℚ)) := P.β (j, σ) ^ m

lemma prod_B : ∏ σ, P.B j m σ = P.X j ^ m := by
  rw [P.X_prod, ← Finset.prod_pow]

lemma B_dvd (σ) : P.B j m σ ∣ P.X j ^ m :=
  pow_dvd_pow_of_dvd (P.beta_dvd_X (j,σ)) _

lemma clean_B (σ) : P.Clean (P.B j m σ) := (P.clean_beta _).pow _

variable {σ : Gal(K/ℚ)} {s : Finset (Gal(K/ℚ))}

lemma fork_pair {τ : Gal(K/ℚ)} (ne : σ ≠ τ) : P.Fork (P.B j m σ) (P.B j m τ) :=
  (P.fork_beta (fun h : (j, σ) = (j, τ) => ne (congrArg Prod.snd h))).powers m m

lemma fork_B (h : σ ∉ s) : P.Fork (P.B j m σ) (∏ τ ∈ s, P.B j m τ) :=
  fork_prod (P.clean_B ..) fun τ ht =>
    P.fork_pair j m (fun e => h (e.symm ▸ ht))

lemma combine_B {a b : P.F}
    (e : ∀ σ, P.atX (P.B j m σ) a = P.atX (P.B j m σ) b) :
    P.atX (P.X j ^ m) a = P.atX (P.X j ^ m) b := by
  rw [P.atX_eq, ← P.prod_B, map_prod]
  exact Fintype.prod_dvd_of_coprime (fun _ _ ne => (P.fork_pair j m ne).cop)
    (fun σ => P.atX_eq.mp (e σ))

open Classical

def other (σ : Gal(K/ℚ)) : P.T := ∏ τ ∈ Finset.univ.erase σ, P.B j m τ

def projector (σ : Gal(K/ℚ)) : P.F := P.focusOn (P.B j m σ) (P.other j m σ)

lemma fork_other (σ) : P.Fork (P.B j m σ) (P.other j m σ) :=
  P.fork_B _ _ (Finset.notMem_erase _ _)

lemma mul_other (σ) : P.B j m σ * P.other j m σ = P.X j ^ m := by
  rw [← P.prod_B]
  exact Finset.mul_prod_erase _ _ (Finset.mem_univ _)

def stitch : (Gal(K/ℚ) → P.F) →ₗ[P.F] P.F := ∑ σ, P.projector j m σ • LinearMap.proj σ

lemma stitch_eq (a) :
    P.stitch j m a = ∑ σ, P.projector j m σ * a σ := by simp [stitch]

lemma stitch_at (a) (σ) :
    P.atX (P.B j m σ) (P.stitch j m a) = P.atX (P.B j m σ) (a σ) := by
  rw [P.stitch_eq, map_sum, Finset.sum_eq_single σ]
  · rw [map_mul,projector,(P.fork_other j m σ).focus.1,one_mul]
  · intro τ _ ne
    have d : P.B j m σ ∣ P.other j m τ :=
      Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_univ _⟩)
    rw [map_mul,projector,P.atX_mono_zero d (P.fork_other j m τ).focus.2, zero_mul]
  · simp

/-- Reducing a stitched value from precision n to m gives the same residue
as stitching at precision m, for m ≤ n. -/
lemma stitch_mod {n : ℕ} (h : m ≤ n) (a : Gal(K/ℚ) → P.F) :
    P.atX (P.X j ^ m) (P.stitch j m a) = P.atX (P.X j ^ m) (P.stitch j n a) := by
  apply P.combine_B
  intro σ
  rw [P.stitch_at]
  exact (P.atX_mono (pow_dvd_pow _ h) (P.stitch_at j n a σ)).symm

end OAI.NumberTheory.RankCircuits.WPrism
