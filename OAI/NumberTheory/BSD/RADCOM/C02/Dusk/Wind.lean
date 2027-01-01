/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.W.Depth
public import OAI.NumberTheory.RankCircuits.WAction

/-! # Projections on unilateral ghosts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
namespace Coil
open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes}
local notation "q" => (p.val : ℝ)

variable (M : Model S (Cp p)) (F : Frame S) {U : Set F.M}
variable {k : ℕ}

lemma seg_ghosts (h : IsCell U) (a) (j : ℤ) :
    seg M F (q^j • U) (ghosts j a) = ghosts j (M.wact.e F U a) := by
  rw [ghosts_eq_window, ghosts_eq_window, M.window_e F h]

lemma step_seg_support (h : IsCell U) {x} (hx : seg M F U x = x) :
    seg M F (q • U) (step p x) = step p x := by
  have fix (n : ℕ) : M.act.e F (q^n • U) (x n) = x n := congrFun hx n
  funext n
  have a := M.act.pow_support F (h.smul (pow_pos (W.q_pos p) n))
    (fix n) _ p.prop.ne_zero
  rw [smul_smul, ← pow_succ'] at a
  rw [seg_apply, step_apply, map_smul, map_sub,
    smul_smul, ← pow_succ, fix, a]

/-- Tent precision predicate (profile given by two lines). -/
def Crest (k : ℕ) (w : F.M) (a b : ℝ) (x : ℕ → M.A) :=
  ∀ U,
    IsCell U
      → ∀ d : ℝ,
        0 < d → (∀ z ∈ U, d ≤ min (-a + ⟪w,z⟫) (b - ⟪w,z⟫)) → Prec p Height k d (seg M F U x)

variable {w : F.M} {a b : ℝ}

lemma crest_zero (x) : Crest M F 0 w a b x :=
  fun _ _ _ _ _ => trivial

lemma crest_smul (x) {t : ℝ} (ht : 0 < t) :
    Crest M F k w (t*a) (t*b) x ↔
      ∀ U, IsCell U → ∀ d : ℝ, 0 < d →
        (∀ z ∈ U, d ≤ min (-a+⟪w,z⟫) (b-⟪w,z⟫)) →
        Prec p Height k (t*d) (seg M F (t • U) x) := by
  have m (d : ℝ) (z : F.M) :
      (t*d ≤ min (-(t*a)+⟪w,t • z⟫) (t*b-⟪w,t • z⟫)) ↔
      (d ≤ min (-a+⟪w,z⟫) (b-⟪w,z⟫)) := by
    rw [real_inner_smul_right,← mul_neg, ← mul_add, ← mul_sub,
      ← mul_min_of_nonneg _ _ ht.le,mul_le_mul_iff_right₀ ht]
  constructor
  · intro hx U hu d hd dom
    refine hx _ (hu.smul ht) _ (mul_pos ht hd) ?_
    rintro _ ⟨z,hz,rfl⟩; exact (m ..).mpr (dom _ hz)
  · intro hx U hu d hd dom
    obtain ⟨U,rfl⟩ : ∃ V, U = t • V := ⟨t⁻¹ • U, (smul_inv_smul₀ ht.ne' _).symm⟩
    obtain ⟨d,rfl⟩ : ∃ b, d = t*b := ⟨t⁻¹*d,(mul_inv_cancel_left₀ ht.ne' _).symm⟩
    refine hx U ?_ d (pos_of_mul_pos_right hd ht.le)
      (fun z hz => (m d z).mp (dom _ ⟨z,hz,rfl⟩))
    simpa only [inv_smul_smul₀ ht.ne'] using hu.smul (inv_pos.mpr ht)

lemma crest_next {x : ℕ → M.A} {l r} (e : x 0 = l+r)
    (hl : Crest M F (k+1) w a b (tick p l))
    (hr : Crest M F (k+1) w a b (tick p r)) :
    Crest M F k w (q*a) (q*b) (nextSeq p x l r) ↔ Crest M F (k+1) w a b x := by
  rw [crest_smul M F _ (W.q_pos p), Crest]
  refine forall_congr' fun U => forall_congr' fun hu => forall_congr' fun d =>
    forall_congr' fun hd => forall_congr' fun dom => ?_
  exact seg_next M F e (hl U hu d hd dom) (hr U hu d hd dom)

lemma crest_ghosts (j : ℤ) (x)
    (hj : ∀ i : ℕ, i < k → q^(j+i)*((b-a)/2) ≤ Real.log q) :
    Crest M F k w (q^j*a) (q^j*b) (ghosts j x) ↔
      ∀ U, IsCell U → ∀ d : ℝ, 0 < d →
        (∀ z ∈ U, d ≤ min (-a+⟪w,z⟫) (b-⟪w,z⟫)) →
        W.Deep k d (M.wact.e F U x) := by
  rw [crest_smul M F _ (W.qpow_pos p j)]
  refine forall_congr' fun U => forall_congr' fun hu => forall_congr' fun d =>
    forall_congr' fun _ => forall_congr' fun dom => ?_
  rcases Set.eq_empty_or_nonempty U with e|⟨z,hz⟩
  · rw [e,Set.smul_set_empty,M.wact.empty,
      show seg M F ∅ _ = 0 by ext; simp [M.act.empty]]
    exact iff_of_true ((layers_deep.prec ..).zero _) W.deep_zero
  rw [seg_ghosts M F hu]
  exact precise_ghosts (fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (show d ≤ (b-a)/2 by
      obtain ⟨l,r⟩ := le_min_iff.mp (dom z hz); linarith) (W.qpow_pos ..).le)
    (hj _ hi))
