/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Coffer.Cash
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.FiniteGeneration
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality

/-!
# Stock up

It suffices to stock the payouts for each letter separately.
Closing the stock under multiplication funds all words in the
alphabet. Then take the nonnegative weight cut.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical
open Filter Multiplicative

/-- A payout token: length, object and weight. -/
abbrev Token (K S : Type) [Field K] := (Multiplicative ℕ × Obj K S) × Multiplicative ℤ

variable {K S : Type} [Field K] {I : Type*}

/-- Issue a token. -/
abbrev issue (n : ℕ) (x : Obj K S) (j : ℤ) : Token K S := ((ofAdd n, x), ofAdd j)

/-- Tokens meeting the price cut; only unit object at zero length. -/
def Policy.bank (P : Policy K S I) (b : I → ℝ) : Submonoid (Token K S) where
  carrier :=
    {t | P.within (fun i => toAdd t.1.1 * b i) t.1.2 (toAdd t.2) ∧
      (toAdd t.1.1 = 0 → t.1.2 = 1)}
  one_mem' := by
    refine ⟨fun i => ?_, fun _ => rfl⟩
    change P.price i 1 + _ ≤ _
    simp
  mul_mem' := by
    rintro ⟨⟨n, x⟩, j⟩ ⟨⟨m, y⟩, k⟩ ⟨h, hx⟩ ⟨g, hy⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, Nat.cast_add]
      linarith only [h i, g i, (P.price i).mul_le x y]
    · change toAdd (n * m) = 0 → x * y = 1
      rw [toAdd_mul]
      intro e
      rcases Nat.add_eq_zero_iff.mp e with ⟨a, b⟩
      exact (congrArg₂ (· * ·) (hx a) (hy b)).trans (one_mul _)

/-- Payouts from an inventory, at a given length. -/
def issues (M : Submonoid (Token K S)) (n : ℕ) : Accept K S := fun x j => issue n x j ∈ M

variable [NumberField K] [Ports K]

private def reserve (P : Policy K S I) (b : I → ℝ) (s : Set (Token K S)) : Submonoid (Token K S) :=
  Submonoid.closure (s ∩ P.bank b)

variable {P : Policy K S I} {b : I → ℝ} {a δ : ℝ}

/-- Collect the finitely many payouts from each letter. -/
theorem stock {A : Alpha K S} (hf : A.Finite) (hb : A ⊆ P.paid a δ b)
    : ∃ M : Submonoid (Token K S),
      M.FG ∧ M ≤ P.bank b ∧ ∀ n, ∀ x ∈ Words A n, Backed x (n * a) (n * δ) (issues M n) := by
  let : Finite A := hf
  have key : ∀ᶠ s : Finset (Token K S) in atTop, ∀ p : A, 0 < p.val.1 →
      Backed p.val.2 (p.val.1 * a) (p.val.1 * δ) (issues (reserve P b s) p.val.1) := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun hn => ?_
    have h : Backed p.val.2 (p.val.1 * a) (p.val.1 * δ)
        (P.within fun i => p.val.1 * b i) := hb p.property
    apply h.finite_mono
    intro y j _ hy
    filter_upwards [eventually_finset_mem_atTop (issue p.val.1 y j)] with s hs
    exact Submonoid.subset_closure ⟨hs, hy, fun z => (hn.ne' z).elim⟩
  obtain ⟨s, hs⟩ := key.exists
  let M := reserve P b s
  refine ⟨M, ?_, Submonoid.closure_le.mpr Set.inter_subset_right, fun n x hx => ?_⟩
  · have f := s.finite_toSet.inter_of_left (P.bank b)
    exact ⟨f.toFinset, by rw [f.coe_toFinset]; rfl⟩
  refine word_induction (p := fun m y => Backed y (m * a) (m * δ) (issues M m)) hx ?_ ?_ ?_
  · simpa only [Nat.cast_zero, zero_mul] using
      (Backed.one (W := issues M 0) (Submonoid.one_mem M))
  · exact fun m y hm hy => hs ⟨(m, y), hy⟩ hm
  · intro l u m v hu hv
    rw [Nat.cast_add, add_mul, add_mul]
    exact hu.mul hv fun _ _ _ _ hr hs _ => M.mul_mem hr hs

omit [NumberField K] [Ports K] in
/--
Nonnegative-weight payouts from the stock have a uniform finite
alphabet at the target prices.
-/
theorem withdraw {M : Submonoid (Token K S)} (fg : M.FG) (ok : M ≤ P.bank b)
    : ∃ B : Alpha K S,
      B.Finite ∧ (∀ n x, (n, x) ∈ B → ∀ i, P.price i x ≤ n * b i)
        ∧ ∀ n x j, issues M n x j → 0 ≤ j → x ∈ Words B n := by
  let w : Token K S →* _ := MonoidHom.snd _ _
  obtain ⟨s, hs⟩ := fg_cut w fg
  let B : Alpha K S := (fun t => (toAdd t.1.1, t.1.2)) '' (s : Set (Token K S))
  have good (t) (ht : t ∈ (s : Set (Token K S))) : t ∈ P.bank b ∧ 0 ≤ toAdd t.2 := by
    have h : t ∈ cut w M := by rw [← hs]; exact Submonoid.subset_closure ht
    exact ⟨ok h.1, h.2⟩
  refine ⟨B, s.finite_toSet.image _, ?_, ?_⟩
  · rintro n x ⟨t, ht, e⟩ i
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨⟨h, _⟩, pos⟩ := good t ht
    refine le_trans ?_ (h i)
    exact le_add_of_nonneg_right (mul_nonneg (P.nonneg _) (by exact_mod_cast pos))
  · have all (t) (ht : t ∈ cut w M) : t.1.2 ∈ Words B (toAdd t.1.1) := by
      rw [← hs] at ht
      induction ht using Submonoid.closure_induction with
      | mem t ht =>
        rcases Nat.eq_zero_or_pos (toAdd t.1.1) with hz | hp
        · rw [(good t ht).1.2 hz, hz]; exact word_one
        · exact word_single ⟨t, ht, rfl⟩ hp
      | one => exact word_one
      | mul _ _ _ _ h k => exact word_mul h k
    exact fun n x j h hj => all (issue n x j) ⟨h, hj⟩

/--
Cash a funded ticket using a single finite alphabet (uniform as
power varies), with small overhead rate.
-/
theorem redeem
    {A : Alpha K S} (hf : A.Finite) (r : Raw K S)
    {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) (room : a + ε / 2 + c + 2 * bits r.X ≤ 0)
    (hb : A ⊆ P.paid a (ε / 4) b)
    : ∃ B : Alpha K S,
      B.Finite ∧ (∀ n x, (n, x) ∈ B → ∀ i, P.price i x ≤ n * b i)
        ∧ ∀ᶠ n in atTop,
            DualBound (Words A n) (c * n) (ε / 2 * n) (r.obj ^ n) →
            DualBound (Words B n) (c * n) (ε * n) (r.obj ^ n) := by
  obtain ⟨M, fg, ok, stock⟩ := stock hf hb
  obtain ⟨B, fb, cheap, bank⟩ := withdraw fg ok
  refine ⟨B, fb, cheap, ?_⟩
  have hd : 0 < ε / 4 := by positivity
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually
    (eventually_gt_atTop (bits (Till K)))] with n h2
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket (L := r.lay.pow n) (t := tpow r.val n)
  rw [show ε * n = ε / 2 * n + ε / 2 * n by ring]
  refine (t _ _ _ rfl).trans (fun w hw => ?_)
  by_cases hn : (Raw.of (r.lay.pow n) w).obj = 0
  · rw [show w = 0 from Raw.obj_zero.mp hn]
    exact Tests.zero ..
  have g := stock n _ hw hn (r.lay.pow n) w rfl
  refine (g.exit (by positivity) (mul_nonneg hc.le (Nat.cast_nonneg n)) ?_
    (fun y j hy _ hj => bank n y j hy hj)).mono Set.Subset.rfl le_rfl ?_
  · rw [bits_fun, Nat.card_fin]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) room, h2,
      bits_nonneg (Till K)]
  · linarith only [h2]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
