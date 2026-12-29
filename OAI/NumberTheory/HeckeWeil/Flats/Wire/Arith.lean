/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Nat

/-!
# More circuit arithmetic

In particular quadratic bound via long multiplication / division, only linear
overhead for summing, and Fin operations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

variable {σ α : Type} {D : Deck σ} {x y : σ → ℕ} {k l n : ℕ}

namespace Cost
variable [Finite σ]

/-- Scan prefixes of x, computing f for each. -/
lemma bitloop [Bus α] (x : σ → ℕ) (f : σ → ℕ → α)
    (start : Cost D (fun s => f s 0) k)
    (step : ∀ i : ℕ, Cost (D.add (fun s => f s (x s / 2 ^ i / 2)))
      (fun s => f s (x s / 2 ^ i)) l) :
    Cost D (fun s => f s (x s)) (k + span x * l) := by
  -- After j steps the prefix omits the last span x - j bits.
  let state (s : σ) (j : Fin (span x + 1)) := f s (x s / 2 ^ (span x - j.val))
  have init : Cost D (fun s => state s 0) k := by
    apply start.congr
    intro s
    simp [state, Nat.div_eq_of_lt (span_lt x s)]
  have scan : Cost D state (k + ∑ _ : Fin (span x), l) := by
    apply Cost.loop state (ks := fun _ => l) init
    intro j
    have last : span x - j.val = span x - (j.val + 1) + 1 := by omega
    simp only [state, Fin.val_castSucc, Fin.val_succ, last, pow_succ,
      ← Nat.div_div_eq_div_mul]
    exact step _
  simpa [state] using scan.eval (Fin.last (span x))

omit [Finite σ] in
private lemma mul_rec (a b : ℕ) :
    2 ^ 1 * (a / 2 * b) + (if a.testBit 0 then b else 0) = a * b := by
  conv =>
    rhs
    rw [ALU.recLow a, Nat.bit_val, add_mul, mul_assoc]
  simp [ALU.low, Bool.toNat, Bool.cond_eq_ite, ite_mul]

@[wire_rule] lemma mulNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s * y s)
      (k + l + span x * (shield 2048 * (1 + span x + span y))) := by
  apply hx.bind₂ hy
  rw [← zero_add (span x * _)]
  refine bitloop x (fun s a => a * y s) (by simp only [zero_mul]; wire; oom) ?_
  intro i
  refine Cost.congr ?_ (fun s => mul_rec ..)
  wire; oom

@[oom_hint] lemma bit_le (b : Bool) (x : ℕ) : Nat.bit b x ≤ 2 * x + 1 := by
  rw [Nat.bit_val]
  exact Nat.add_le_add_left (Bool.toNat_le b) _

private lemma div_rec (a b : ℕ) :
    (let z := (a / 2 / b, a / 2 % b)
     let r := Nat.bit (a.testBit 0) z.2
     let c := decide (0 < b ∧ b ≤ r)
     (Nat.bit c z.1, if c then r - b else r)) = (a / b, a % b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa [ALU.low, Nat.bit] using (ALU.recLow a).symm
  dsimp only
  set r := Nat.bit (a.testBit 0) (a / 2 % b)
  -- Doubling the quotient leaves r to account for. One subtraction suffices.
  have balance : r + b * (2 * (a / 2 / b)) = a := by
    unfold r
    rw [Nat.mul_left_comm b 2, ← Nat.bit_false_apply, ← Nat.bit_add', Nat.mod_add_div]
    exact (ALU.recLow a).symm
  have bound : r < 2 * b := by
    apply (bit_le _ _).trans_lt
    have := Nat.mod_lt (a / 2) hb
    omega
  symm
  rw [Prod.mk.injEq, Nat.div_mod_unique hb]
  by_cases carry : b ≤ r
  · simp [hb, carry, Nat.mul_add]
    omega
  · simpa [hb, carry] using And.intro balance (Nat.lt_of_not_ge carry)

lemma qrNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => (x s / y s, x s % y s))
      (k + l + span x * (shield 65536 * (1 + span x + span y))) := by
  apply hx.bind₂ hy
  rw [← zero_add (span x * _)]
  refine bitloop x (fun s a => (a / y s, a % y s))
    (by simp only [Nat.zero_div, Nat.zero_mod]; wire; oom) ?_
  intro i
  refine Cost.congr ?_ (fun s => div_rec ..)
  wire; oom

@[wire_rule] lemma divNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s / y s)
      (k + l + span x * (shield 65536 * (1 + span x + span y))) :=
  (qrNat hx hy).fst

@[wire_rule] lemma modNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s % y s)
      (k + l + span x * (shield 65536 * (1 + span x + span y))) :=
  (qrNat hx hy).snd

private lemma span_mono (h : ∀ s, x s ≤ y s) : span x ≤ span y :=
  Nat.clog_mono_right 2 (Nat.succ_le_succ (peak_le fun s => (h s).trans (le_peak y s)))

/-- If the sum of magnitudes fits in n bits, so do both inputs to each addition.
Charge a uniform cost c per summand. -/
lemma sumBounded {β : Type} [AddCommMonoid β] [Bus β] {f : σ → α → β} {ks : α → ℕ}
    (t : Finset α) (h : ∀ i, Cost D (fun s => f s i) (ks i))
    (size : β → ℕ) (triangle : ∀ (u : Finset α) (g : α → β),
      size (u.sum g) ≤ ∑ i ∈ u, size (g i))
    (bound : span (fun s => ∑ i ∈ t, size (f s i)) ≤ n)
    {c : ℕ} (add : ∀ {x y : σ → β} {k l : ℕ},
      span (fun s => size (x s)) ≤ n → span (fun s => size (y s)) ≤ n →
      Cost D x k → Cost D y l → Cost D (fun s => x s + y s) (k + l + c)) :
    Cost D (fun s => t.sum (f s)) (t.sum ks + t.card * c) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using Cost.const D (0 : β)
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi] at bound ⊢
    have head : span (fun s => size (f s i)) ≤ n :=
      (span_mono fun s => Nat.le_add_right _ (∑ j ∈ t, size (f s j))).trans bound
    have tail : span (fun s => ∑ j ∈ t, size (f s j)) ≤ n :=
      (span_mono fun s => Nat.le_add_left _ (size (f s i))).trans bound
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, ← add_assoc, add_assoc (ks i)]
    exact add head ((span_mono fun s => triangle t (f s)).trans tail) (h i) (ih tail)

@[wire_rule] lemma sumNat {f : σ → α → ℕ} {ks : α → ℕ}
    (t : Finset α) (h : ∀ i, Cost D (fun s => f s i) (ks i)) :
    Cost D (fun s => t.sum (f s))
      (t.sum ks + t.card * (16 * span (fun s => t.sum (f s)))) := by
  refine sumBounded t h id (fun _ _ => le_rfl) le_rfl ?_
  intro x y k l hx hy cx cy
  exact (addNat cx cy).le (Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le hx hy)) _)

end Cost

attribute [wire_rule] tally
attribute [oom_hint] Finset.card_univ

namespace Gates

lemma via_fin [Bus α] (f : α → Fin n)
    (h : Gates (fun x => (f x).val) k) : Gates f k :=
  Cost.fin (fun x => (f x).isLt) h

@[wire_rule] lemma finAdd :
    Gates (fun p : Fin n × Fin n => p.1 + p.2) (shield 8192 * (1 + Nat.clog 2 n)) := by
  apply via_fin; simp only [Fin.val_add_eq_ite]; wire; oom

@[wire_rule] lemma fin_lt :
    Gates (fun p : Fin n × Fin n => p.1 < p.2) (128 * (1 + Nat.clog 2 n)) := by
  change Gates (fun p : Fin n × Fin n => p.1.val < p.2.val) _
  wire; oom

@[wire_rule] lemma fin_le :
    Gates (fun p : Fin n × Fin n => p.1 ≤ p.2) (128 * (1 + Nat.clog 2 n)) := by
  change Gates (fun p : Fin n × Fin n => p.1.val ≤ p.2.val) _
  wire; oom

attribute [wire_rule] Fin.cast Fin.castLE Fin.castLT Fin.castAdd Fin.castSucc
  Fin.addNat Fin.natAdd Fin.ofNat Fin.rev Fin.pred Fin.subNat

end Gates

end OAI.NumberTheory.HeckeWeil.Flats
