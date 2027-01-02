/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Bus

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

instance : Bus ℕ where
  Pin := ℕ
  send := Nat.testBit
  inj _ _ h := Nat.eq_of_testBit_eq (congrFun h)

variable {σ : Type} {D : Deck σ} {n k l : ℕ}

@[wire_rule] lemma Gates.testBit (i : ℕ) :
    Gates (fun x : ℕ => x.testBit i) 0 :=
  Cost.zero_bool.mpr (.inl ⟨i, rfl⟩)

lemma high_fin (x : Fin n) (i : ℕ) (h : Nat.clog 2 n ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide)).mp h))

lemma ext_low_fin (x y : Fin n) (b : ℕ) (hb : Nat.clog 2 n ≤ b)
    (h : ∀ i : Fin b, x.val.testBit i = y.val.testBit i) : x = y := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  rcases lt_or_ge i b with hl | hg
  · exact h ⟨i, hl⟩
  · rw [high_fin x i (hb.trans hg), high_fin y i (hb.trans hg)]

instance : Bus (Fin n) where
  Pin := Fin (Nat.clog 2 n)
  send x i := x.val.testBit i
  inj x y h := ext_low_fin x y _ le_rfl (congrFun h)

instance : Finite (Pin (Fin n)) :=
  inferInstanceAs (Finite (Fin _))

@[oom_hint] lemma width_fin : width (Fin n) = Nat.clog 2 n :=
  Nat.card_fin _

@[wire_rule] lemma Cost.fin {x : σ → ℕ} (hf : ∀ s, x s < n) (h : Cost D x k) :
    Cost D (fun s => (⟨x s, hf s⟩ : Fin n)) k :=
  h.makes.restrict (Set.range_subset_iff.mpr fun i => ⟨Fin.val i, rfl⟩)

@[wire_rule] lemma Gates.fin_val : Gates (@Fin.val n) 0 := by
  refine Makes.free (Set.range_subset_iff.mpr fun (i : ℕ) => ?_)
  rcases lt_or_ge i (Nat.clog 2 n) with hl | hg
  · exact .inl ⟨⟨i, hl⟩, rfl⟩
  · exact .inr ⟨false, funext (fun x => (high_fin x i hg).symm)⟩

lemma Cost.fin_val {x : σ → Fin n} (h : Cost D x k) :
    Cost D (fun s => (x s).val) k :=
  h.map Gates.fin_val

/-- Shortest bit-length needed (assuming finite domain). -/
@[oom_hint] def span (x : σ → ℕ) : ℕ := Nat.clog 2 (peak x + 1)

lemma span_lt [Finite σ] (x : σ → ℕ) (s : σ) : x s < 2 ^ span x :=
  (le_peak x s).trans_lt (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _))

@[wire_rule] lemma Gates.bit : Gates (fun p : Bool × ℕ => Nat.bit p.1 p.2) 0 :=
  Makes.free (Set.range_subset_iff.mpr fun (i : ℕ) => match i with
    | 0 => .inl ⟨Sum.inl (), funext (fun _ => (Nat.testBit_bit_zero ..).symm)⟩
    | i + 1 => .inl ⟨Sum.inr i, funext (fun _ => (Nat.testBit_bit_succ ..).symm)⟩)

@[wire_rule 10000] lemma Gates.modTwo (n : ℕ) :
    Gates (fun x : ℕ => x % 2 ^ n) 0 := by
  refine Makes.free (Set.range_subset_iff.mpr fun (i : ℕ) => ?_)
  change (fun x => (x % 2 ^ n).testBit i) ∈ _
  by_cases h : i < n
  · simp only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and]
    exact .inl ⟨i, rfl⟩
  · exact .inr ⟨false, funext (fun _ => by simp [Nat.testBit_mod_two_pow, h])⟩

@[wire_rule 10000] lemma Gates.divTwo (n : ℕ) :
    Gates (fun x : ℕ => x / 2 ^ n) 0 := by
  refine Makes.free (Set.range_subset_iff.mpr fun (i : ℕ) => ?_)
  exact .inl ⟨i + n, funext (fun _ => (Nat.testBit_div_two_pow ..).symm)⟩

@[wire_rule 10000] lemma Gates.twoMul (n : ℕ) :
    Gates (fun x : ℕ => 2 ^ n * x) 0 := by
  refine Makes.free (Set.range_subset_iff.mpr fun (i : ℕ) => ?_)
  change (fun x => (2 ^ n * x).testBit i) ∈ _
  by_cases h : i ≥ n
  · simp only [Nat.testBit_two_pow_mul, h, decide_true, Bool.true_and]
    exact .inl ⟨i - n, rfl⟩
  · exact .inr ⟨false, funext (fun _ => by simp [Nat.testBit_two_pow_mul, h])⟩

@[wire_rule 10000] lemma Gates.half : Gates (fun x : ℕ => x / 2) 0 :=
  divTwo 1

@[wire_rule] lemma Gates.boolNat : Gates Bool.toNat 0 := by
  have h : Gates (fun b => Nat.bit b 0) 0 := by wire; oom
  exact h.congr (by decide)

namespace ALU

def low (x : ℕ) := x.testBit 0

def maj (a b c : Bool) := a && b || (a || b) && c

attribute [local wire_rule] low maj

/-- Addition with carry or truncated subtraction with borrow.
The first output is the final borrow, always false for addition. -/
def eval (subtract : Bool) (x y : ℕ) (b : Bool) : Bool × ℕ :=
  if subtract then (decide (x < y + b.toNat), x - (y + b.toNat))
  else (false, x + y + b.toNat)

lemma recLow (x : ℕ) : x = Nat.bit (low x) (x / 2) :=
  x.bit_testBit_zero_shiftRight_one.symm

lemma eval_rec (d : Bool) (x y : ℕ) (b : Bool) :
    (let z := eval d (x / 2) (y / 2) (maj (xor d (low x)) (low y) b)
     (z.1, Nat.bit (xor b (xor (low x) (low y)) && !z.1) z.2)) = eval d x y b := by
  -- Before truncation both operations give the same low bit. A carry contributes
  -- two to the sum, while a borrow supplies two to the minuend.
  have digits : ∀ a c b : Bool,
      a.toNat + c.toNat + b.toNat =
        2 * (maj a c b).toNat + (xor b (xor a c)).toNat ∧
      a.toNat + 2 * (maj (!a) c b).toNat =
        c.toNat + b.toNat + (xor b (xor a c)).toNat := by decide
  obtain ⟨carry, borrow⟩ := digits (low x) (low y) b
  have hx := recLow x
  have hy := recLow y
  rw [Nat.bit_val] at hx hy
  cases d
  · simp [eval, Nat.bit_val]
    omega
  · -- A single low bit cannot cancel a deficit in the high digits.
    have parity := Bool.toNat_le (xor b (xor (low x) (low y)))
    have underflow : x / 2 < y / 2 + (maj (!(low x)) (low y) b).toNat ↔
        x < y + b.toNat := by omega
    simp only [eval, ite_true, Bool.true_xor, underflow, Nat.bit_val]
    by_cases h : x < y + b.toNat
    · simp [h, Nat.sub_eq_zero_of_le (underflow.mpr h).le, Nat.sub_eq_zero_of_le h.le]
    · simp [h]
      omega

lemma eval_cost (d : Bool) (n) {x y : σ → ℕ} {b : σ → Bool}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x 0) (hy : Cost D y 0) (hb : Cost D b 0) :
    Cost D (fun s => eval d (x s) (y s) (b s)) (16 * n) := by
  induction n generalizing D x y b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at fx fy
    -- At width zero only the incoming bit remains, on the selected output.
    cases d
    · simpa [eval, fx, fy] using (Cost.const D false).pair (hb.map Gates.boolNat)
    · have borrow : ∀ c : Bool, decide (0 < c.toNat) = c := by decide
      simpa [eval, fx, fy, borrow] using hb.pair (Cost.const D (0 : ℕ))
  | succ n ih =>
    have hc : Cost D (fun s => maj (xor d (low (x s))) (low (y s)) (b s)) 8 := by
      wire [hx, hy, hb]; oom
    rw [show 16 * (n + 1) = 8 + (16 * n + 8) by omega]
    apply hc.bind
    have hr := ih (x := fun s => x s / 2) (y := fun s => y s / 2)
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fx s))
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fy s))
      ((hx.map Gates.half).weaken _) ((hy.map Gates.half).weaken _)
      (Cost.last _ (fun s => maj (xor d (low (x s))) (low (y s)) (b s)))
    refine Cost.congr ?_ (fun s => eval_rec ..)
    wire [hr, hx, hy, hb]; oom

end ALU

namespace Cost

variable {x y : σ → ℕ}

private lemma evalN (d : Bool) (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => ALU.eval d (x s) (y s) false) (k + l + 16 * n) := by
  have h := Cost.last D (fun s => (x s, y s))
  exact (hx.pair hy).bind (ALU.eval_cost d n fx fy h.fst h.snd (Cost.const _ false))

private lemma below [Finite σ] {x : σ → ℕ} (h : span x ≤ n) (s : σ) : x s < 2 ^ n :=
  (span_lt x s).trans_le (Nat.pow_le_pow_right (by decide) h)

lemma addN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s + y s) (k + l + 16 * n) := by
  simpa [ALU.eval] using (evalN false n fx fy hx hy).snd

@[wire_rule] lemma addNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s + y s) (k + l + 16 * max (span x) (span y)) :=
  addN _ (below (le_max_left ..)) (below (le_max_right ..)) hx hy

lemma ltN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s < y s) (k + l + 16 * n) :=
  ((evalN true n fx fy hx hy).fst.map Gates.true_eq).congr (by simp [ALU.eval])

@[wire_rule] lemma ltNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s < y s) (k + l + 16 * max (span x) (span y)) :=
  ltN _ (below (le_max_left ..)) (below (le_max_right ..)) hx hy

lemma subN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s - y s) (k + l + 16 * n) := by
  simpa [ALU.eval] using (evalN true n fx fy hx hy).snd

@[wire_rule] lemma subNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s - y s) (k + l + 16 * max (span x) (span y)) :=
  subN _ (below (le_max_left ..)) (below (le_max_right ..)) hx hy

lemma bind₂ {α β γ : Type} [Bus α] [Bus β] [Bus γ] {a : σ → α} {b : σ → β}
    {c : σ → γ} (ha : Cost D a k) (hb : Cost D b l)
    (hc : Cost ((D.add a).add b) c n) : Cost D c (k + l + n) := by
  rw [add_assoc]; exact ha.bind ((hb.weaken _).bind hc)

section
variable {m : ℕ} {p : σ → Prop} [∀ s, Decidable (p s)]

lemma iteN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * n) := by
  have h := (itePin hp (fin fx hx) (fin fy hy)).fin_val
  rw [width_fin, Nat.clog_pow _ _ (by decide)] at h
  exact h.congr (by intro s; split <;> rfl)

@[wire_rule] lemma iteNat [Finite σ] (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * max (span x) (span y)) :=
  iteN _ (below (le_max_left ..)) (below (le_max_right ..)) hp hx hy

end

/-- Compare the n low bits directly when both inputs fit in n bits. -/
lemma eqN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s = y s) (k + l + 2 * n) := by
  have h := ((fin fx hx).pair (fin fy hy)).map Gates.eq_pin
  rw [width_fin, Nat.clog_pow _ _ (by decide)] at h
  exact h.congr fun _ => propext Fin.ext_iff

variable [Finite σ]

@[wire_rule] lemma leNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s ≤ y s) (k + l + (16 * max (span x) (span y) + 1)) := by
  simpa only [not_lt, add_comm l k, max_comm (span y), add_assoc] using
    (ltNat hy hx).map Gates.notProp

@[wire_rule] lemma eqNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s = y s) (k + l + 64 * (1 + max (span x) (span y))) := by
  have h := eqN _ (below (le_max_left (span x) (span y))) (below (le_max_right ..)) hx hy
  exact h.le (by omega)

@[wire_rule] lemma minNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => min (x s) (y s)) (k + l + 32 * max (span x) (span y)) := by
  apply hx.bind₂ hy
  simp only [min_def_lt]
  wire
  oom

attribute [wire_rule] GE.ge GT.gt

end Cost

/-- Bit vector. -/
@[oom_inline] abbrev Bits (n : ℕ) := Fin n → Bool

/-- Take low n bits in little endian order. -/
def bits (n : ℕ) (x : ℕ) : Bits n := fun i => x.testBit i

@[oom_hint] lemma card_bits : Nat.card (Bits n) = 2 ^ n := by
  unfold Bits; rw [Nat.card_fun, Oom.card_bool, Nat.card_fin]

def bitsEquiv (n : ℕ) : Fin (2 ^ n) ≃ Bits n :=
  Equiv.ofBijective (fun x => bits n x.val) (by
    have hc : Nat.card (Fin (2 ^ n)) = Nat.card (Bits n) := by rw [Nat.card_fin, card_bits]
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, hc⟩
    exact fun x y h => ext_low_fin x y n (Nat.clog_pow _ _ (by decide)).le (congrFun h))

/-- Decode natural number. -/
def ofBits (b : Bits n) : ℕ := ((bitsEquiv n).symm b).val

@[oom_hint] lemma ofBits_lt (b : Bits n) : ofBits b < 2 ^ n :=
  ((bitsEquiv n).symm b).isLt

@[simp] lemma bits_ofBits (b : Bits n) : bits n (ofBits b) = b :=
  (bitsEquiv n).apply_symm_apply b

lemma ofBits_bits (x : ℕ) (h : x < 2 ^ n) : ofBits (bits n x) = x :=
  congrArg Fin.val ((bitsEquiv n).symm_apply_apply ⟨x, h⟩)

@[wire_rule] lemma Gates.fromBits : Gates (@ofBits n) 0 := by
  -- Fin.val supplies the high zeros. Each pin of Fin (2 ^ n) is an input bit.
  apply Cost.fin_val (x := (bitsEquiv n).symm)
  refine Makes.free (Set.range_subset_iff.mpr fun (i : Fin (Nat.clog 2 (2 ^ n))) => ?_)
  let j : Fin n := ⟨i.val, i.isLt.trans_le (Nat.clog_pow 2 n (by decide)).le⟩
  exact .inl ⟨⟨j, ()⟩, funext (fun b => (congrFun (bits_ofBits b) j).symm)⟩

lemma valid_fin_iff (u : Bits (Nat.clog 2 n)) :
    Valid (Fin n) u ↔ ofBits u < n := by
  refine ⟨?_, fun h => ⟨⟨ofBits u, h⟩, bits_ofBits u⟩⟩
  rintro ⟨i, rfl⟩
  change ofBits (bits (Nat.clog 2 n) i.val) < n
  rw [ofBits_bits _ (i.isLt.trans_le (Nat.le_pow_clog (b := 2) (by decide) n))]
  exact i.isLt

instance : Ready (Fin n) := by
  -- Compare with n if it fits in the pins. Otherwise every bit string is valid.
  by_cases hn : n < 2 ^ Nat.clog 2 n
  · apply Ready.of_test
    rw [width_fin]
    have test := Cost.ltN (Nat.clog 2 n) (x := @ofBits (Nat.clog 2 n)) (y := fun _ => n)
      ofBits_lt (fun _ => hn) Gates.fromBits (Cost.const _ n)
    apply (test.le (l := 64 * Nat.clog 2 n) (by omega)).congr
    exact fun u => (propext (valid_fin_iff u)).symm
  · exact Ready.full fun u => (valid_fin_iff u).mpr ((ofBits_lt u).trans_le (le_of_not_gt hn))

end OAI.NumberTheory.HeckeWeil.Flats
