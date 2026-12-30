/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Trop.Basic

/-!
Packed certificate arithmetic for `trop`.

Certificates use base-B digits to pack the exponents of a monomial.
Three natural numbers record the total mass and the packed exponents of
the numerator and denominator. Multiplication adds the exponents, so the
kernel can check their balance with arbitrary-precision Nat arithmetic.
If the total mass is below the base, no digit carries. Equal packed numbers
then give equal exponents at every index. The monomial is a quotient of
a product by itself. Its absolute value in an ordered field is at most one,
even when the product vanishes.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tropic

structure Pack where
  mass : Nat
  pos : Nat
  neg : Nat

namespace Pack

-- Use primitives directly: certificate evaluations occur frequently.
def plus (x y : Pack) : Pack := ⟨Nat.add x.mass y.mass, Nat.add x.pos y.pos, Nat.add x.neg y.neg⟩

def swap (x : Pack) : Pack := ⟨x.mass, x.neg, x.pos⟩

def times (x : Pack) (n : Nat) : Pack := ⟨Nat.mul n x.mass, Nat.mul n x.pos, Nat.mul n x.neg⟩

def zero : Pack := ⟨0, 0, 0⟩

def spot (w : Nat) : Pack := ⟨1, w, 0⟩

def check (base : Nat) (x : Pack) : Bool := Nat.beq x.pos x.neg && Nat.blt x.mass base

end Pack

section
variable {K : Type*} [DivisionCommMonoid K]

/-- Each pair of digits contributes a quotient of powers of the same element.
The product is evaluated in `K` so magnitude bounds apply directly. -/
inductive Decode (b : Nat) : (Nat → K) → Pack → K → Prop
  | nil (env) : Decode b env Pack.zero 1
  | cons (env : Nat → K) (p n : Nat) {t x}
      (next : Decode b (fun i => env (i + 1)) t x) :
      Decode b env ⟨p + n + t.mass, p + b * t.pos, n + b * t.neg⟩
        (env 0 ^ p / env 0 ^ n * x)

variable {b : Nat} {f : Nat → K} {c d : Pack} {x y : K}

theorem Decode.mul (hx : Decode b f c x) (hy : Decode b f d y) :
    Decode b f (c.plus d) (x * y) := by
  change Decode b f ⟨c.mass + d.mass, c.pos + d.pos, c.neg + d.neg⟩ (x * y)
  induction hx generalizing d y with
  | nil =>
    simpa only [Pack.zero, zero_add, one_mul] using hy
  | cons env p n next ih =>
    cases hy with
    | nil =>
      rw [mul_one]
      exact .cons env p n next
    | cons _ q m next' =>
      rw [mul_mul_mul_comm, div_mul_div_comm, ← pow_add, ← pow_add]
      simpa only [mul_add, add_assoc, add_comm, add_left_comm]
        using Decode.cons env (p + q) (n + m) (ih next')

theorem Decode.inv (hx : Decode b f c x) : Decode b f c.swap x⁻¹ := by
  change Decode b f ⟨c.mass, c.neg, c.pos⟩ x⁻¹
  induction hx with
  | nil =>
    rw [inv_one]
    exact .nil _
  | cons env p n _ ih =>
    simpa only [mul_inv, inv_div, add_comm] using Decode.cons env n p ih

theorem Decode.pow (hx : Decode b f c x) (n : Nat) : Decode b f (c.times n) (x ^ n) := by
  change Decode b f ⟨n * c.mass, n * c.pos, n * c.neg⟩ (x ^ n)
  induction n with
  | zero =>
    rw [zero_mul, zero_mul, zero_mul, pow_zero]
    exact .nil _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, pow_succ]
    exact ih.mul hx

theorem Decode.spot (i : Nat) : Decode b f (.spot (b ^ i)) (f i) := by
  induction i generalizing f with
  | zero => simpa [Pack.spot, Pack.zero] using Decode.cons f 1 0 (.nil (b := b) _)
  | succ i ih => simpa [Pack.spot, pow_succ'] using Decode.cons f 0 0 ih

/-- Balance makes the numerator and denominator the same product.
No factor needs to be a unit. -/
theorem Decode.exists_div_self (hx : Decode b f c x) (h : c.check b = true) :
    ∃ z : K, x = z / z := by
  rw [Pack.check, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨hp, hm⟩ := h
  induction hx with
  | nil => exact ⟨1, by simp⟩
  | @cons env p n t z _ ih =>
    change p + n + t.mass < b at hm
    change p + b * t.pos = n + b * t.neg at hp
    -- Reduction modulo the base recovers the first digit on each side.
    have digit : p = n := by
      have hmod := congrArg (· % b) hp
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show p < b by omega),
        Nat.mod_eq_of_lt (show n < b by omega)] using hmod
    -- Cancel the common digit and the positive base to compare the tails.
    rw [digit, Nat.add_left_cancel_iff] at hp
    have tail := Nat.eq_of_mul_eq_mul_left (show 0 < b by omega) hp
    obtain ⟨w, hw⟩ := ih tail (by omega)
    refine ⟨env 0 ^ n * w, ?_⟩
    rw [digit, hw, div_mul_div_comm]

/-- A balanced monomial with unit value evaluates to one. The environment
may contain nonunits, including zeros at unused indices in a field. -/
theorem Decode.eq_one (hx : Decode b f c x) (h : c.check b = true) (u : IsUnit x) :
    x = 1 := by
  obtain ⟨z, rfl⟩ := hx.exists_div_self h
  rw [div_eq_mul_inv] at u
  exact (IsUnit.mul_iff.mp u).1.div_self

end

/-- Bundle algebraic assumptions since certificates are instanced many times. -/
structure Kit where
  K : Type*
  [field : Field K]
  [order : LinearOrder K]
  [strict : IsStrictOrderedRing K]

attribute [scoped instance] Kit.field Kit.order Kit.strict

structure Basis (k : Kit) where
  base : Nat
  env : Nat → k.K

variable (k : Kit) (b : Basis k)

/-- Branch used to build envs cheaply evaluable by definitional reduction. -/
def fork (cut : Nat) (l r : Nat → k.K) (i : Nat) : k.K := cond (Nat.ble i cut) (l i) (r i)

abbrev Mag.Val (c : Pack) (x : k.K) : Prop := Decode b.base b.env c x

/-- The variable at index `i` contributes one digit at place `i` in this basis. -/
def Basis.spot (i : Nat) : Pack := .spot (Nat.pow b.base i)

theorem spot_intro (i : Nat) : Mag.Val k b (Basis.spot k b i) (b.env i) :=
  Decode.spot i

-- Keep the original term and the numeric base in the generated certificate.
theorem spot_value (i : Nat) (x : k.K) (q : Nat) (hx : b.env i = x) (hq : q = b.base) :
    Mag.Val k b (.spot (Nat.pow q i)) x := by
  subst q x
  exact spot_intro k b i

def Checked (c : Pack) : Prop := c.check b.base = true

theorem checked (c : Pack) (q : Nat) (hq : q = b.base) (hc : c.check q = true) :
    Checked k b c := by
  subst q
  exact hc

end OAI.NumberTheory.RankCircuits.Tropic
