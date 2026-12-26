/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.Module.Pi
public import OAI.NumberTheory.RankCircuits.Crystal.Radius
import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal

variable {p : Fog} {X : Type*}
variable {D : Type*} [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
variable {d e : D} {n : ℕ} {f g : X → ℂ}

/--
Budgeted integral series on X. The parameter (typically a natural number)
is a degree upper bound.
-/
structure Series
    (p : Fog)
    (X D : Type*)
    [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D] where
  At : D → (X → ℂ) → Prop
  valid : ∀ {d f}, At d f → ∀ x, p.B 0 (f x)
  inflate : ∀ {d e f}, At d f → d ≤ e → At e f
  addAt : ∀ {d f g}, At d f → At d g → At d (f + g)
  mulAt : ∀ {d e f g}, At d f → At e g → At (d + e) (f * g)
  constAt : ∀ {a}, p.B 0 a → At 0 (fun _ => a)

namespace Series
variable {S : Series p X D} {a : ℂ}

theorem At.valid (hf : S.At d f) : ∀ x, p.B 0 (f x) := S.valid hf
theorem At.inflate (hf : S.At d f) (h : d ≤ e) : S.At e f := S.inflate hf h
theorem At.add (hf : S.At d f) (hg : S.At d g) : S.At d (f + g) := S.addAt hf hg
theorem At.mul (hf : S.At d f) (hg : S.At e g) : S.At (d + e) (f * g) := S.mulAt hf hg
theorem at_c (ha : p.B 0 a) : S.At d (fun _ => a) := (S.constAt ha).inflate zero_le
theorem at_one : S.At d 1 := at_c p.b1
theorem at_zero : S.At d 0 := at_c (p.b0 _)

theorem At.smul (hf : S.At d f) (ha : p.B 0 a) : S.At d (a • f) := by
  rw [show a • f = (fun _ => a) * f from funext fun x => smul_eq_mul _ _]
  simpa only [zero_add] using (S.constAt ha).mul hf

theorem At.neg (hf : S.At d f) : S.At d (-f) := by
  rw [← neg_one_smul ℂ f]
  exact hf.smul p.b1.neg

theorem At.sub (hf : S.At d f) (hg : S.At d g) : S.At d (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem At.pow (hf : S.At d f) (n : ℕ) : S.At (n • d) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact at_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul hf

theorem at_sum {ι : Type*} {s : Finset ι} {f : ι → X → ℂ} (h : ∀ i ∈ s, S.At d (f i))
    : S.At d (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => At.add) at_zero h

/-- Add an error ball at depth n to the filtration. -/
def soft (S : Series p X D) (n : ℕ) : Series p X D where
  At d f := ∃ g, S.At d g ∧ ∀ x, p.Same n (f x) (g x)
  valid := by
    rintro d f ⟨g, hg, hf⟩ x
    exact (hf x).bound (hg.valid x) (by omega)
  inflate := by
    rintro d e f ⟨g, hg, hf⟩ h
    exact ⟨_, hg.inflate h, hf⟩
  addAt := by
    rintro d f g ⟨u, hu, hf⟩ ⟨v, hv, hg⟩
    exact ⟨_, hu.add hv, fun x => (hf x).add (hg x)⟩
  mulAt := by
    rintro d e f g ⟨u, hu, hf⟩ ⟨v, hv, hg⟩
    exact ⟨
      _,
      hu.mul hv,
      fun x => (hf x).prod (hg x) (hu.valid x) ((hg x).bound (hv.valid x) (by omega))
    ⟩
  constAt := by
    intro a ha
    exact ⟨_, S.constAt ha, fun _ => .refl _⟩

theorem At.soft (hf : S.At d f) : (S.soft n).At d f := ⟨_, hf, fun _ => .refl _⟩

theorem at_tiny (hf : ∀ x, p.B n (f x)) : (S.soft (n : ℕ)).At d f :=
  ⟨0, at_zero, fun x => .from (hf x) (p.b0 _)⟩

theorem At.near (hf : (S.soft n).At d f) (hg : ∀ x, p.Same n (g x) (f x)) : (S.soft n).At d g := by
  obtain ⟨_, ha, h⟩ := hf
  exact ⟨_, ha, fun x => (hg x).trans (h x)⟩

theorem At.haze {m} (hf : (S.soft n).At d f) (hm : m ≤ n) : (S.soft m).At d f := by
  obtain ⟨_, ha, h⟩ := hf
  exact ⟨_, ha, fun x => (h x).mono (by omega)⟩

/--
`b` is a common denominator for `f` at degree `d`: `b` is a unit everywhere
and both `b` and `b * f` lie in `S` at degree `d`.
-/
def Pack (S : Series p X D) (d : D) (b f : X → ℂ) :=
  (∀ x, p.Tight 0 (b x)) ∧ S.At d b ∧ S.At d (b * f)

variable {b c : X → ℂ}

theorem Pack.one (h : S.Pack d b f) : S.Pack d b 1 := ⟨h.1, h.2.1, by simpa using h.2.1⟩
theorem Pack.add (hf : S.Pack d b f) (hg : S.Pack d b g) : S.Pack d b (f + g) :=
  ⟨hf.1, hf.2.1, by rw [mul_add]; exact hf.2.2.add hg.2.2⟩
theorem Pack.inflate (hf : S.Pack d b f) (h : d ≤ e) : S.Pack e b f :=
  ⟨hf.1, hf.2.1.inflate h, hf.2.2.inflate h⟩

theorem Pack.smul (hf : S.Pack d b f) (ha : p.B 0 a) : S.Pack d b (a • f) := ⟨
  hf.1,
  hf.2.1,
  by
    rw [show b * a • f = a • (b * f) from funext fun x => mul_left_comm (b x) a (f x)]
    exact hf.2.2.smul ha
⟩

theorem Pack.mul (hf : S.Pack d b f) (hg : S.Pack e c g) : S.Pack (d + e) (b * c) (f * g) := ⟨
  fun x => (hf.1 x).mul₀ (hg.1 x),
  hf.2.1.mul hg.2.1,
  by
    rw [mul_mul_mul_comm]
    exact hf.2.2.mul hg.2.2
⟩

theorem Pack.pow (hf : S.Pack d b f) (n : ℕ) : S.Pack (n • d) (b ^ n) (f ^ n) :=
  ⟨fun x => (hf.1 x).pow₀ _, hf.2.1.pow _, by rw [← mul_pow]; exact hf.2.2.pow _⟩

theorem Pack.pow_of_le (hf : S.Pack d b f) {i j : ℕ} (h : i ≤ j)
    : S.Pack (j • d) (b ^ j) (f ^ i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [add_nsmul, pow_add] using (hf.pow i).mul (hf.one.pow k)

theorem Pack.near {b g} (hf : (S.soft n).Pack d b f) (h : ∀ x, p.Same n (g x) (f x))
    : (S.soft n).Pack d b g :=
  ⟨hf.1, hf.2.1, hf.2.2.near (fun x => (hf.2.1.valid x).same (h x))⟩

theorem Pack.soft {b} (hf : S.Pack d b f) : (S.soft n).Pack d b f :=
  ⟨hf.1, hf.2.1.soft, hf.2.2.soft⟩

/--
Ratio with a denominator that is a unit everywhere: `f` has some common
denominator `b` at degree `d`.
-/
def Fr (S : Series p X D) (d : D) (f : X → ℂ) :=
  ∃ b, S.Pack d b f

theorem Pack.solo (h : S.Pack d b f) : S.Fr d f := ⟨_, h⟩

theorem At.fr (hf : S.At d f) : S.Fr d f := ⟨1, fun _ => p.t1, at_one, by simpa⟩

theorem Fr.valid (hf : S.Fr d f) (x) : p.B 0 (f x) := by
  obtain ⟨b, hb, _, hv⟩ := hf
  have h := (hv.valid x).div₀ (hb x)
  simpa [(hb x).ne] using h

theorem Fr.inflate (hf : S.Fr d f) (h : d ≤ e) : S.Fr e f :=
  let ⟨_, hf⟩ := hf
  (hf.inflate h).solo

theorem Fr.add (hf : S.Fr d f) (hg : S.Fr e g) : S.Fr (d + e) (f + g) := by
  obtain ⟨a, ha, ha', hf⟩ := hf
  obtain ⟨b, hb, hb', hg⟩ := hg
  refine ⟨a * b, fun x => (ha x).mul₀ (hb x), ha'.mul hb', ?_⟩
  rw [mul_add, mul_right_comm a b f, mul_assoc a b g]
  exact (hf.mul hb').add (ha'.mul hg)

theorem Fr.neg (hf : S.Fr d f) : S.Fr d (-f) :=
  let ⟨_, hv, hb, hf⟩ := hf
  ⟨_, hv, hb, by rw [mul_neg]; exact hf.neg⟩

theorem Fr.sub (hf : S.Fr d f) (hg : S.Fr e g) : S.Fr (d + e) (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem Fr.mul (hf : S.Fr d f) (hg : S.Fr e g) : S.Fr (d + e) (f * g) :=
  let ⟨_, hf⟩ := hf
  let ⟨_, hg⟩ := hg
  (hf.mul hg).solo

theorem Fr.pow (hf : S.Fr d f) (n : ℕ) : S.Fr (n • d) (f ^ n) :=
  let ⟨_, hf⟩ := hf
  (hf.pow n).solo

theorem Fr.smul (hf : S.Fr d f) (ha : p.B 0 a) : S.Fr d (a • f) :=
  let ⟨_, hf⟩ := hf
  (hf.smul ha).solo

theorem Fr.inv (hf : S.Fr d f) (hu : ∀ x, p.Tight 0 (f x)) : S.Fr d f⁻¹ := by
  obtain ⟨b, hb, hb', hf⟩ := hf
  refine ⟨b * f, fun x => (hb x).mul₀ (hu x), hf, ?_⟩
  rw [mul_assoc, show f * f⁻¹ = 1 from funext fun x => mul_inv_cancel₀ (hu x).ne, mul_one]
  exact hb'

theorem Fr.near (hf : (S.soft n).Fr d f) (hg : ∀ x, p.Same n (g x) (f x)) : (S.soft n).Fr d g :=
  let ⟨_, hf⟩ := hf
  (hf.near hg).solo

theorem Fr.soft (hf : S.Fr d f) : (S.soft n).Fr d f :=
  let ⟨_, hf⟩ := hf
  hf.soft.solo

theorem Fr.haze {m} (hf : (S.soft n).Fr d f) (hm : m ≤ n) : (S.soft m).Fr d f :=
  let ⟨_, hv, hb, hf⟩ := hf
  ⟨_, hv, hb.haze hm, hf.haze hm⟩

theorem harden {n} (hn : 0 < n) (h : (S.soft n).Fr d f)
    : ∃ a b, S.At d a ∧ S.At d b ∧ (∀ x, p.Tight 0 (b x)) ∧ ∀ x, p.Same n ((b * f) x) (a x) := by
  have hv := h.valid
  obtain ⟨c, hc, ⟨b, hb, hbc⟩, a, ha, hac⟩ := h
  exact ⟨
    _,
    _,
    ha,
    hb,
    fun x => (hbc x).symm.tight (hc x) (by omega),
    fun x => ((hbc x).symm.mul (hv x)).trans (hac x)
  ⟩

/--
Soft inverse by geometric series. f unit width d. At depth 1 inverse width e.
At depth n get inverse width O(n(d+e)).
-/
theorem soft_inv (hf : (S.soft n).At d f) (uf : ∀ x, p.Tight 0 (f x)) (he : (S.soft 1).At e f⁻¹)
    : (S.soft n).At (n • (d + e)) f⁻¹ := by
  obtain ⟨b, hb, he⟩ := he
  let u := 1 - f * b
  have hu : (S.soft n).At (d + e) u := at_one.sub (hf.mul hb.soft)
  have vu (x) : p.B 1 (u x) := by
    change p.B 1 (1 - f x * b x)
    rw [← mul_inv_cancel₀ (uf x).ne, ← mul_sub]
    exact (uf x).down.lmul (he x)
  -- The geometric sum times b has error u ^ n * f⁻¹.
  have approx : (S.soft n).At (n • (d + e)) ((1 - u ^ n) * f⁻¹) := by
    have first : (1 - u) * f⁻¹ = b := by
      rw [show 1 - u = f * b by simp [u], mul_comm f, mul_assoc,
        show f * f⁻¹ = 1 from funext fun x => mul_inv_cancel₀ (uf x).ne, mul_one]
    rw [← geom_sum_mul_neg, mul_assoc, first, Finset.sum_mul]
    refine at_sum fun i hi => ?_
    have le : i + 1 ≤ n := Finset.mem_range.mp hi
    have term := (hu.pow i).mul (hb.soft.inflate (le_add_self : e ≤ d + e))
    rw [← succ_nsmul] at term
    exact term.inflate (nsmul_le_nsmul_left zero_le le)
  refine approx.near fun x => ?_
  change p.B n ((f x)⁻¹ - (1 - (u x) ^ n) * (f x)⁻¹)
  rw [sub_mul, one_mul, sub_sub_cancel]
  exact (((vu x).pow n).mono (by omega)).rmul (uf x).inv.down

end Series
end OAI.NumberTheory.RankCircuits.Crystal
