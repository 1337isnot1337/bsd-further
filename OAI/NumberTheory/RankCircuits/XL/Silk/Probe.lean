/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Cuts
public import OAI.NumberTheory.RankCircuits.XL.Silk.Noeth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {K R I J M N m : Span F} {x y z f g : F} {n : ℕ}
variable {V : Set (AbsoluteValue F ℝ)} {v : AbsoluteValue F ℝ}

/-- Among the candidates in a Noetherian module, choose one for which the set
of tests containing it is minimal under inclusion. Each test is an R-submodule. -/
private lemma Noeth.minimal_membership (h : Noeth R M) (r : Box R)
    {ι κ : Type*} [Nonempty ι] (f : ι → F) (hf : ∀ i, f i ∈ M)
    (A : κ → Span F) (o : ∀ k, Over R (A k)) :
    ∃ i, ∀ j, (∀ k, f j ∈ A k → f i ∈ A k) → ∀ k, f i ∈ A k → f j ∈ A k := by
  -- Enlarge N as long as some candidate belongs only to tests containing N.
  let p (N : Span F) := (Over R N ∧ N ≤ M) ∧ ∃ i, ∀ k, f i ∈ A k → N ≤ A k
  obtain ⟨a⟩ := ‹Nonempty ι›
  have init : p 0 := ⟨⟨by silk, bot_le⟩, a, fun _ _ => bot_le⟩
  obtain ⟨N, ⟨⟨onN, le⟩, i, cover⟩, max⟩ := h.maximal r (p := p) (fun _ g => g.1) ⟨0, init⟩
  refine ⟨i, fun j smaller k hi => ?_⟩
  have gain : p (N + R * ⌜f j⌝) := by
    refine ⟨⟨by silk, by silk [hf j]⟩, j, fun t ht => ?_⟩
    exact sup_le (cover t (smaller t ht)) (by silk [o t])
  have mem : f j ∈ N := by silk [max gain le_sup_left]
  exact cover k hi mem

lemma Noeth.vmax (r : Box R) (h : Noeth R M)
    (na : IsNonarchimedean v) (le : R ≤ disk v)
    {s : Set F} (ne : s.Nonempty) (sub : ∀ x ∈ s, x ∈ M) :
    ∃ x ∈ s, ∀ y ∈ s, v y ≤ v x := by
  have : Nonempty s := ne.to_subtype
  have : Mist.Ultra v := ⟨na⟩
  -- The closed balls are nested, so minimal membership gives the largest value.
  let ball (x : F) := Span.ofPred (fun y => v y ≤ v x) (by cash only)
    (fun _ _ a b => by cash only [a, b])
  have mem {x y} : y ∈ ball x ↔ v y ≤ v x := Span.mem_ofPred
  have stable (x) : Over R (ball x) := by
    refine Span.mul_le.mpr fun _ _ ha hb => mem.mpr ?_
    cash only [(mem_disk na).mp (le ha), mem.mp hb]
  obtain ⟨x, max⟩ := h.minimal_membership r (fun x : s => x.val)
    (fun x => sub x x.property) ball stable
  simp only [mem] at max
  refine ⟨x, x.property, fun y hy => ?_⟩
  rcases le_total (v y) (v x) with le | le
  · exact le
  exact max ⟨y, hy⟩ (fun _ g => le.trans g) x le_rfl

namespace Cuts
variable (c : Cuts V K R)
include c

/-- Find a fraction z with smaller, "irreducible" pole set.
On all fractions regular away from this set, regularity is then
decided by a single value. -/
lemma isolated (hx : x ∈ K) (g : x ∉ R) :
    ∃ z ∈ K, poles V z ⊆ poles V x ∧
      ∃ v ∈ V, 1 < v z ∧ ∀ y ∈ K, poles V y ⊆ poles V z → v y ≤ 1 → y ∈ R := by
  let s := {z | z ∈ K ∧ z ∉ R ∧ poles V z ⊆ poles V x}
  have ne : s.Nonempty := ⟨x,hx,g,le_rfl⟩
  obtain ⟨z,⟨hz,nz,sub⟩,min⟩ := c.minimize id ne (fun _ h => h.1)
  obtain ⟨v,h⟩ := c.pole hz nz
  refine ⟨z,hz,sub,v,h.1,h.2,fun y hy e b => ?_⟩
  by_contra n
  exact (min y ⟨hy,n,e.trans sub⟩ e h).2.not_ge b

/-- Clear away from a minimal pole set, with the multiplier of value 1 there. -/
lemma isolated_clear (h : Noeth R R) (hz : z ∈ K) (hv : v ∈ V) (big : 1 < v z)
    (restore : ∀ y ∈ K, poles V y ⊆ poles V z → v y ≤ 1 → y ∈ R)
    (hx : x ∈ K) :
    ∃ d ∈ R, poles V (d*x) ⊆ poles V z ∧ v d = 1 := by
  let s := {d | d ∈ R ∧ poles V (d * x) ⊆ poles V z}
  obtain ⟨b, hb, nb, e⟩ := c.fraction hx
  have bs : b ∈ s := ⟨hb, fun _ hu => (hu.2.not_ge (c.bound hu.1 e)).elim⟩
  obtain ⟨d, ⟨hd, sub⟩, max⟩ := h.vmax c.box (c.ultra _ hv) (c.le_disk hv)
    (show s.Nonempty from ⟨b, bs⟩) (fun _ g => g.1)
  refine ⟨d, hd, sub, (c.bound hv hd).eq_or_lt.resolve_right fun lt => ?_⟩
  have pd : 0 < v d := by xtrop +cash only [max b bs, nb]
  -- The pole persists under multiplication by d. Otherwise the product
  -- that clears it would itself be a denominator of larger value.
  have persists (k : ℕ) : 1 < v (d ^ k * z) := by
    induction k with
    | zero => simpa using big
    | succ k ih =>
      by_contra! small
      have power := c.box.pow_mem hd (k + 1)
      have integral := restore _ (c.safe.box.mul_mem (c.le power) hz)
        (c.poles_mul_subset power) small
      have better : d ^ (k + 1) * z ∈ s := by
        refine ⟨integral, ?_⟩
        rw [pow_succ, mul_right_comm (d ^ k) d z, mul_assoc]
        rintro u ⟨hu, high⟩
        by_cases pole : 1 < u (d ^ k * z)
        · exact c.poles_mul_subset (c.box.pow_mem hd k) ⟨hu, pole⟩
        exact sub ⟨hu, by cash only [high, pole]⟩
      have bound := max _ better
      rw [pow_succ, mul_right_comm] at bound
      cash only [bound, ih, pd]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (v z)⁻¹ by cash only [big]) lt
  cash only [persists k, hk]

/-- Maximize cuts where an element has value 1, caring only about a
specified subset. Use noetherianity of the ring. -/
lemma maximize_units (h : Noeth R R) {ι : Type*} [Nonempty ι]
    (f : ι → F) (hf : ∀ i, f i ∈ R) {U} (sub : U ⊆ V) :
    ∃ i, ∀ j, (∀ v ∈ U, v (f i) = 1 → v (f j) = 1) →
      (∀ v ∈ U, v (f j) = 1 → v (f i) = 1) := by
  -- On R, the core of a cut is exactly where the value is not one.
  have stable (v : U) : Over R (core v) := by
    silk [local_disk (c.ultra _ (sub v.property)), c.le_disk (sub v.property)]
  have mem (i) (v : U) : f i ∈ core v ↔ v.val (f i) ≠ 1 := by
    rw [c.mem_core (sub v.property)]
    exact ⟨fun lt => lt.ne, (c.bound (sub v.property) (hf i)).lt_of_ne⟩
  simpa only [mem, ne_eq, not_imp_not, Subtype.forall] using
    h.minimal_membership c.box f hf (fun v : U => core v) stable

private lemma takes (hv : v ∈ V)
    (unit : v (f * x ^ n) = 1) (lt : v (f * y ^ n) < 1) :
    v (f * (x+y) ^ n) = 1 := by
  have : Mist.Ultra v := ⟨c.ultra _ hv⟩
  have w : v y < v x := by
    by_contra! g
    cash only [unit, lt, pow_le_pow_left₀ (v.nonneg x) g n]
  have e : v (x+y) = v x := by cash only [w]
  rwa [map_mul,map_pow,e, ← map_pow, ← map_mul]

/-- Uncovered zeros of f carry no poles singly supported there. -/
lemma sweep (h : Noeth R R) (hn : 0 < n)
    (r : CutRoot V K n f) (hf : f ∈ R) :
    ∃ y ∈ K, f * y ^ n ∈ R ∧ ∀ a ∈ K,
      (∀ v ∈ poles V a, v f < 1 ∧ v (f * y ^ n) < 1) → a ∈ R := by
  let J := {x : F | x ∈ K ∧ f * x ^ n ∈ R}
  have : Nonempty J := ⟨⟨0, zero_mem K, by simp [zero_pow hn.ne']⟩⟩
  let U := {v | v ∈ V ∧ v f < 1}
  obtain ⟨⟨y, yk, hy⟩, max⟩ := c.maximize_units h
    (fun x : J => f * (x : F) ^ n)
    (fun x => x.property.2) (show U ⊆ V from fun _ w => w.1)
  refine ⟨y, yk, hy, fun a ha miss => ?_⟩
  by_contra g
  obtain ⟨z,hz,sub,v,hv,big,restore⟩ := c.isolated ha g
  obtain ⟨b,hb,w⟩ := r.root v hv
  obtain ⟨d,hd,s,vd⟩ := c.isolated_clear h hz hv big restore hb
  let x := d*b
  have xk : x ∈ K := by silk [c.safe,c.le]
  have ux : v (f * x ^ n) = 1 := by
    have e : v x = v b := by cash only [vd]
    rwa [map_mul,map_pow,e, ← map_pow, ← map_mul]
  obtain ⟨hvf, lt⟩ := miss v (sub ⟨hv, big⟩)
  have new_unit : v (f * (y + x) ^ n) = 1 := by
    rw [add_comm]
    exact c.takes hv ux lt
  -- Test the sum directly at v. Away from the poles of z, x is bounded
  -- by one, so adding it cannot create a pole or increase an existing one.
  have sum : y + x ∈ J := by
    refine ⟨add_mem yk xk, restore _ (by silk only [c.safe, r.mem, yk, xk]) ?_ new_unit.le⟩
    rintro u ⟨hu, high⟩
    refine s ⟨hu, lt_of_not_ge fun low => ?_⟩
    have : Mist.Ultra u := ⟨c.ultra _ hu⟩
    by_cases eq : u (y + x) = u y
    · rw [map_mul, map_pow, eq, ← map_pow, ← map_mul] at high
      exact high.not_ge (c.bound hu hy)
    have small : u (y + x) ≤ 1 := by cash only [eq, low]
    have power : u (y + x) ^ n ≤ 1 := pow_le_one₀ (u.nonneg _) small
    cash only [high, c.bound hu hf, power]
  refine lt.ne (max ⟨y + x, sum⟩ ?_ v ⟨hv, hvf⟩ new_unit)
  intro u hu prev
  have low : u x ≤ 1 := le_of_not_gt fun l =>
    (miss u (sub (s ⟨hu.1, l⟩))).2.ne prev
  have power : u x ^ n ≤ 1 := pow_le_one₀ (u.nonneg _) low
  exact c.takes hu.1 prev (by cash only [hu.2, power])

end Cuts

end OAI.NumberTheory.RankCircuits.XL.Silk
