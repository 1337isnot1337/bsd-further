/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
## Common eigenvector lemma

An elementary multiplicative extraction technique in the spirit of
Perron–Frobenius. Applies to a cone with compact normalized slice,
closed under a family of shifts, orbit coordinates uniformly bounded
by multiples of the normalizing coordinate.

For one shift A, maximize r ≥ 0 such that A u - r u belongs to the
cone for some normalized u. For ε > 0 we solve
(r + ε) q = A q + a u with q normalized and 0 < a ≤ ε.
Compactness gives an eigenvector at ε = 0. For any normalized input p
and b > r, solving c v = A v + a p at a rate r < c < b with a > 0
bounds the orbit of p by (c/a) c^n, eventually less than b^n.

Each eigenspace cuts out a closed cone invariant under all the shifts.
Thus we can impose the eigenvector equations one shift at a time for
any finite family, then use compactness for the whole family.

We state this in a form suited to tensor applications where
commutations and unit laws are only literal at the level of the
evaluations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Filter Topology

structure Extract (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nonneg {p} : ok p → ∀ y, 0 ≤ p y
  smul {p} : ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add {p q} : ok p → ok q → ok (p + q)
  shift {p} : ok p → ∀ x, ok (p ∘ act x)
  unit {p} : ok p → ∀ x, p (act x e) = p x
  commute {p} : ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bound (x) : ∃ C, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}

namespace Extract

variable {X : Type*} (E : Extract X)

def slice : Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}

lemma compact : IsCompact E.slice := by
  choose C h using E.bound
  have K := isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))
  refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const))
    fun p hp x _ => ⟨E.nonneg hp.1 x, by simpa [hp.2] using h x p hp.1⟩

/-- Above every feasible lower bound for the shift, a minimal source gives equality. -/
lemma resolve {p} (hp : p ∈ E.slice) (x : X) {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (above : ∀ q ∈ E.slice, ¬ E.ok (q ∘ E.act x - b • q))
    (init : E.ok (d • p + p ∘ E.act x - b • p)) :
    ∃ a ∈ Set.Ioc 0 d, ∃ q ∈ E.slice, a • p + q ∘ E.act x = b • q := by
  let K : Set (ℝ × (X → ℝ)) := (Set.Icc 0 d ×ˢ E.slice) ∩
    {v | E.ok (v.1 • p + v.2 ∘ E.act x - b • v.2)}
  have compact : IsCompact K := by
    apply (isCompact_Icc.prod E.compact).inter_right
    exact E.closed.preimage (f := fun v : ℝ × (X → ℝ) =>
      v.1 • p + v.2 ∘ E.act x - b • v.2) (by fun_prop)
  have start : (d, p) ∈ K := ⟨⟨Set.right_mem_Icc.mpr hd, hp⟩, init⟩
  obtain ⟨⟨a, q⟩, ⟨⟨ha, hq⟩, hr⟩, hmin⟩ :=
    compact.exists_isMinOn ⟨_, start⟩ continuous_fst.continuousOn
  have pos : 0 < a := lt_of_le_of_ne ha.1 fun h =>
    above q hq (by simpa [← (show 0 = a from h)] using hr)
  -- One more step sends the residual to a positive multiple of its shift.
  -- If the residual is nonzero, normalization strictly decreases the source.
  let r := a • p + q ∘ E.act x
  change E.ok (r - b • q) at hr
  have qe : q E.e = 1 := hq.2
  have re : b ≤ r E.e := by
    simpa [sub_nonneg, qe] using E.nonneg hr E.e
  have rp := hb.trans_le re
  let c := (r E.e)⁻¹
  have cp : 0 < c := inv_pos.mpr rp
  have next : (b * c * a, c • r) ∈ K := by
    have bc : b * c ≤ 1 := mul_inv_le_one_of_le₀ re rp.le
    have ro := E.add (E.smul hp.1 a pos.le) (E.shift hq.1 x)
    refine ⟨⟨⟨by positivity, (mul_le_of_le_one_left pos.le bc).trans ha.2⟩,
      E.smul ro _ cp.le, inv_mul_cancel₀ rp.ne'⟩, ?_⟩
    change E.ok ((b * c * a) • p + (c • r) ∘ E.act x - b • (c • r))
    convert E.smul (E.shift hr x) c cp.le using 1
    ext y
    simp [r]
    ring
  have be : r E.e = b := by
    have one : 1 ≤ b * c := (le_mul_iff_one_le_left pos).mp (show a ≤ b * c * a from hmin next)
    exact le_antisymm ((one_le_div rp).mp (by rwa [div_eq_mul_inv])) re
  refine ⟨a, ⟨pos, ha.2⟩, q, hq, ?_⟩
  ext y
  obtain ⟨C, hC⟩ := E.bound y
  have upper : (r - b • q) y ≤ 0 := by
    simpa [be, qe] using hC _ hr
  exact sub_eq_zero.mp (le_antisymm upper (E.nonneg hr y))

/-- Restrict the cone to the eigenspace for x with eigenvalue r.
Commutation on the cone makes this intersection invariant under every shift. -/
def eigencone (x : X) (r : ℝ) : Extract X where
  ok p := E.ok p ∧ p ∘ E.act x = r • p
  e := E.e
  act := E.act
  nonneg h := E.nonneg h.1
  smul h c hc := by
    refine ⟨E.smul h.1 c hc, ?_⟩
    ext y
    exact (congrArg (c * ·) (congrFun h.2 y)).trans (mul_left_comm ..)
  add h g := by
    refine ⟨E.add h.1 g.1, ?_⟩
    rw [smul_add, ← h.2, ← g.2]
    rfl
  shift h y := by
    refine ⟨E.shift h.1 y, ?_⟩
    ext z
    exact (E.commute h.1 y x z).trans (congrFun h.2 _)
  unit h := E.unit h.1
  commute h := E.commute h.1
  bound y := by
    obtain ⟨C, hC⟩ := E.bound y
    exact ⟨C, fun p h => hC p h.1⟩
  closed := E.closed.inter (isClosed_eq (f := fun p => p ∘ E.act x)
    (g := fun p => r • p) (by fun_prop) (by fun_prop))

lemma eigencone_value {x r q} (hq : q ∈ (E.eigencone x r).slice) : q x = r := by
  have eq : q (E.act x E.e) = r * q E.e := congrFun hq.1.2 E.e
  simpa [E.unit hq.1.1, show q E.e = 1 from hq.2] using eq

/-- The largest feasible lower bound is an eigenvalue of the shift. -/
lemma eigenvalue (hne : E.slice.Nonempty) (x : X) :
    ∃ r : ℝ, 0 ≤ r ∧ (E.eigencone x r).slice.Nonempty ∧
      ∀ b > r, ∀ q ∈ E.slice, ¬ E.ok (q ∘ E.act x - b • q) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨C, hC⟩ := E.bound x
  let K : Set (ℝ × (X → ℝ)) := (Set.Icc 0 C ×ˢ E.slice) ∩
    {v | E.ok (v.2 ∘ E.act x - v.1 • v.2)}
  have compact : IsCompact K := by
    apply (isCompact_Icc.prod E.compact).inter_right
    exact E.closed.preimage (f := fun v : ℝ × (X → ℝ) =>
      v.2 ∘ E.act x - v.1 • v.2) (by fun_prop)
  have mem {b : ℝ} {q} (hb : 0 ≤ b) (hq : q ∈ E.slice)
      (h : E.ok (q ∘ E.act x - b • q)) : (b, q) ∈ K := by
    have le : b ≤ q x := by
      simpa [sub_nonneg, hq.2, E.unit hq.1] using E.nonneg h E.e
    exact ⟨⟨⟨hb, le.trans (by simpa [hq.2] using hC q hq.1)⟩, hq⟩, h⟩
  have start := mem le_rfl hp (by simpa using E.shift hp.1 x)
  obtain ⟨⟨r, u⟩, ⟨⟨hr, hu⟩, lower⟩, hmax⟩ :=
    compact.exists_isMaxOn ⟨_, start⟩ continuous_fst.continuousOn
  have above (b) (hb : r < b) (q) (hq : q ∈ E.slice) (h : E.ok (q ∘ E.act x - b • q)) :
      False := hb.not_ge (hmax (mem (hr.1.trans hb.le) hq h))
  refine ⟨r, hr.1, ?_, above⟩
  -- Project away the compact normalized vector. The source and the excess rate
  -- approach zero together, so their limit also admits an exact solution.
  have : CompactSpace E.slice := isCompact_iff_compactSpace.mp E.compact
  let L := {v : (ℝ × ℝ) × E.slice |
    v.1.1 • u + v.2.val ∘ E.act x = (r + v.1.2) • v.2.val}
  have cl : IsClosed (Prod.fst '' L) := by
    apply isClosedMap_fst_of_compactSpace
    have cv : Continuous (fun v : (ℝ × ℝ) × E.slice => v.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact isClosed_eq ((continuous_fst.fst.smul continuous_const).add
      (continuous_pi fun y => (continuous_apply (E.act x y)).comp cv))
      ((continuous_const.add continuous_fst.snd).smul cv)
  have zero : ((0, 0) : ℝ × ℝ) ∈ Prod.fst '' L := by
    rw [← cl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hd, de⟩ := exists_between hε
    have lt := lt_add_of_pos_right r hd
    obtain ⟨a, ha, q, hq, eq⟩ := E.resolve hu x (hr.1.trans_lt lt) hd.le (above _ lt)
      (by rw [add_smul, add_comm, add_sub_add_right_eq_sub]; exact lower)
    refine ⟨(a, δ), ⟨((a, δ), ⟨q, hq⟩), eq, rfl⟩, ?_⟩
    simp only [Prod.dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos ha.1, abs_of_pos hd]
    exact max_lt (ha.2.trans_lt de) de
  obtain ⟨⟨v, q⟩, eq, hv⟩ := zero
  change v = (0, 0) at hv
  subst v
  exact ⟨q.val, ⟨q.property.1, by simpa [L] using eq⟩, q.property.2⟩

lemma common (hne : E.slice.Nonempty) :
    ∃ q ∈ E.slice, ∀ x y, q (E.act x y) = q x * q y := by
  classical
  let F (x : X) := {q : X → ℝ | ∀ y, q (E.act x y) = q x * q y}
  have closed (x) : IsClosed (F x) := by
    unfold F
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)
  suffices h : ∀ s : Finset X, (E.slice ∩ ⋂ x ∈ s, F x).Nonempty by
    obtain ⟨q, hq, eq⟩ := E.compact.inter_iInter_nonempty F closed h
    exact ⟨q, hq, Set.mem_iInter.mp eq⟩
  intro s
  clear closed
  unfold F
  induction s using Finset.induction_on generalizing E with
  | empty => simpa using hne
  | @insert x s _ ih =>
    obtain ⟨r, _, nonempty, _⟩ := E.eigenvalue hne x
    obtain ⟨q, hq, hs⟩ := ih (E.eigencone x r) nonempty
    refine ⟨q, ⟨hq.1.1, hq.2⟩, Set.mem_iInter₂.mpr fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · intro z
      rw [E.eigencone_value hq]
      exact congrFun hq.1.2 z
    · exact Set.mem_iInter₂.mp hs y hy

/-- Multiplicative extraction, preserving orbit growth. -/
theorem find {p} (hp : p ∈ E.slice) (x : X)
    : ∃ q ∈ E.slice,
      (∀ y z, q (E.act y z) = q y * q z)
        ∧ ∀ b, q x < b → ∀ᶠ n in atTop, p ((E.act x)^[n] E.e) < b ^ n := by
  obtain ⟨r, hr, nonempty, above⟩ := E.eigenvalue ⟨p, hp⟩ x
  obtain ⟨q, hq, mul⟩ := (E.eigencone x r).common nonempty
  refine ⟨q, ⟨hq.1.1, hq.2⟩, mul, ?_⟩
  rw [E.eigencone_value hq]
  intro b lt
  -- At an intermediate rate c, the source equation bounds the orbit by (c/a) c^n.
  obtain ⟨c, rc, cb⟩ := exists_between lt
  have hc := hr.trans_lt rc
  have hb := hc.trans cb
  obtain ⟨a, ha, v, hv, source⟩ :=
    E.resolve hp x hc hc.le (above c rc) (by simpa using E.shift hp.1 x)
  have rel (y) : a * p y + v (E.act x y) = c * v y := congrFun source y
  have bound (n : ℕ) : v ((E.act x)^[n] E.e) ≤ c ^ n := by
    induction n with
    | zero => simp [hv.2]
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      apply le_trans _ (mul_le_mul_of_nonneg_left ih hc.le)
      rw [← rel]
      exact le_add_of_nonneg_left (mul_nonneg ha.1.le (E.nonneg hp.1 _))
  have ratio := (div_lt_one hb).mpr cb
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos ha.1 hc) ratio
  filter_upwards [eventually_ge_atTop N] with n hn
  have small := (pow_le_pow_of_le_one (div_nonneg hc.le hb.le) ratio.le hn).trans_lt hN
  rw [div_pow, div_lt_div_iff₀ (pow_pos hb n) hc, mul_comm _ c] at small
  apply (mul_lt_mul_iff_right₀ ha.1).mp
  apply lt_of_le_of_lt _ ((mul_le_mul_of_nonneg_left (bound n) hc.le).trans_lt small)
  rw [← rel]
  exact le_add_of_nonneg_right (E.nonneg hv.1 _)

end Extract

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
