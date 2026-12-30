/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Prism
import OAI.NumberTheory.RankCircuits.LT.Finite.Shuttle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo

open XL.Auto

variable {R S : Type} [CommRing R] [CommRing S]

variable {i : S →+* R} {σ : R →+* R} {n : ℕ}

/-- Formal properties of a cyclic extension used for orbital algebra. -/
structure Sail (i : S →+* R) (σ : R →+* R) (n : ℕ) : Prop where
  inj : Function.Injective i
  fixed : ∀ x, σ x = x ↔ ∃ y, i y = x
  period : ∀ x, σ^[n] x = x
  free : ∃ u, ∀ j, 0 < j → j < n → IsUnit (u - σ^[j] u)
  pos : 0 < n
  prism : Prism R

open Polynomial

-- The determinant is a polynomial in the scalar. A unit value can
-- therefore be detected at a natural number, which is fixed by σ.
private lemma sample_line (r : Prism R) (A B : Pane R) (t : R) (h : IsUnit (A - t • B).det) :
    IsUnit B.det ∨ ∃ n : ℕ, IsUnit (A + (n:R) • B).det := by
  let P := C.mapMatrix A + (X : R[X]) • C.mapMatrix B
  have e (x : R) : P.det.eval x = (A + x • B).det := by
    change evalRingHom x P.det = _
    rw [RingHom.map_det]
    congr 1
    ext
    simp only [P, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, coe_evalRingHom, eval_mul, eval_C, eval_X]
  have u : IsUnit (P.det.eval (-t)) := by rwa [e, neg_smul, ← sub_eq_add_neg]
  obtain ⟨n, hn⟩ := r.sample P.det fun _ _ _ f v => (u.map f).ne_zero (v _)
  exact .inr ⟨n, by rwa [e] at hn⟩

namespace Sail

variable (s : Sail i σ n)
include s

/-- Matrix Hilbert-90 trick. -/
theorem hilbert {x y : GL2 R} (h : bfold (GL2.map σ) n x = bfold (GL2.map σ) n y)
    : ∃ g, g⁻¹ * x * GL2.map σ g = y := by
  let c (j) := bfold (GL2.map σ) j x * (bfold (GL2.map σ) j y)⁻¹
  have step (j) : x * GL2.map σ (c j) = c (j + 1) * y := by
    simp [c, bfold_succ', bfold_map_self, mul_assoc]
  obtain ⟨u,hu⟩ := s.free
  have sep (j) (hj : j ∈ Set.Ioo 0 n) : ∃ t, IsUnit (t - (σ ^ j) t) :=
    ⟨u, by simpa only [RingHom.coe_pow] using hu j hj.1 hj.2⟩
  obtain ⟨a,ha⟩ := Threader.unit_sweep σ sep (sample_line s.prism) n s.pos le_rfl
    (fun j => GL2.mat (c j)) (by simp [c, bfold_zero])
  use GL2.ofGL ((Matrix.isUnit_iff_isUnit_det _).mpr ha).unit
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply GL2.mat_injective
  rw [map_mul, map_mul, GL2.mat_map, GL2.mat_ofGL]
  exact Threader.intertwine_sweep σ (d := n) (by simpa only [RingHom.coe_pow] using s.period)
    x y c (by simp [c, h, bfold_zero]) step a

theorem base (x) : σ (i x) = i x := (s.fixed _).mpr ⟨_, rfl⟩

theorem baseGL (x) : GL2.map σ (GL2.map i x) = GL2.map i x := by ext <;> simp [s.base]

theorem unit {x} (h : IsUnit (i x)) : IsUnit x := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
  have e : σ b = b := h.mul_right_inj.mp (by rw [hb, ← s.base, ← map_mul, hb, map_one])
  obtain ⟨y, rfl⟩ := (s.fixed _).mp e
  exact isUnit_iff_exists_inv.mpr ⟨y, s.inj (by rw [map_mul, hb, map_one])⟩

theorem fixedGL {x} (h : GL2.map σ x = x) : ∃ y, GL2.map i y = x := by
  obtain ⟨a, ha⟩ := (s.fixed x.a).mp (congrArg GL2.a h)
  obtain ⟨b, hb⟩ := (s.fixed x.b).mp (congrArg GL2.b h)
  obtain ⟨c, hc⟩ := (s.fixed x.c).mp (congrArg GL2.c h)
  obtain ⟨d, hd⟩ := (s.fixed x.d).mp (congrArg GL2.d h)
  exact ⟨⟨a, b, c, d, s.unit (by simpa [ha, hb, hc, hd] using x.unit)⟩, GL2.ext ha hb hc hd⟩

end Sail

section

variable (σ)

/-- Twisted conjugation. -/
def whirl (δ g : GL2 R) : GL2 R := g⁻¹ * δ * GL2.map σ g

theorem whirl_one (δ) : whirl σ δ 1 = δ := by simp [whirl]

theorem whirl_mul (δ x y) : whirl σ δ (x * y) = whirl σ (whirl σ δ x) y := by
  simp [whirl, mul_assoc]

@[fun_prop]
theorem continuous_whirl [TopologicalSpace R] [IsTopologicalRing R] (h : Continuous σ) (δ)
    : Continuous (whirl σ δ) :=
  (continuous_inv.mul continuous_const).mul (GL2.continuous_map h)

end

namespace Sail

variable (s : Sail i σ n)
include s

theorem center (p : Reed S) {y} (h : traceDet (bfold (GL2.map σ) n y) = traceDet (GL2.map i p.mat))
    : ∃ g, bfold (GL2.map σ) n (whirl σ y g) = GL2.map i p.mat := by
  rw [p.map_mat] at h ⊢
  obtain ⟨g, hg⟩ := s.prism.cyclic _ _ h
  exact ⟨g, by rw [whirl, bfold_action, iterate_glmap_fixed σ s.period, hg]⟩

variable {p : Reed S} {δ} (hδ : bfold (GL2.map σ) n δ = GL2.map i p.mat)
include hδ

theorem fiber (y)
    : traceDet (bfold (GL2.map σ) n y) = traceDet (GL2.map i p.mat) ↔ ∃ g, whirl σ δ g = y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := s.center _ h
    obtain ⟨b, hb⟩ := s.hilbert (hδ.trans hg.symm)
    change whirl σ δ b = _ at hb
    exact ⟨b * g⁻¹, by rw [whirl_mul, hb, ← whirl_mul, mul_inv_cancel, whirl_one]⟩
  · rintro ⟨g, rfl⟩
    rw [whirl, bfold_traceDet_action σ s.period, hδ]

theorem comm : Commute δ (GL2.map i p.mat) := by
  simpa only [hδ, s.baseGL, iterate_glmap_fixed σ s.period] using! bfold_rotate (GL2.map σ) n δ

theorem comm' {x} (h : Commute x (GL2.map i p.mat)) : Commute δ x := by
  have hx := s.comm hδ
  rw [p.map_mat] at hx h
  exact (p.map i).commute hx h

theorem fixed_whirl (x) : whirl σ δ x = δ ↔ ∃ t, p.inc i t = x := by
  rw [whirl, mul_assoc, inv_mul_eq_iff_eq_mul]
  constructor
  · intro h
    have cm : Commute x (GL2.map i p.mat) := by
      simpa only [hδ, iterate_glmap_fixed σ s.period] using! bfold_intertwine (GL2.map σ) h.symm n
    obtain ⟨t, rfl⟩ := s.fixedGL (mul_left_cancel (h.trans (s.comm' hδ cm).eq.symm))
    have ht : Commute t p.mat := GL2.map_injective _ s.inj (by rw [map_mul, map_mul, cm.eq])
    exact ⟨⟨t, ht⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    rw [show p.inc i t = GL2.map i t from rfl, s.baseGL]
    exact s.comm' hδ ((p.mem.mp t.2).map _)

theorem stabilizer (x y) : whirl σ δ x = whirl σ δ y ↔ ∃ t, p.inc i t * x = y := by
  constructor
  · intro h
    have f : whirl σ δ (y * x⁻¹) = δ := by
      rw [whirl_mul, ← h, ← whirl_mul, mul_inv_cancel, whirl_one]
    obtain ⟨t, e⟩ := (s.fixed_whirl hδ _).mp f
    exact ⟨t, by rw [e, inv_mul_cancel_right]⟩
  · rintro ⟨t, rfl⟩
    rw [whirl_mul, (s.fixed_whirl hδ _).mpr ⟨t, rfl⟩]

theorem radial (t : p.torus) (k)
    : bfold (GL2.map σ) n (p.inc i t ^ k * δ) = GL2.map i ((t : GL2 S) ^ (k * n) * p.mat) := by
  let b := p.inc i t ^ k
  have c (m : ℕ) : δ * GL2.map σ (b ^ m) = b ^ m * δ := by
    rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc]
    exact (s.fixed_whirl hδ _).mpr ⟨(t ^ k) ^ m, by rw [map_pow, map_pow]⟩
  have f (m : ℕ) : bfold (GL2.map σ) m (b * δ) = b ^ m * bfold (GL2.map σ) m δ := by
    induction m with
    | zero => simp [bfold_zero]
    | succ m ih =>
      rw [bfold_succ', bfold_succ', bfold_map_self, bfold_map_self, ih, map_mul, pow_succ']
      simp only [← mul_assoc]
      rw [mul_assoc b δ, c, ← mul_assoc]
  rw [f, hδ, map_mul, pow_mul, map_pow, map_pow]
  rfl

end Sail

end OAI.NumberTheory.RankCircuits.LT.Geo
