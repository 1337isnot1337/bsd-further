/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Clipper

/-!
# Mesh approximation of the chord

Modularity bounds the order error by the mesh step times the chord parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open scoped unitInterval

namespace Mesh

variable {X : Type*} [WBT X]

/-- Grade at strike u. -/
abbrev step (a b : X) (u : ℝ) : X := a ⊓ shift b (-u)

/-- Interpolant term at strike u. -/
abbrev term (a b : X) (t u : ℝ) : X := shift (step a b u) (t * u)

lemma term_le (a b : X) (t : I) (u : ℝ) :
    term a b t u ≤ chord a b t := by
  have h0 : shift (step a b u) 0 ≤ a := by rw [shift_zero]; exact inf_le_left
  have h1 : shift (step a b u) u ≤ b :=
    (shift_mono u inf_le_right).trans (by simp [shift_shift])
  have h := chord_mono h0 h1 t
  rwa [chord_shift, chord_same, mul_zero, zero_add] at h

def strike (r : ℝ) (n : ℕ) : ℝ := -20 + n * r

lemma strike_zero (r : ℝ) : strike r 0 = -20 := by simp [strike]
lemma strike_succ (r : ℝ) (n : ℕ) : strike r (n+1) = strike r n + r := by
  simp [strike];ring
lemma strike_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (strike r) :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hr)

lemma first {a b : X} {r : ℝ} (hab : a ≤ shift b 20) (t : ℝ) :
    term a b t (strike r 0) = shift a (t * (-20)) := by
  rw [strike_zero, term, step, neg_neg, inf_eq_left.mpr hab]

end Mesh

/-- Fine mesh for tolerance. -/
structure Gauge (p : ℕ) where
  n : ℕ
  r : ℝ
  nonneg : 0 ≤ r
  small : r ≤ eps p / 4
  fine : r ≤ 1e-9
  full : Mesh.strike r n = 20

/-- The gate estimates and the fixed lower separation impose independent
requirements on the mesh. It suffices to add their interval counts. -/
def Gauge.standard (p : ℕ) : Gauge p := by
  let n := 40000000000 + 160 * (p + 1)
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  refine ⟨n, 40 / n, by positivity, ?_, ?_, ?_⟩
  · unfold eps
    field_simp
    unfold n
    push_cast
    linarith
  · rw [div_le_iff₀ hn]
    unfold n
    push_cast
    linarith
  · unfold Mesh.strike
    field_simp
    ring

namespace Gauge

variable {p : ℕ} (G : Gauge p)

abbrev Nodes := Fin (G.n + 1)
abbrev u (a : G.Nodes) := Mesh.strike G.r a

lemma limits (a : G.Nodes) : -20 ≤ G.u a ∧ G.u a ≤ 20 :=
  ⟨(Mesh.strike_zero _).symm.le.trans (Mesh.strike_mono G.nonneg (Nat.zero_le _)),
    (Mesh.strike_mono G.nonneg (Nat.le_of_lt_succ a.isLt)).trans G.full.le⟩

end Gauge

namespace Segment

variable {H : Hall} {q : Request} (s : Segment H q) (G : Gauge q.p)
local notation "dQ" => fins q.D

def interpolant (t : ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty fun i : G.Nodes => Mesh.term s.a s.b t (G.u i)

lemma interpolant_le {t : ℝ} {z} :
    s.interpolant G t ≤ z ↔ ∀ a, Mesh.term s.a s.b t (G.u a) ≤ z := by
  simp [interpolant, Finset.sup'_le_iff]

/-- At each mesh strike u the chord lies under A(u) ⊔ B(u), with A
increasing and B decreasing. Modularity peels this bound one interval
at a time, charging A(v) ⊓ B(u) for consecutive strikes u, v. -/
lemma close_interpolant (t : I) :
    dist (s.interpolant G t) (chord s.a s.b t) ≤ t * G.r := by
  let A (u : ℝ) := shift s.a (t * u)
  let B (u : ℝ) := shift s.b (-u + t * u)
  let z := shift (s.interpolant G t) (t * G.r)
  have ht := t.prop.1
  have hr := mul_nonneg ht G.nonneg
  have above (u) : chord s.a s.b t ≤ A u ⊔ B u := by
    have ha : shift s.a (t * u) ≤ A u ⊔ B u := le_sup_left
    have hb : shift s.b (-u + t * u) ≤ A u ⊔ B u := le_sup_right
    have h := chord_mono ha hb t
    rwa [chord_shift, chord_same, show (1 - (t : ℝ)) * (t * u) + t * (-u + t * u) = (0 : ℝ) by
      ring, shift_zero] at h
  have low (i : G.Nodes) := (s.interpolant_le G (t := t)).mp le_rfl i
  have bound (i : ℕ) (hi : i ≤ G.n) :
      chord s.a s.b t ≤ z ⊓ A (Mesh.strike G.r i) ⊔ B (Mesh.strike G.r i) := by
    induction i with
    | zero =>
      have h := low 0
      change Mesh.term _ _ _ (Mesh.strike _ 0) ≤ _ at h
      rw [Mesh.first s.close.1] at h
      rw [Mesh.strike_zero, inf_eq_right.mpr (h.trans (le_shift _ hr))]
      exact above _
    | succ i ih =>
      let u := Mesh.strike G.r i
      have ha : A u ≤ A (u + G.r) := monotone_shift _ (by linarith)
      have hb : B (u + G.r) ≤ B u :=
        monotone_shift _ (by linarith only [mul_le_mul_of_nonneg_right t.prop.2 G.nonneg])
      have h := shift_mono (t * G.r) (low ⟨i, by omega⟩)
      change shift (Mesh.term _ _ _ u) _ ≤ z at h
      rw [Mesh.term, Mesh.step, shift_shift, ← mul_add, shift_inf, shift_shift] at h
      have k : B u ⊓ A (u + G.r) ≤ z :=
        (inf_le_inf (monotone_shift _ (by linarith)) le_rfl).trans (inf_comm ..).le |>.trans h
      rw [Mesh.strike_succ]
      refine (le_inf (ih (by omega)) (above (u + G.r))).trans ?_
      rw [sup_inf_assoc_of_le _ (inf_le_right.trans (ha.trans le_sup_left)),
        sup_comm (A _), inf_comm (B u), sup_inf_assoc_of_le _ hb, inf_comm (A _)]
      exact sup_le (le_sup_of_le_left (inf_le_inf le_rfl ha))
        (sup_le le_sup_right (le_sup_of_le_left (le_inf k inf_le_right)))
  have h := bound G.n le_rfl
  rw [G.full] at h
  have e := low ⟨G.n, Nat.lt_succ_self _⟩
  change Mesh.term _ _ _ (Mesh.strike _ G.n) ≤ _ at e
  rw [G.full, Mesh.term, Mesh.step, inf_eq_right.mpr s.close.2, shift_shift] at e
  refine (dist_mono_left ((s.interpolant_le G).mpr fun _ => Mesh.term_le ..)
    (h.trans (sup_le inf_le_left (e.trans (le_shift _ hr))))).trans ?_
  rw [dist_comm, dist_to_shift, H.rate_one, Real.sqrt_one, one_mul, abs_of_nonneg hr]

lemma interpolant_meets (t : I) (ht : 0 < (t : ℝ)) :
    Meets q (fun k _ g => H.dp (fins k) dQ _ g (s.interpolant G t) / Real.sqrt 2 / t) := by
  have d := s.close_interpolant G t
  constructor
  · intro j
    have h := H.dp_sub_le (fins (q.tests j).k) (q.tests j).g
      (d := dQ) (s.interpolant G t) (chord s.a s.b t)
    apply (div_le_iff₀ ht).mpr
    refine le_trans (div_le_self dist_nonneg (by norm_num)) ?_
    linarith only [d, h, s.upper t j, mul_le_mul_of_nonneg_left G.small ht.le]
  · rw [le_div_iff₀ ht, le_div_iff₀ (by positivity)]
    have h := H.dp_sub_le dQ q.w.diagonal (d := dQ)
      (chord s.a s.b t) (s.interpolant G t)
    rw [dist_comm] at h
    have r : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_iff]; norm_num
    linarith only [ht, d, h, s.lower t, mul_le_mul_of_nonneg_left G.fine ht.le,
      mul_le_mul_of_nonneg_right r ht.le]

end Segment
end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
