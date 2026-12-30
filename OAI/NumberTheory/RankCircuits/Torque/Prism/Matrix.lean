/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Prism.Rail
public import OAI.NumberTheory.RankCircuits.Pas.Axis.Matrix
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Newton

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open Pas Matrix

def binCell (m : ℕ) (g : ℤ) : Matrix (Twin m) (Twin m) ℤ :=
  (binM (2 * m) (twinZ (m := m) g)).submatrix id (twinEquiv m)

/-- Scaled inverse in original coefficient indexing. -/
def decoder (m k : ℕ) (g : ℤ) : Matrix (Fin (2 * m)) (Twin m) ℤ :=
  Classical.epsilon fun B =>
    binM (2 * m) (twinZ (m := m) g) * B = denom k • 1
      ∧ B * binM (2 * m) (twinZ (m := m) g) = denom k • 1

lemma decoder_spec {m k} {g : ℤ} (h : m ≤ g.natAbs ∧ g.natAbs + 2*m ≤ k) :
    binM (2*m) (twinZ (m := m) g) * decoder m k g = denom k • 1 ∧
      decoder m k g * binM (2*m) (twinZ (m := m) g) = denom k • 1 :=
  Classical.epsilon_spec (twin_inverse (offsets g) (by simpa using h.1) (by simpa using h.2))

def decCell (m k : ℕ) (g : ℤ) : Matrix (Twin m) (Twin m) ℤ :=
  (decoder m k g).submatrix (twinEquiv m) id

lemma decCell_right {m k} {g : ℤ} (h : m ≤ g.natAbs ∧ g.natAbs + 2*m ≤ k) :
    binCell m g * decCell m k g = denom k • 1 := by
  rw [binCell, decCell, submatrix_mul_equiv, submatrix_id_id, (decoder_spec h).1]

private lemma vary_scalar_one {S A : Type*} (p : Port S A) [DecidableEq S] [DecidableEq A]
    (c : ℤ) :
    p.vary (fun _ => c • (1 : Matrix A A ℤ)) = c • 1 := by
  simp_rw [smul_one_eq_diagonal]
  exact p.vary_diagonal (fun _ _ => c)

namespace Rail

variable {S : Type*} {m : ℕ} (R : Rail S m)

def encode : Matrix S S ℤ := R.strip.vary (fun s => binCell m (R.gap s))
def decode (k : ℕ) : Matrix S S ℤ := R.strip.vary (fun s => decCell m k (R.gap s))

lemma encode_eq {s t} (h : R.strip.Fiber s t) :
    R.encode s t = Ring.choose (R.node s) (R.index t) :=
  R.strip.vary_of_fiber _ h

lemma encode_fiber {s t} (h : R.encode s t ≠ 0) : R.strip.Fiber s t :=
  R.strip.fiber_of_vary_ne _ h

variable [Fintype S] [DecidableEq S]

lemma encode_decode {k} (hk : R.Fits k) : R.encode * R.decode k = denom k • 1 := by
  rw [encode, decode, ← R.strip.vary_mul _ _ (R.stable.map _)]
  simp_rw [decCell_right (hk _)]
  exact vary_scalar_one ..

lemma decode_encode {k} (hk : R.Fits k) : R.decode k * R.encode = denom k • 1 :=
  reverse_scaled_inverse (Equiv.refl _) (denom_pos _).ne' (R.encode_decode hk)

lemma factor {k} (hk : R.Fits k) {r} (hr : R.strip.Free r) :
    ∃ U N B : Matrix S S ℤ,
      R.encode * U = N ∧
      (∀ s t, U s t ≠ 0 → R.index s ≤ R.pos r t) ∧
      (∀ s t, N s t ≠ 0 → R.strip.Fiber s t ∧ R.pos r t ≤ R.pos r s) ∧
      N * B = denom k • 1 := by
  -- The gap and route are constant on each fiber. Choose the Newton basis
  -- from these two values, then reindex its columns by the route.
  let Gap := {g : ℤ // m ≤ g.natAbs ∧ g.natAbs + 2 * m ≤ k}
  let gap (s : S) : Gap := ⟨R.gap s, hk s⟩
  have stable : R.strip.Free gap := fun s a => Subtype.ext (R.gap_put s a)
  let D (g : Gap) (q : Route) :=
    Classical.choice (twin_newton (m := m) (k := k) (offsets g.val)
      (by simpa using g.property.1) (by simpa using g.property.2) q.first q.rev)
  let U g (q : Route) := (D g q).U.submatrix (twinEquiv m) q.pos
  let N g (q : Route) := (D g q).N.submatrix id q.pos
  let B g (q : Route) := (D g q).B.submatrix q.pos id
  refine ⟨R.strip.vary (fun s => U (gap s) (r s)),
    R.strip.vary (fun s => N (gap s) (r s)),
    R.strip.vary (fun s => B (gap s) (r s)), ?_, ?_, ?_, ?_⟩
  · rw [encode, ← R.strip.vary_mul _ _ (stable.map₂ hr U)]
    apply congrArg R.strip.vary
    funext s
    unfold U N
    rw [binCell, twinZ, submatrix_mul_equiv, (D (gap s) (r s)).factor]
  · intro s t v
    have f := R.strip.fiber_of_vary_ne _ v
    rw [R.strip.vary_of_fiber _ f] at v
    rw [pos, hr.fiber f]
    exact le_of_not_gt fun h => v ((D (gap s) (r s)).upper _ _ h)
  · intro s t v
    have f := R.strip.fiber_of_vary_ne _ v
    rw [R.strip.vary_of_fiber _ f] at v
    rw [pos, hr.fiber f]
    refine ⟨f, le_of_not_gt fun h => v ?_⟩
    simpa [N, pos, Route.pos] using (D (gap s) (r s)).lower _ _ h
  · rw [← R.strip.vary_mul _ _ (stable.map₂ hr B)]
    have right (s : S) : N (gap s) (r s) * B (gap s) (r s) = denom k • 1 := by
      unfold N B
      rw [submatrix_mul_equiv, submatrix_id_id, (D (gap s) (r s)).right]
    simp_rw [right]
    exact vary_scalar_one ..

omit [Fintype S] [DecidableEq S] in
/-- Archimedean entry bound for rails of controlled gap. -/
lemma encode_bound {w : ℝ} (hw : 0 ≤ w) (hgap : ∀ s, |(R.gap s : ℝ)| ≤ m * Real.exp w) (s t) :
    |(R.encode s t : ℝ)| ≤ Real.exp (2*m*(2+w)) := by
  by_cases h : R.encode s t = 0
  · simpa [h] using (Real.exp_pos (2*m*(2+w))).le
  rw [R.encode_eq (R.encode_fiber h)]
  have n : |(R.node s : ℝ)| ≤ ↑(2*m) * Real.exp w := by
    rw [R.node_eq]
    push_cast
    rw [two_mul, add_mul]
    apply (abs_add_le ..).trans
    apply add_le_add
    · rw [abs_of_nonneg (by positivity)]
      apply le_trans (b := (m : ℝ))
      · exact_mod_cast (R.page.get s).isLt.le
      · exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp hw)
    · split
      · exact hgap s
      · rw [abs_zero]
        positivity
  simpa using abs_bin_le hw n (R.index t).isLt.le

end Rail
end OAI.NumberTheory.RankCircuits.Prism
