/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Insert
import OAI.NumberTheory.RankCircuits.PriceGeometry.Crossing
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison

/-!
## Wire geometry for a fixed absolute value

Pair distances are the prices of two-dimensional wires, up to a factor of log 2.
Their convexity is therefore an instance of joint convexity of tensor prices.
Keeping the absolute value fixed lets us realize limits by prices again.
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor Set WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}

public theorem price_laws (p : Price W v) : WireLaws p.d where
  toIsPseudo := p.isPseudo
  convex x y z a b c t ht hx ha := by
    let L := Layout.wire false true (Fin 2)
    have cost (f : Bool → S) :
        p.real (L.map f) (wire (Fin 2) K) = p.d (f false) (f true) * log 2 := by
      simp only [L, Layout.wire, Layout.map_prod, Layout.map_atom]
      change p.real (Layout.wire (f false) (f true) (Fin 2)) (wire (Fin 2) K) = _
      simp [PriceCore.real, p.val_wire, Price.d]
    let pair (u w : S) (i : Bool) := if i then w else u
    have h := p.real_between L (wire (Fin 2) K) (pair x a) (pair y b) (pair z c) ht
      (fun i _ => by cases i; exact hx; exact ha)
    rw [cost, cost, cost, ← mul_assoc, ← mul_assoc t, ← add_mul] at h
    exact le_of_mul_le_mul_right h (log_pos (by norm_num : (1 : ℝ) < 2))
  crossing x y z w t u δ ht hu hl hr a b a' b' := by
    rw [← p.unit_d]
    exact crossing _
      (fun _ => p.ultra.apply_intCast_le_one (by simp) (map_one _) (by intro x; simp))
      x y z w t u δ ht hu hl hr a b a' b'

/-- If the distances converge, they are eventually bounded at every pair of sites.
Price compactness then realizes the limiting distance over the same field. -/
private lemma closed_dist (v : AbsoluteValue K ℝ) (S : Type) :
    IsClosed {d : Distance S | ∃ W, ∃ p : Price W v, p.d = d} := by
  refine isClosed_iff_ultrafilter.mpr fun d u hd hu => ?_
  have h : ∀ᶠ e in u, ∃ q : Σ W, Price (S := S) W v, q.2.d = e :=
    mem_of_superset hu fun _ ⟨W, p, hp⟩ => ⟨⟨W, p⟩, hp⟩
  obtain ⟨q, hq⟩ := h.choice
  have lim (x y : S) : Tendsto (fun e => (q e).2.d x y) u (𝓝 (d x y)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_id'.mpr hd) x) y).congr'
      (hq.mono fun _ he => congrFun (congrFun he.symm x) y)
  obtain ⟨W, p, _, hp, _⟩ := Price.compact u (fun e => (q e).2)
    (fun x y => ⟨d x y + 1, (lim x y).eventually (ge_mem_nhds (lt_add_one _))⟩)
  exact ⟨W, p, funext fun x => funext fun y => tendsto_nhds_unique (hp x y) (lim x y)⟩

private def family (v : AbsoluteValue K ℝ) : Family where
  good d := ∃ W, ∃ p : Price W v, p.d = d
  closed _ := closed_dist v _
  pull := by
    rintro _ _ _ _ _ _ _ ⟨_, p, rfl⟩ f
    exact ⟨_, p.pull f, funext fun _ => funext fun _ => p.pull_d ..⟩
  insert := by
    rintro _ _ _ _ ⟨_, p, rfl⟩ a b t ht
    obtain ⟨_, q, hq, be⟩ :=
      p.insert_many (fun _ : Unit => a) (fun _ => b) (fun _ => t) (fun _ => ht)
    let r := q.pull (fun x : Option _ => x.elim (.inr ()) Sum.inl)
    refine ⟨r.d, ⟨_, r, rfl⟩, ?_, ?_⟩
    · funext x y
      simp only [Distance.pull, r, q.pull_d]
      exact hq.d x y
    · simp only [Between, r, q.pull_d]
      exact be ()
  laws := by rintro _ _ _ _ ⟨_, p, rfl⟩; exact price_laws p

public theorem price_cat
    (p : Price W v) {t : ℝ} (ht : t ∈ Set.Icc 0 1) {a b m : S} (h : Between p.d a b m t) (z : S)
    : p.d m z ^ 2 ≤ (1 - t) * p.d a z ^ 2 + t * p.d b z ^ 2 - t * (1 - t) * p.d a b ^ 2 := by
  let f : Fin 4 → S := ![a,b,m,z]
  have hd : (family v).good ((p.pull f).d) := ⟨_, p.pull f, rfl⟩
  have he : Between ((p.pull f).d) 0 1 2 t := by
    simp only [Between, p.pull_d]
    exact h
  have := (family v).cat hd ht he 3
  simp only [p.pull_d] at this
  exact this

end OAI.NumberTheory.RankCircuits.Geo
