/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Coffer.Discount
public import OAI.NumberTheory.HeckeWeil.T.Coffer.Finance
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Boundary
public import OAI.NumberTheory.HeckeWeil.T.Cube.Spec

/-!
# No tile discount

The square estimates, the boundary coupons, and transaction
finance give a short-selling contradiction if there's a discount.
This proves the height obstruction on all finite sets of sites.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice Cube.FlatGrid
open Cube (Device)

variable {Flat : Type} [NormedAddCommGroup Flat]
open scoped Classical

variable {K S B : Type} [Field K]

/-- Offer one product per hidden site. Each offer pays the same fixed number
of wires, all detecting drift at that single site. A menu takes the maximum
over the sites, so its cost is independent of the number of hidden sites. -/
private def grid (d : Device K S B) (z : Obj K S) (C : ℕ) (x : d.X) : Obj K (B ⊕ d.X) :=
  (Raw.edge K (.inr x) (.inl (d.mark x)) (Fin 2)).obj ^ (C * d.J) * ∏ i, d.place i z

private lemma placed {d : Device K S B} {z : Obj K S} (hz : z ≠ 0) (i) :
    d.place i z ≠ 0 := by simpa [Device.place] using hz

private lemma grid_live (d : Device K S B) {z : Obj K S} (hz : z ≠ 0) (C x) :
    grid d z C x ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Raw.edge_ne _ _ _ _)) (Finset.prod_ne_zero_iff.mpr fun i _ => placed hz i)

section Square
variable
  {H : Price K Flat} {w : Outline H}
  {s : S → Flat} {z : Obj K S} {L : Finset (Obj K S)} {d : Device K S w.B} {D C Y : Menu K w.B}

private lemma lower (h : Good w s z L d) (hz : z ≠ 0)
    (q : Price K (w.B ⊕ d.X))
    (off : BoundaryBound w.U (H.pull s z) w.C D C Y (q.pull Sum.inl)) :
    ∃ x, d.J * ((q.pull Sum.inl).pay D - (q.pull Sum.inl).pay C) ≤ q (grid d z w.C x) := by
  let a := Classical.arbitrary d.X
  rcases off with ⟨t, ht, mem, low, _⟩ | ⟨low, _⟩
  · have cost (x) : q (grid d z w.C x) =
        (w.C : ℝ) * d.J * q.d (.inr x) (.inl (d.mark x)) + ∑ i, q (d.place i z) := by
      have live := grid_live d hz w.C x
      unfold grid at *
      rw [q.mul (left_ne_zero_of_mul live) (right_ne_zero_of_mul live), q.pow, Nat.cast_mul,
        q.prod _ _ (fun i _ => placed hz i)]
      rfl
    by_cases close : ∀ x, w.C * (q.scale t ht.le).d (.inr x) (.inl (d.mark x)) ≤ H.pull s z
    · have g := h.lower (q.scale t ht.le) mem close
      simp only [Price.scale_apply, ← Finset.mul_sum] at g
      refine ⟨a, ?_⟩
      rw [cost]
      apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (q.d_nonneg ..))
      apply (mul_le_mul_iff_right₀ ht).mp
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (by linarith only [low]) (Nat.cast_nonneg _)).trans g
    push Not at close
    obtain ⟨x, hx⟩ := close
    refine ⟨x, ?_⟩
    rw [cost, mul_comm (w.C : ℝ), mul_assoc]
    apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ => q.nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [Price.d_scale] at hx
    linarith only [hx, low]
  · exact ⟨a, (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr low)).trans (q.nonneg _)⟩

private lemma rates {I : Type} [Fintype I] {N J : ℕ}
    (card : Fintype.card I = N * J) (npos : 0 < N)
    {t : ℝ} (ht : 0 < t)
    {e : I → ℝ} (he : (∑ i, e i) ≤ (N : ℝ) * J)
    (x : ℝ) :
    t * ∑ i, (t⁻¹ * (N : ℝ)⁻¹ * (x - 20) + 2 * (t⁻¹ * (N : ℝ)⁻¹ * e i)) ≤
      J * (x - 18) := by
  have np : (0 : ℝ) < N := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ t * ((N : ℝ) * J * (t⁻¹ * (N : ℝ)⁻¹ * (x - 20)) +
        2 * (t⁻¹ * (N : ℝ)⁻¹ * (N * J))) := by gcongr
    _ = _ := by
      rw [show (N : ℝ) * J * (t⁻¹ * (N : ℝ)⁻¹ * (x - 20)) +
          2 * (t⁻¹ * (N : ℝ)⁻¹ * (N * J)) =
          t⁻¹ * ((N : ℝ) * (N : ℝ)⁻¹ * (J * (x - 18))) by ring,
        mul_inv_cancel₀ np.ne', one_mul, mul_inv_cancel_left₀ ht.ne']

/-- Upper estimate / budget of an extending price.
Its pullback is tested on the mark wires and the tile placements.
The scale and error here are already in the units needed
for the tile discount lemma. -/
private lemma upper [Laws] (h : Good w s z L d)
    [Finite B] (f : w.B → B) (p : Price K B)
    (off : BoundaryBound w.U (H.pull s z) w.C D C Y (p.pull f)) :
    ∃ (q' : Price K (B ⊕ d.X)) (scale : ℝ) (err : d.Tile → ℝ),
      q'.pull Sum.inl = p ∧ 0 ≤ scale ∧
      let q := q'.pull (Sum.map f id)
      (∀ i, ∀ x ∈ L, q (d.place i x) ≤ scale * H.pull s x + err i) ∧
      ∀ x, (w.C : ℝ) * d.J * q.d (.inr x) (.inl (d.mark x)) +
        ∑ i, (scale * (H.pull s z - 20) + 2 * err i) ≤
          d.J * ((p.pull f).pay Y - (p.pull f).pay C) := by
  have jp : (0 : ℝ) ≤ d.J := Nat.cast_nonneg _
  rcases off with ⟨t, ht, mem, _, yield⟩ | ⟨_, yield⟩
  · obtain ⟨q', ext, sp, e, _, he, low⟩ := h.upper f (p.scale t ht.le) mem
    let q := q'.pull (Sum.map f id)
    refine ⟨q'.scale t⁻¹ (by positivity), t⁻¹ * (d.N : ℝ)⁻¹,
      (fun i => t⁻¹ * (d.N : ℝ)⁻¹ * e i), ?_, by positivity, ?_⟩
    · change (q'.pull Sum.inl).scale t⁻¹ (by positivity) = p
      rw [ext]
      ext
      rw [Price.scale_apply, Price.scale_apply, inv_mul_cancel_left₀ ht.ne']
    dsimp only
    constructor
    · intro i x hx
      change t⁻¹ * q (d.place i x) ≤ _
      rw [← mul_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((le_inv_mul_iff₀ (by exact_mod_cast d.Npos)).mpr (low i x hx))
        (by positivity)
    · intro x
      change (w.C : ℝ) * d.J * (t⁻¹ * q.d (.inr x) (.inl (d.mark x))) + _ ≤ _
      apply (mul_le_mul_iff_right₀ ht).mp
      rw [mul_add, mul_left_comm t, mul_inv_cancel_left₀ ht.ne', mul_comm (w.C : ℝ), mul_assoc]
      refine (add_le_add (mul_le_mul_of_nonneg_left (sp x) jp)
        (rates d.card d.Npos ht he _)).trans ?_
      rw [← mul_add, mul_left_comm t]
      exact mul_le_mul_of_nonneg_left (by linarith only [yield]) jp
  · let a := Classical.arbitrary w.B
    let k : B ⊕ d.X → B := Sum.elim id fun _ => f a
    refine ⟨p.pull k, 0, (fun _ => 0), ?_, le_rfl, ?_⟩
    · rw [← Price.pull_comp]; exact Cube.Geodesic.pull_id p
    dsimp only
    rw [← Price.pull_comp]
    refine ⟨fun i x _ => ?_, fun x => ?_⟩
    · rw [Device.place, Price.pull_apply, Obj.map_map, zero_mul, add_zero]
      exact le_of_eq (Laws.colocate p x (f a))
    simp only [zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    rw [Price.width_pull, Function.comp_id] at yield
    rw [Price.d_pull, mul_comm (w.C : ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ jp
    exact (mul_le_mul_of_nonneg_left (Laws.d_width p f a (d.mark x)) (by positivity)).trans
      (by linarith only [yield])

end Square

variable [NumberField K] [Ports K]
variable {H : Price K Flat} {w : Outline H} {s : S → Flat} {D C Y : Menu K w.B}

private lemma grid_finance [Laws] (sale : Discount (H.pull s))
    (supply : ∀ t : ℕ, ∃ d, t ≤ d.N ∧ Good w s sale.tile sale.tests d)
    (off : ∀ p, BoundaryBound w.U (H.pull s sale.tile) w.C D C Y p)
    [Finite B] (f : w.B → B) :
    Finance (Menu.map f D) (Menu.map f Y) := by
  apply Finance.credit (Menu.map f C)
  intro a
  obtain ⟨b, fund⟩ := Bond.crude.{1} (Raw.edge K false true (Fin 2)).obj
  obtain ⟨n, hn⟩ := exists_nat_gt ((w.C : ℝ) * b - a)
  obtain ⟨d, nd, h⟩ := supply n
  have ha : (w.C : ℝ) * b - d.N ≤ a :=
    sub_le_comm.mp (hn.le.trans (Nat.cast_le.mpr nd))
  let F := Sum.map f (id : d.X → d.X)
  choose q scale err ext nn track hi using
    fun p => upper h f p (off (p.pull f))
  let P : Policy K (B ⊕ d.X) (Price K B) :=
    ⟨q, (fun p => scale p * sale.slope),
      fun p => mul_nonneg (nn p) sale.nonneg⟩
  let t (x : d.X) := Obj.map F (grid d sale.tile w.C x)
  let x := Classical.arbitrary d.X
  have live : t x ≠ 0 := by simpa [t] using grid_live d sale.live w.C x
  let U : Menu K _ := ⟨Set.range t, Set.finite_range _, t x, Set.mem_range_self x, live⟩
  refine ⟨d.J, d.Jpos, _, inferInstance, Sum.inl, Sum.inl_injective, P, ext, U, ?_, fun q' => ?_⟩
  · rintro _ ⟨y, rfl⟩
    have tiles (i : d.Tile) :
        Bond P (Obj.map F (d.place i sale.tile)) (-1)
          (fun p => scale p * (H.pull s sale.tile - 20) + 2 * err p i) := by
      rw [Device.place, Obj.map_map]
      apply sale.bond _ P scale (fun p => err p i) nn (fun _ => rfl)
      intro p x hx
      rw [← Obj.map_map]
      exact track p i x hx
    let k : Bool → w.B ⊕ d.X := fun i => if i then .inl (d.mark y) else .inr y
    have wire := fund P (F ∘ k)
    rw [← Obj.map_map, ← Raw.map_obj, Raw.map_edge] at wire
    unfold t grid
    rw [map_mul, map_pow, map_prod]
    refine ((wire.pow _).mul (Bond.prod _ _ _ _ (fun i _ => tiles i))).mono ?_ (fun p => ?_)
    · rw [Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d.J)]
    · dsimp only
      rw [← p.pay_pull, ← p.pay_pull]
      rw [Nat.cast_mul]
      exact hi p y
  · dsimp only
    rw [← Price.pay_pull, ← Price.pay_pull]
    have eq : (q'.pull Sum.inl).pull f = (q'.pull F).pull Sum.inl := by
      rw [← q'.pull_comp, ← q'.pull_comp]
      rfl
    rw [eq]
    obtain ⟨y, hy⟩ := lower h sale.live (q'.pull F) (off _)
    exact hy.trans (q'.le_pay (Set.mem_range_self y))

/-- The fence on all finite arrangements from a square price. -/
theorem fence_square [Laws] (H : Price K Flat) (metric : H.d = dist)
    (sq : Square H) [Finite S] [Nonempty S] (s : S → Flat) :
    IsEmpty (Discount (H.pull s)) := by
  constructor
  intro sale
  obtain ⟨w, supply⟩ := sq s sale.tile sale.tests
  obtain ⟨a, b, unit⟩ := w.unit
  have one : (H.pull w.b).d a b = 1 := by rw [H.d_pull, metric, unit]
  obtain ⟨D, C, Y, gap, off⟩ :=
    coupons _ one w.nhds ((H.pull s).nonneg sale.tile) w.C
  apply gap.not_ge
  apply Price.pay_tx
  apply Finance.tx
  intro T _ _ f
  exact grid_finance sale supply off f

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
