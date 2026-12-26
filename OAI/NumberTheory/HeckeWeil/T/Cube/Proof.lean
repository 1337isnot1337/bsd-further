/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Cube.MicroConclusion

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Tensor TensorPrice CAT Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical BigOperators

namespace Challenge

variable {K ι : Type} [Field K] [Fintype ι]

omit [InnerProductSpace ℝ E] in
lemma prep [Laws] (c : Challenge (E := E) K ι) : ∃ A r, Ready c A r := by
  choose m nn move using fun W : Obj K ι => obj_motion W
  let A := max (max 1 (extent c.v)) (max (c.price c.T) (∑ W ∈ c.L, m W))
  let cost h := (Fintype.card ι : ℝ) ^ 2 * (fee ι A h + 280 * h * A) * (A / c.η)
  let floor h := ((1 : ℝ) - 2 * h) ^ Fintype.card ι * (c.price c.T - 1 / 2)
  have lim (f : ℝ → ℝ) (hf : Continuous f) :
      Tendsto (fun k => f (Batch.of k).h) atTop (𝓝 (f 0)) :=
    (hf.tendsto _).comp Batch.tendsto_h
  have sm := (lim (fee ι A) (by unfold fee; fun_prop)).eventually
    (ge_mem_nhds (show fee ι A 0 < c.η by simpa [fee] using c.pos))
  have wire := (lim (fun h => 16 * h * A) (by fun_prop)).eventually
    (ge_mem_nhds (show 16 * 0 * A < 1 by norm_num))
  have pay := (lim cost (by unfold cost fee; fun_prop)).eventually
    (ge_mem_nhds (show cost 0 < 1 / 8 by norm_num [cost, fee]))
  have core := (lim floor (by unfold floor; fun_prop)).eventually
    (le_mem_nhds (show c.price c.T - 1 < floor 0 by simp [floor]; norm_num))
  obtain ⟨k, hw, hs, hp, hc⟩ := (wire.and (sm.and (pay.and core))).exists
  refine ⟨A, Batch.of k, (le_max_left ..).trans (le_max_left ..),
    (le_max_right ..).trans (le_max_left ..), (le_max_left ..).trans (le_max_right ..),
    ?_, hw, hs, hp, hc⟩
  intro X p f g W hW
  exact (move W p f g).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    ((single_le_sum (fun x _ => nn x) hW).trans ((le_max_right ..).trans (le_max_right ..)))
    (sum_nonneg fun _ _ => p.d_nonneg ..)) _)

variable [Laws] [Geometry K] {c : Challenge (E := E) K ι} {A : ℝ} {r b : Batch}
variable {X : Type} [MetricSpace X] [Space X] {p : Price K X}

/-- The lower estimate uses relative step h² and averaging radius h.
Every extension with bounded wire costs stays within A h³ of the marks. -/
lemma Ready.lower (ok : Ready c A r) (e : p.d = dist) {a : Boundary ι r → X}
    (near : c.Near (p.pull a)) (f : Mesh ι X) (close : ∀ x ∈ box ι (N r b),
      dist (f x) (a (mark r b x)) ≤ r.h ^ 2 * r.h * A) :
    c.price c.T - 1 / 2 ≤ N r b * 𝔼 x ∈ grid ι (Cube.core r b), 𝔼 y ∈ grid ι (Cube.L r b),
      p.pull (stencil f (x + y)) c.T := by
  have hn := N_pos r b
  have hn' : 0 < (N r b : ℝ) := by exact_mod_cast hn
  have hr := r.pos_real
  have hb := b.pos_real
  have ht := r.hpos
  have ha := zero_lt_one.trans_le ok.large
  have hL := L_pos r b
  have twice := core_twice r b
  have m : 0 < Cube.core r b := by omega
  have core := core_L r b
  have ratio : r.h ^ 2 = (↑(r.n ^ 4 * b.n) : ℝ) / N r b := by
    simp only [Batch.h, N, Batch.side, Nat.cast_mul, Nat.cast_pow]
    field_simp
  obtain ⟨g, mean, loc, upper⟩ := ok.smooth e near (m := Cube.core r b) (R := Cube.L r b)
    (Nat.mul_pos (pow_pos r.pos 4) b.pos) (by rw [Cube.L, pow_succ', mul_assoc]) (by omega)
    ratio (by rw [← pow_succ]; exact pow_le_pow_of_le_one ht.le r.h_le (by decide)) f
    (by rwa [core])
  let D := grid ι (Cube.core r b)
  have ne := grid_nonempty (ι := ι) m
  have bound x (hx : x ∈ box ι (Cube.core r b)) :
      dist (FlatGrid.pos c.v (N r b) x) (refPos r c.v (mark r b x)) ≤ r.h * A ∧
        dist (g x) (a (mark r b x)) ≤ 16 * r.h * A := by
    rw [dist_comm]
    refine ⟨(mark_err (c := c) (mem_box.mpr fun i => (mem_box.mp hx i).trans (by omega))).trans
      (mul_le_mul (pow_le_of_le_one ht.le r.h_le (by decide)) ok.low
        (extent_nonneg _) ht.le), (loc _ hx).trans_eq ?_⟩
    unfold Batch.h
    field_simp
  have hd x (hx : x ∈ box ι (Cube.core r b)) y (hy : y ∈ box ι (Cube.core r b)) :
      dist (FlatGrid.pos c.v (N r b) x) (FlatGrid.pos c.v (N r b) y)
      ≤ dist (g x) (g y) + 35 * r.h * A := by
    have d := (abs_le.mp (near.pairs (mark r b x) (mark r b y))).1
    rw [Price.d_pull, e] at d
    have h : r.h ^ 6 ≤ r.h * A := (pow_le_of_le_one ht.le r.h_le (by decide)).trans
      (le_mul_of_one_le_right ht.le ok.large)
    obtain ⟨x₁, x₂⟩ := bound x hx
    obtain ⟨y₁, y₂⟩ := bound y hy
    rw [dist_comm] at y₁ x₂
    exact (dist_triangle4 _ (refPos r c.v (mark r b x)) (refPos r c.v (mark r b y)) _).trans
      (by linarith only [x₁, x₂, y₁, y₂, h, d,
        dist_triangle4 (a (mark r b x)) (g x) (g y) (a (mark r b y))])
  let q := fun x => (p.pull (stencil g x)).scale (N r b) (by positivity)
  -- Price upper bounds hold everywhere after smoothing. The two-sided
  -- distance requirement costs only the sum of deficits below those bounds.
  let debt i j x := dist (c.v i) (c.v j) + fee ι A r.h - (q x).d i j
  let bill x := ∑ i, ∑ j, debt i j x
  have avg : (𝔼 x ∈ D, bill x) * (A / c.η) ≤ 1 / 8 := by
    have h i j : (𝔼 x ∈ D, debt i j x) ≤ fee ι A r.h + 280 * r.h * A := by
      simp only [debt, q, Price.d_scale, Price.d_pull, e, expect_sub_distrib, D, expect_const ne]
      linarith only [lower_dist c.v hn twice g hd i j]
    simp only [bill, expect_sum_comm]
    refine le_trans (mul_le_mul_of_nonneg_right
      (sum_le_sum (fun i _ => sum_le_sum (fun j _ => h i j))) (div_nonneg ha.le c.pos.le)) ?_
    simpa only [sum_const, nsmul_eq_mul, card_univ, sq, mul_assoc] using ok.bill
  let P x := 𝔼 y ∈ grid ι (Cube.L r b), p.pull (stencil f (x + y)) c.T
  have at_x x (hx : x ∈ D) :
      c.price c.T - 3 / 8 ≤ N r b * P x + bill x * (A / c.η) := by
    have nn i j : 0 ≤ debt i j x := by
      have h := upper x hx _ (c.edge i j)
      have d : c.price.d i j = dist (c.v i) (c.v j) := by rw [price, Price.d_pull, c.base.dist]
      unfold debt
      rw [← d]
      exact sub_nonneg.mpr h
    have low : c.price c.T - 1 / 8 ≤ q x c.T + bill x * (A / c.η) := by
      rcases le_total (bill x) c.η with sm | big
      · refine le_add_of_le_of_nonneg (c.cert _ ?_ (fun W h => (upper x hx W h).trans
          (add_le_add_right ok.small _))) (mul_nonneg
          (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => nn ..))) (div_nonneg ha.le c.pos.le))
        intro i j
        have h : debt i j x ≤ c.η := (single_le_sum (f := fun k => debt i k x)
          (fun _ _ => nn ..) (mem_univ j)).trans ((single_le_sum
          (fun _ _ => sum_nonneg (fun _ _ => nn ..)) (mem_univ i)).trans sm)
        have h₀ := nn i j
        unfold debt at h h₀
        have pos : 0 ≤ fee ι A r.h := by unfold fee; positivity
        exact abs_le.mpr (by constructor <;> linarith only [h, h₀, pos, ok.small])
      · have d : A ≤ bill x * (A / c.η) := by rw [← mul_div_assoc, le_div_iff₀ c.pos]; nlinarith
        linarith only [d, ok.pay, (q x).nonneg c.T]
    -- Return to the original extension by Jensen with a common translation.
    let Y y := stencil f (x + y)
    have hm i : Mean (grid ι (Cube.L r b)) (r.h / N r b) (fun y => Y y i) (stencil g x i) := by
      simpa only [Y, stencil, add_comm, add_left_comm, add_assoc] using mean (x + step i 1)
    have j := jensen (grid_nonempty hL) (div_pos ht hn') hm (fun u => p.pull u c.T)
      (fun _ => Price.nonneg ..) (A := A)
      (fun z => by simpa only [e] using ok.motion p (stencil g x) z c.target)
      (fun u v t => Geodesic.chord p e u v t c.T)
    have d : N r b * (Fintype.card ι * (r.h / N r b) * (1 + A ^ 2)) ≤ 1 / 4 := by
      refine le_trans ?_ (ok.small.trans c.le)
      unfold fee
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) (sq_nonneg A)]
    change p.pull (stencil g x) c.T ≤ P x + _ at j
    change c.price c.T - 1 / 8 ≤ N r b * p.pull (stencil g x) c.T + _ at low
    linear_combination low + (N r b : ℝ) * j + d
  have h := le_expect ne at_x
  rw [expect_add_distrib, ← mul_expect, ← expect_mul] at h
  linear_combination h + avg

variable [Nonempty ι]

omit [Laws] in
lemma tiles_real (r b : Batch) :
    (#(grid ι (N r b)) : ℝ) = N r b * (J ι r b : ℝ) := by
  rw [← Fintype.card_coe]
  exact_mod_cast tiles (ι := ι) r b

omit [Laws] in
lemma core_real (r b : Batch) :
    (#(grid ι (Cube.core r b)) : ℝ) =
      N r b * (J ι r b : ℝ) * (1 - 2 * r.h) ^ Fintype.card ι := by
  rw [← tiles_real, card_grid, card_grid, Nat.cast_pow, Nat.cast_pow,
    ← mul_pow, ← core_div_N r b, mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')]

omit [Nonempty ι] in
lemma hull (q : Price K (Sites ι r b)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Space X) (p : Price K X)
      (a : Boundary ι r → X) (f : Mesh ι X),
      p.d = dist ∧ p.pull (fill b a f) = q := by
  obtain ⟨X, _, _, p, t, e, h⟩ := Geodesic.realize q
  let a := t ∘ Sum.inl
  let f x := t (.inr (clip _ x))
  refine ⟨X, inferInstance, inferInstance, p, a, f, e, ?_⟩
  have eq : fill b a f = t := by
    ext i
    cases i with
    | inl => rfl
    | inr x =>
      change t (.inr (clip _ x.val)) = _
      rw [clip_val]
  rwa [eq]

lemma Ready.good [Nontrivial E] (ok : Ready c A r) (b : Batch) :
    Good (c.outline r) c.v c.T c.L (device K ι r b) where
  lower := by
    intro q h cheap
    obtain ⟨X, _, _, p, a, f, e, rfl⟩ := hull q
    have near : c.Near (p.pull a) := by rwa [boundary_fill] at h
    have hr := r.pos_real
    have close x (hx : x ∈ box ι (N r b)) :
        dist (f x) (a (mark r b x)) ≤ r.h ^ 2 * r.h * A := by
      have t := cheap ⟨x, hx⟩
      rw [Price.d_pull, e] at t
      change ((r.n ^ 3 : ℕ) : ℝ) * dist (f x) (a (mark r b x)) ≤ c.price c.T at t
      rw [Nat.cast_pow] at t
      unfold Batch.h
      field_simp
      linarith only [t, ok.pay]
    have lo := ok.lower e near f close
    have h₀ : 0 ≤ 1 - 2 * r.h := by
      rw [← core_div_N r b]
      positivity
    let P x := p.pull (stencil f x) c.T
    calc
      _ ≤ J ι r b * ((1 - 2 * r.h) ^ Fintype.card ι * (N r b *
          𝔼 x ∈ grid ι (Cube.core r b), 𝔼 y ∈ grid ι (Cube.L r b), P (x + y))) :=
        mul_le_mul_of_nonneg_left (ok.core.trans
          (mul_le_mul_of_nonneg_left lo (pow_nonneg h₀ _))) (by positivity)
      _ = 𝔼 y ∈ grid ι (Cube.L r b), ∑ x ∈ grid ι (Cube.core r b), P (x + y) := by
        rw [expect_sum_comm, ← card_mul_expect, core_real]
        ring
      _ ≤ ∑ x ∈ grid ι (N r b), P x := by
        refine expect_le (grid_nonempty (L_pos ..)) fun y hy => ?_
        rw [← sum_image (g := fun x => x + y) (f := P) (fun _ _ _ _ he => add_right_cancel he)]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Price.nonneg ..)
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        refine mem_grid.mpr fun i => ?_
        have := core_L r b
        have h₁ := mem_grid.mp hx i
        have h₂ := mem_grid.mp hy i
        rw [Pi.add_apply]
        omega
      _ = _ := by
        rw [← sum_attach]
        exact sum_congr rfl fun x _ => (tile_fill p a f x c.T).symm
  upper := by
    intro B' _ f q h
    change Boundary ι r → B' at f
    change c.Near (q.pull f) at h
    have : Nonempty B' := ⟨f none⟩
    obtain ⟨X, _, _, p, k, e, rfl⟩ := Geodesic.realize q
    rw [← Price.pull_comp] at h
    have hr := r.pos_real
    have hb := b.pos_real
    have ha := zero_lt_one.trans_le ok.large
    have ht := r.hpos
    -- On the upper side use the much shorter step h⁵. Radius h⁴ keeps
    -- the wire costs small even after multiplication by h⁻³.
    have ratio : r.h ^ 5 = (↑(r.n * b.n) : ℝ) / N r b := by
      simp only [Batch.h, N, Batch.side, Nat.cast_mul, Nat.cast_pow]
      field_simp
    have wide : N r b + 2 * (r.n * (r.n * b.n)) ≤ N r b * 2 := by
      have he : r.n * (r.n * b.n) ≤ Cube.L r b := by
        rw [Cube.L, ← mul_assoc, ← sq]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right r.pos (by decide))
      have := four_L_le r b
      omega
    obtain ⟨g, _, loc, upper⟩ := ok.smooth e h (Nat.mul_pos r.pos b.pos)
      rfl wide ratio (by rw [← pow_succ]) ((k ∘ f) ∘ mark r b) (by intro x _; simp; positivity)
    let F : B' ⊕ Hidden ι r b → X := Sum.elim k (fun x => g x.val)
    refine ⟨p.pull F, (Price.pull_comp ..).symm, ?_⟩
    have eq : (p.pull F).pull (Sum.map f id) = p.pull (fill b (k ∘ f) g) := by
      rw [← Price.pull_comp]
      congr 1
      funext i
      cases i <;> rfl
    rw [eq]
    refine ⟨?_, fun _ => 1, fun _ => zero_le_one, ?_, ?_⟩
    · intro x
      rw [Price.d_pull, e]
      change ((r.n ^ 3:ℕ) : ℝ) * dist (g x.val) ((k ∘ f) (mark r b x.val)) ≤ 1
      refine (mul_le_mul_of_nonneg_left (loc _ x.property) (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) ok.wire
      rw [Nat.cast_pow]
      unfold Batch.h
      field_simp
    · simpa using (tiles_real (ι := ι) r b).le
    · intro x W hW
      rw [tile_fill]
      exact (upper _ x.property W hW).trans (add_le_add_right
        (ok.small.trans (c.le.trans (by norm_num))) _)

lemma wins [Nontrivial E] (c : Challenge (E := E) K ι) : c.Won := by
  obtain ⟨_, r, ok⟩ := prep c
  refine ⟨c.outline r, fun t => ?_⟩
  let b := Batch.of t
  have hb : t ≤ b.n := Nat.le_add_right ..
  exact ⟨device K ι r b, hb.trans (n_le_N ..), ok.good b⟩

end Challenge

public theorem square
    [Nontrivial E] {K : Type} [Field K] [Laws] [Geometry K] {H : Price K E} (h : Base H)
    : Square H :=
  reduction Challenge.wins h

end OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid
