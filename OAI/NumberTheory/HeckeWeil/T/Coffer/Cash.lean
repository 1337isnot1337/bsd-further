/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Coffer.Vault
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Composition

/-!
# Cash a restriction

Applying the tinting lemma to the payout terms in the vault for
a power makes every restriction attainable at rate zero from the
alphabet of backed objects. A small positive budget per copy absorbs
all the logarithmic overhead.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical

variable {K S X Y : Type} [Field K] [NumberField K] [Ports K] [Fintype X] [Fintype Y]

/-- Overhead for polynomially many terms. -/
def charge (d n : ℕ) : ℝ := d * bits (Fin (n + 1))

theorem charge_nonneg (d n) : 0 ≤ charge d n := mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)

theorem charge_add (d e n) : charge (d + e) n = charge d n + charge e n := by
  rw [charge, charge, charge, Nat.cast_add, add_mul]

theorem two_charge (d n) : (2 : ℝ) ^ charge d n = ↑(n + 1 : ℕ) ^ d := by
  rw [charge, mul_comm, Real.rpow_mul_natCast (by norm_num), rpow_bits, Fintype.card_fin]

open Filter in
theorem eventually_charge_le (d) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, charge d n ≤ ε * n := by
  filter_upwards [eventually_poly_le d hε] with n hn
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp ((two_charge d n).le.trans hn)

private def act (d : X × Y → ℤ) (v : X → K) (y : Y) : K := ∑ x, v x * d (x, y)

variable {σ : NumberField.InfinitePlace K}

omit [Ports K] [Fintype Y] in
private theorem entry_act (d : X × Y → ℤ) (v : X → K) (z : ℂ) (y)
    : z * σ.embedding (act d v y) = ∑ x, (z * σ.embedding (v x)) * d (x, y) := by
  simp [act, map_sum, map_intCast, mul_assoc, Finset.mul_sum]

private theorem fits_act_fin
    {w : FinPorts K} (d : X × Y → ℤ) {v : X → K} {a} (h : Fits (.inl w) v a)
    : Fits (.inl w) (act d v) a := by
  intro y
  refine Small.sum _ _ fun x _ => ?_
  simpa only [add_zero] using (h x).mul (Small.of_int (isIntegral_intCast (B := K) (d (x, y))))

private theorem fits_scaled {v : X → K} (a g : ℝ)
    : Fits (.inr σ) v (g + a)
      ↔ ∑ x, ‖↑((2 : ℝ) ^ (-a)) * σ.embedding (v x)‖ ^ 2 ≤ ((2 : ℝ) ^ g) ^ 2 := by
  simp only [Fits, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [Real.rpow_neg (by norm_num), inv_pow, inv_mul_le_iff₀ (by positivity), two_add, mul_pow,
    mul_comm (((2 : ℝ) ^ g) ^ 2)]

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {W : Accept K S}

private theorem ticket_of_tintable
    {a b c : ℝ} (h : Vault L v a b W)
    (stable : ∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tintable : ∀ (E : Type) [Fintype E] (f : E → X → ℂ), ∃ (B : Type) (_ : Fintype B),
      Fintype.card B ≤ (2 : ℝ) ^ c
        ∧ ∃ (p : B → K) (d : B → X × Y → ℤ),
          (∀ y, z y = ∑ i, p i * act (d i) v y)
            ∧ ∀ i,
              (L.prod M).Pure (d i)
                ∧ ∑ e, ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2 ≤ Fintype.card Y * ∑ e, ∑ x, ‖f e x‖ ^ 2)
    {A : Alpha K S} {k : ℕ} (hk : 0 < k)
    (accept : ∀ x, Backed x (a + (bits (NumberField.InfinitePlace K) + b)) b W → (k, x) ∈ A)
    : Single A k (Raw.of M z).obj c := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j eq g using h
  let E := Σ σ : NumberField.InfinitePlace K, I (.inr σ)
  let wt (e : E) : ℝ := u (.inr e.1) + j (.inr e.1) e.2
  let f (e : E) (x : X) : ℂ := ↑((2 : ℝ) ^ (- wt e)) * e.1.embedding (w (.inr e.1) e.2 x)
  obtain ⟨B, tB, hB, p, d, ez, h⟩ := tintable E f
  let r := bits (NumberField.InfinitePlace K) + b
  let extra := bits Y + r
  have he : 0 ≤ extra := add_nonneg (bits_nonneg _) (add_nonneg (bits_nonneg _) hb)
  have cost : ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ (2 : ℝ) ^ r := by
    have little (e : E) : ∑ x, ‖f e x‖ ^ 2 ≤ 1 := by
      have a := (fits_scaled (σ := e.1) (wt e) 0 (v := w (.inr e.1) e.2))
      rw [zero_add, Real.rpow_zero, one_pow] at a
      exact a.mp (g _ _).1
    refine (Finset.sum_le_sum fun e _ => little e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold E r
    rw [Fintype.card_sigma, Nat.cast_sum, two_add, rpow_bits, ← Finset.card_univ, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun σ _ => hi _
  have cost' : ↑(Fintype.card Y) * ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ ((2 : ℝ) ^ extra) ^ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ extra := by
        unfold extra
        rw [two_add]
        exact mul_le_mul_of_nonneg (card_le_rpow_bits Y) cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) he)
  have bound : bits B + 0 ≤ c := by
    rw [add_zero]
    rcases isEmpty_or_nonempty B with _ | _
    · rwa [bits_subsingleton]
    exact (bits_le_iff B c).mpr hB
  refine (Single.of_sum M z (fun i => act (d i) v) p ez
    (fun i => Single.atom (accept _ (Vault.backed ?_)) hk)).mono Set.Subset.rfl bound
  refine ⟨
    fun y => IsIntegral.sum _ (fun x _ => (hv x).mul (isIntegral_intCast _)),
    (fun t => extra + u t),
    ?_,
    fun t => ?_
  ⟩
  · rw [tax_add, tax_const]
    unfold extra r
    linarith only [hu]
  refine ⟨
    I t,
    tI t,
    hi t,
    (fun k => act (d i) (w t k)),
    j t,
    fun y => ?_,
    fun k => ⟨?_, fun hn => ?_⟩
  ⟩
  · unfold act
    simp_rw [eq t, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [add_assoc]
    cases t with
    | inl => exact (fits_act_fin _ (g _ k).1).mono (le_add_of_nonneg_left he)
    | inr σ =>
      rw [fits_scaled]
      simp_rw [entry_act]
      refine le_trans ?_ ((h i).2.trans cost')
      have e (x)
          : ↑((2 : ℝ) ^ (-(u (.inr σ) + j (.inr σ) k))) * σ.embedding (w (.inr σ) k x)
            = f ⟨σ, k⟩ x :=
        rfl
      simp_rw [e]
      exact Finset.single_le_sum
        (f := fun e => ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ (⟨σ, k⟩ : E))
  · have rel : Obj.Res (Raw.of L (w t k)).obj (Raw.of M (act (d i) (w t k))).obj :=
      Obj.res_obj.mpr ((Layout.res_iff L M _ _).mpr
        ⟨_, (h i).1.hom (Int.castRingHom K), fun _ => rfl⟩)
    exact stable _ _ _ rel ((g t k).2 (rel.ne hn)) hn

private theorem ticket_power [Fintype S] [Nonempty X] (res : L.Res v M z)
    : ∃ d, ∀ (n : ℕ) (a b : ℝ) (W : Accept K S),
      0 ≤ b → (∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j) → Vault (L.pow n) (tpow v n) a b W →
      ∀ {A : Alpha K S} {k : ℕ}, 0 < k →
      (∀ x, Backed x (a + (bits (NumberField.InfinitePlace K) + b)) b W → (k, x) ∈ A) →
      Single A k ((Raw.of M z).obj ^ n) (charge d n) := by
  obtain ⟨m, hm, hz⟩ := (Layout.res_iff _ _ _ _).mp res
  refine ⟨Fintype.card (X × Y) + Fintype.card X * Fintype.card S,
    fun n a b W hb stable h A k hk accept => ?_⟩
  rw [← Raw.power_obj]
  refine ticket_of_tintable (M := M.pow n) (z := tpow z n)
    h stable hb (charge_nonneg ..) ?_ hk accept
  intro E tE f
  obtain ⟨B, tB, hB, p, d, e, pure⟩ := benign_power hm n f
  refine ⟨B, tB, by rw [two_charge]; exact_mod_cast hB, p, d, fun y => ?_, pure⟩
  rw [tpow_apply]
  simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, e, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold act
  simp_rw [Finset.mul_sum, tpow_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-! ### Bonds and their rates -/

universe u

/-- Prices on the working site set, with slopes. -/
structure Policy (K S : Type) [Field K] (I : Type u) where
  price : I → Price K S
  slope : I → ℝ
  nonneg : ∀ i, 0 ≤ slope i

variable {I : Type u}

/-- Price cut: allowable given a bill at each price. -/
def Policy.within (P : Policy K S I) (b : I → ℝ) : Accept K S := fun x j =>
  ∀ i, P.price i x + P.slope i * j ≤ b i

/--
A bond: if nonzero, comes by restriction from a tensor with vaults
for its powers, at mass per copy `a`, logarithmic overhead and bill
per copy `b`.
-/
def Bond (P : Policy K S I) (x : Obj K S) (a : ℝ) (b : I → ℝ) : Prop :=
  x ≠ 0
    → ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (v : X → K),
      Obj.Res (Raw.of L v).obj x
        ∧ ∃ d, ∀ n : ℕ,
          Vault (L.pow n) (tpow v n) (n * a) (charge d n) (P.within (fun i => n * b i))

namespace Bond

variable {P : Policy K S I} {x y : Obj K S} {a a' : ℝ} {b b' : I → ℝ}

lemma zero : Bond P (0 : Obj K S) a b := fun h => (h rfl).elim

lemma mono (h : Bond P x a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    Bond P x a' b' := by
  intro hx
  obtain ⟨X, tX, L, v, rel, d, g⟩ := h hx
  exact ⟨X, tX, L, v, rel, d, fun n => (g n).mono
    (by gcongr) le_rfl (fun _ _ h i => (h i).trans
      (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)))⟩

lemma res (h : Bond P x a b) (rel : x.Res y) :
    Bond P y a b := by
  intro hy
  obtain ⟨X, tX, L, v, r, g⟩ := h (rel.ne hy)
  exact ⟨X, tX, L, v, r.trans rel, g⟩

private theorem via_obj
    {α β}
    (eq : (Raw.of L v).obj = (Raw.of M z).obj) (ne : (Raw.of L v).obj ≠ 0) (h : Vault M z α β W)
    : Vault L v α β W := by
  obtain ⟨e, he, eq⟩ := Raw.iso_of eq ne
  rw [show v = z ∘ e from funext eq]
  exact h.comap e he

lemma mul (hx : Bond P x a b) (hy : Bond P y a' b') :
    Bond P (x * y) (a + a') (fun i => b i + b' i) := by
  intro hn
  obtain ⟨X, tX, L, v, r, c, g⟩ := hx (left_ne_zero_of_mul hn)
  obtain ⟨Y, tY, M, z, s, d, h⟩ := hy (right_ne_zero_of_mul hn)
  refine ⟨X × Y, inferInstance, L.prod M, tmul v z, r.mul s, c + d, fun n => ?_⟩
  rw [charge_add, mul_add]
  refine via_obj ?_ ?_ ((g n).prod (h n) ?_)
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj =
      ((Raw.of L v).power n).obj * ((Raw.of M z).power n).obj
    rw [Raw.power_obj, Raw.power_obj, Raw.power_obj, Raw.prod_obj, mul_pow]
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj ≠ 0
    rw [Raw.power_obj, Raw.prod_obj]
    exact pow_ne_zero _ ((r.mul s).ne hn)
  · intro x j y k hx hy _ i
    rw [Int.cast_add]
    linarith only [hx i, hy i, (P.price i).mul_le x y]

lemma of_fits (hv : IntegralEntries v) (g : ∀ t, Fits t v a) :
    Bond P (Raw.of L v).obj a (fun i => P.price i (Raw.of L v).obj) := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, 0, fun n => ?_⟩
  rw [charge, Nat.cast_zero, zero_mul]
  refine Vault.trivial (hv.pow _) (fun t => (g t).pow _) ?_
  intro i
  rw [Int.cast_zero, mul_zero, add_zero]
  change P.price i ((Raw.of L v).power n).obj ≤ _
  rw [Raw.power_obj, (P.price i).pow]

lemma one : Bond P (1 : Obj K S) 0 (fun _ => 0) := by
  refine (of_fits (L := (Raw.one K S).lay) (v := (Raw.one K S).val)
    (fun _ => isIntegral_one) (fun _ => Fits.unit _)).mono le_rfl fun i => ?_
  exact (P.price i).one.le

lemma prod {J : Type*} (t : Finset J) (x : J → Obj K S) (a : J → ℝ) (b : J → I → ℝ)
    (h : ∀ j ∈ t, Bond P (x j) (a j) (b j)) :
    Bond P (∏ j ∈ t, x j) (∑ j ∈ t, a j) (fun i => ∑ j ∈ t, b j i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (one (P := P))
  | insert j t hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).mul
      (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))

lemma pow (h : Bond P x a b) (n : ℕ) :
    Bond P (x ^ n) (n * a) (fun i => n * b i) := by
  simpa only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using
    prod (P := P) (Finset.univ : Finset (Fin n)) (fun _ => x) (fun _ => a) (fun _ => b)
      (fun _ _ => h)

/-- Crude bound on a fixed object after arbitrary site relabeling. -/
theorem crude (x : Obj K S)
    : ∃ a, ∀ {T : Type} {J : Type u} (P : Policy K T J) (f : S → T),
      Bond P (Obj.map f x) a (fun i => P.price i (Obj.map f x)) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨z, hz, h⟩ := clear r.val
  obtain ⟨a, ha⟩ := solid_fits h
  refine ⟨a, fun {T J} P f => ?_⟩
  let L := r.lay.map f
  let x := (Raw.of L r.val).obj
  let y := (Raw.of L (z • r.val)).obj
  have rel : x.Res y := by
    apply Obj.res_obj.mpr
    rw [show z • r.val = (fun i => r.val i * z) from funext fun _ => mul_comm ..]
    exact Layout.res_mul _ (L.pure_const _)
  have inv : y.Res x := by
    apply Obj.res_obj.mpr
    change L.Res (z • r.val) L r.val
    have eq : (fun i => (z • r.val) i * z⁻¹) = r.val :=
      funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ hz, one_mul]
    simpa only [eq] using Layout.res_mul (z • r.val) (L.pure_const z⁻¹)
  exact (((of_fits (L := L) h ha).res inv).mono le_rfl fun i => (P.price i).res rel)

end Bond

/-- Vault alphabet indexed by length. -/
def Policy.paid (P : Policy K S I) (a δ : ℝ) (b : I → ℝ) : Alpha K S :=
  {p | Backed p.2 (p.1 * a) (p.1 * δ) (P.within fun i => p.1 * b i)}

variable {P : Policy K S I} {x : Obj K S} {a δ : ℝ} {b : I → ℝ}

open Filter in
lemma Bond.rate [Finite S] {m : ℕ} (hc : Complete (P.paid a δ b)) (hm : 0 < m)
    (hδ : 0 < δ) (h : Bond P x (m * (a - δ)) (fun i => m * b i)) :
    Rate (P.paid a δ b) m x 0 := by
  by_cases hx : x = 0
  · rw [hx]; exact rate_zero _ _
  let := Fintype.ofFinite S
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨X, tX, L, v, rel, c, g⟩ := h hx
  have : Nonempty X := ⟨(Raw.exists_ne (rel.ne hx)).choose⟩
  obtain ⟨d, p⟩ := ticket_power (Obj.res_obj.mp rel)
  apply rate_of_exact hc hm
  intro ε he
  have half : 0 < (m : ℝ) * δ / 2 := by positivity
  have big := (tendsto_natCast_atTop_atTop.atTop_mul_const half).eventually
    (eventually_ge_atTop (bits (NumberField.InfinitePlace K)))
  obtain ⟨n, hn, large, cl, dl⟩ := ((eventually_gt_atTop 0).and
    (big.and ((eventually_charge_le c half).and
      (eventually_charge_le d (by positivity : 0 < ε * m))))).exists
  refine ⟨n, hn, Single.mono (p n _ _ _ (charge_nonneg ..) ?_ (g n)
    (Nat.mul_pos hm hn) ?_) Set.Subset.rfl ?_⟩
  · exact fun _ _ _ rs hr _ i => (add_le_add_left ((P.price i).res rs) _).trans (hr i)
  · intro y hy hnz Y _ M z eq
    dsimp only
    rw [Nat.cast_mul]
    refine (hy hnz M z eq).mono ?_ ?_ ?_
    · linarith only [large, cl]
    · linarith only [cl, charge_nonneg c n]
    · intro u j hu i
      simpa only [mul_assoc, mul_left_comm (m : ℝ) (n : ℝ)] using hu i
  · rwa [Nat.cast_mul, ← mul_assoc]

open Filter in
/-- A nonzero bonded object supplies all coordinate vectors after passing
to a sufficiently large multiple. The same multiple works in every format. -/
lemma Bond.complete {J : ℕ} (hj : 0 < J) (hδ : 0 < δ) (hx : x ≠ 0)
    (h : Bond P x (J * (a - δ)) (fun i => J * b i)) :
    ∃ k : ℕ, 0 < k ∧ Complete (P.paid (↑(J * k) * a) (↑(J * k) * δ) (fun i => ↑(J * k) * b i)) := by
  obtain ⟨X, _, L, v, rel, d, g⟩ := h hx
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (eventually_charge_le d (by positivity : 0 < J * δ)))
  have hk' (n) (hn : k ≤ n) := (hk n hn).2
  refine ⟨k, (hk k le_rfl).1, complete_of_basis ?_⟩
  intro m hm Y _ M y
  let := Fintype.ofFinite Y
  let n := m * k
  obtain ⟨i, hi⟩ := Raw.exists_ne (show ((Raw.of L v).power n).obj ≠ 0 by
    rw [Raw.power_obj]; exact pow_ne_zero _ (rel.ne hx))
  obtain ⟨hv, u, hu, h⟩ := g n
  let basis (t : K) (z : Y) := if z = y then t else 0
  refine ⟨_, hi, Vault.backed (v := basis (tpow v n i)) ?_⟩
  refine ⟨fun z => ?_, u, ?_, fun t => ?_⟩
  · unfold basis
    split
    · exact hv i
    · exact isIntegral_zero
  · dsimp only
    rw [Nat.cast_mul]
    unfold n at hu
    rw [Nat.cast_mul] at hu
    linarith only [hu, bits_nonneg Y, mul_nonneg (by positivity : 0 ≤ (m : ℝ) * J * k) hδ.le]
  obtain ⟨D, _, count, w, j, eq, low⟩ := h t
  refine ⟨D, inferInstance, count.trans (two_mono ?_), fun l => basis (w l i), j,
    fun z => ?_, fun l => ⟨?_, fun ne => ?_⟩⟩
  · refine (hk' n (Nat.le_mul_of_pos_left _ hm)).trans_eq ?_
    unfold n
    push_cast
    ring
  · by_cases h : z = y <;> simp [basis, h]
    exact eq i
  · cases t with
    | inl =>
      intro z
      dsimp only [basis]
      split
      · exact (low l).1 i
      · exact Small.zero
    | inr σ =>
      simp [Fits, basis, apply_ite norm, apply_ite σ.embedding, ite_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((low l).1.entry i) _
  · have nz : (Raw.of (L.pow n) (w l)).obj ≠ 0 := by
      intro ez
      have e : w l = 0 := Raw.obj_zero.mp ez
      exact ne (Raw.obj_zero.mpr (by ext; simp [basis, e]))
    have pure : M.Pure (basis (w l i)) := by
      simpa [basis, ite_mul] using
        (Layout.pure_eq (K := K) M.local_id (M.local_const _ y)).mul (M.pure_const (w l i))
    intro p
    have restriction := Obj.Res.pure (r := Raw.of M (basis (w l i))) nz pure
    have est := (add_le_add_left ((P.price p).res restriction) _).trans ((low l).2 nz p)
    simpa only [n, Nat.cast_mul, mul_assoc, mul_left_comm (↑J : ℝ) (↑k : ℝ)] using est

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
