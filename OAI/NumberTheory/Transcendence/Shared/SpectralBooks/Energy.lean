/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Extraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Logarithmic dimensions from interleaving finite states -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
namespace Fermion

open Finset Filter Real
open scoped Topology

private theorem card_sq_le (s : State) : s.card ^ 2 ≤ weight s := by
  induction s using Finset.induction_on_max with
  | empty => simp [weight]
  | @insert i s hi ih =>
    have hs : s ⊆ range i := fun j hj => mem_range.mpr (hi j hj)
    have hc : s.card ≤ i := (card_le_card hs).trans_eq (card_range _)
    have hn : i ∉ s := fun h => (hi i h).false
    unfold weight at *
    rw [card_insert_of_notMem hn, sum_insert hn]
    nlinarith

private abbrev box (n : ℕ) := states (n ^ 2 : ℕ)

/--
Put the modes of the j-th state in residue class j modulo k. Each
occupied mode costs at most k times its former weight plus k.
-/
private theorem interleave (n k : ℕ) : (box n).card ^ k ≤ (box (k * (n + 1))).card := by
  let enc (p : (i : Fin k) × ℕ) := k * p.2 + p.1.val
  have inj : Function.Injective enc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    change k * x + i.val = k * y + j.val at h
    have rij : i = j :=
      Fin.ext (by
        simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using
          congrArg (· % k) h)
    subst j
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (Nat.add_right_cancel h)
    subst y
    rfl
  let data (s : Fin k → ↥(box n)) := univ.sigma (fun i => (s i).val)
  let pack (s : Fin k → ↥(box n)) := (data s).image enc
  have valid (s : Fin k → ↥(box n)) : pack s ∈ box (k * (n + 1)) := by
    rw [box, mem_states, Int.ofNat_le]
    unfold weight pack data
    rw [sum_image inj.injOn, sum_sigma]
    calc
      _ ≤ ∑ _ : Fin k, k * (n ^ 2 + n) := by
        refine sum_le_sum fun i _ => ?_
        have hw : weight (s i).val ≤ n ^ 2 := by exact_mod_cast mem_states.mp (s i).property
        have hcard : (s i).val.card ≤ n := by nlinarith [card_sq_le (s i).val]
        refine le_trans ?_ (Nat.mul_le_mul_left k (Nat.add_le_add hw hcard))
        have hcnt : (s i).val.card = ∑ _ ∈ (s i).val, (1 : ℕ) := by simp
        rw [weight, hcnt]
        rw [← sum_add_distrib, mul_sum]
        exact sum_le_sum fun x _ => by dsimp [enc]; nlinarith [i.isLt]
      _ ≤ _ := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; nlinarith
  have hpack : Function.Injective pack := by
    intro s t h
    have he : data s = data t := image_injective inj h
    funext i
    apply Subtype.ext
    ext x
    have := congrArg (fun u => Sigma.mk i x ∈ u) he
    simpa [data] using this
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective
      (fun s => (⟨pack s, valid s⟩ : ↥(box (k * (n + 1)))))
      (fun _ _ h => hpack (congrArg Subtype.val h))

private def growth (x : ℝ) := log ((states ⌊x ^ 2⌋).card)

private theorem growth_nat (n : ℕ) : growth n = log ((box n).card) := by
  rw [growth, box, ← Nat.cast_pow, Int.floor_natCast]

private theorem states_pos (x : ℝ) : 0 < (states ⌊x ^ 2⌋).card :=
  card_pos.mpr ⟨∅, mem_states.mpr (by simpa [weight] using Int.floor_nonneg.mpr (sq_nonneg x))⟩

private theorem growth_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : growth x ≤ growth y := by
  apply log_le_log (by exact_mod_cast states_pos x)
  exact_mod_cast card_le_card fun s hs =>
    mem_states.mpr ((mem_states.mp hs).trans (Int.floor_mono (by gcongr)))

/-- Bound the finite generating function by the exponential of a geometric sum. -/
private theorem growth_bound (n : ℕ) : growth n / (n + 1) ≤ 3 := by
  let a : ℝ := (n + 1 : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  let q := exp (-a)
  have hq : 0 < q := exp_pos _
  have hq1 : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hgeom : (1 - q)⁻¹ ≤ (n : ℝ) + 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - q)]
    unfold q
    rw [exp_neg]
    have h : (n : ℝ) + 2 ≤ (n + 1 : ℝ) * exp a := by
      have hh := mul_le_mul_of_nonneg_left (add_one_le_exp a) (show 0 ≤ (n : ℝ) + 1 by positivity)
      rw [mul_add, show ((n : ℝ) + 1) * a = 1 by unfold a; field_simp] at hh
      linarith
    field_simp
    linarith
  have hsub : box n ⊆ (range (n ^ 2)).powerset := by
    unfold box states
    rw [Int.toNat_natCast]
    exact filter_subset _ _
  have lower (s : State) (hs : s ∈ box n) : exp (-(n : ℝ)) ≤ ∏ i ∈ s, q ^ i := by
    have hw : weight s ≤ n ^ 2 := by exact_mod_cast mem_states.mp hs
    have hs' : ∑ i ∈ s, (i : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [← Nat.cast_sum, ← Nat.cast_pow, Nat.cast_le]
      exact le_trans (sum_le_sum (fun i _ => by omega : ∀ i ∈ s, i ≤ 2 * i + 1)) hw
    simp_rw [q, ← exp_nat_mul, ← Real.exp_sum, ← sum_mul]
    apply exp_le_exp.mpr
    unfold a
    field_simp
    nlinarith
  have bound : ((box n).card : ℝ) * exp (-(n : ℝ)) ≤ exp ((n : ℝ) + 2) :=
    calc
      _ = ∑ _ ∈ box n, exp (-(n : ℝ)) := by simp
      _ ≤ ∑ s ∈ box n, ∏ i ∈ s, q^i := sum_le_sum lower
      _ ≤ ∑ s ∈ (range (n ^ 2)).powerset, ∏ i ∈ s, q^i :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ i ∈ range (n ^ 2), (1 + q^i) := (prod_one_add _).symm
      _ ≤ _ := by
        rw [← log_le_iff_le_exp (by positivity), log_prod (fun _ _ => by positivity)]
        refine le_trans (sum_le_sum (g := fun i => q ^ i) (fun i _ => ?_)) ?_
        · linarith [log_le_sub_one_of_pos (show 0 < 1 + q ^ i by positivity)]
        · rw [← tsum_geometric_of_lt_one hq.le hq1] at hgeom
          exact le_trans
            ((summable_geometric_of_lt_one hq.le hq1).sum_le_tsum _ (fun i _ => by positivity))
            hgeom
  have hc : 0 < ((box n).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (box n).Nonempty from ⟨∅, by simp [box, weight]⟩)
  rw [← log_le_iff_le_exp (by positivity), log_mul hc.ne' (exp_pos _).ne', log_exp] at bound
  rw [growth_nat, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private abbrev rates := Set.range fun n : ℕ => growth n / (n + 1)
private def rate := sSup rates

private theorem rate_le (n : ℕ) : growth n / (n + 1) ≤ rate :=
  le_csSup ⟨3, by rintro _ ⟨m, rfl⟩; exact growth_bound m⟩ ⟨n, rfl⟩

private theorem rate_pos : 0 < rate := by
  refine lt_of_lt_of_le ?_ (rate_le 1)
  rw [growth_nat, show (box 1).card = 2 by decide]
  exact div_pos (log_pos (by norm_num)) (by positivity)

private theorem interleave_log (n k : ℕ) : k * growth n ≤ growth ((k * (n + 1) : ℕ) : ℝ) := by
  have hc : 0 < (box n).card := card_pos.mpr ⟨∅, by simp [box, weight]⟩
  rw [growth_nat, growth_nat, ← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast interleave n k)

/--
Packing k independent states costs at most one extra unit of radius per state.
Thus the supremum of the discounted rates is also the limiting rate.
-/
private theorem tendsto_growth : Tendsto (fun x : ℝ => growth x / x) atTop (𝓝 rate) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hb
    let a : ℝ := (n + 1 : ℝ)⁻¹
    have ha : 0 ≤ a := by unfold a; positivity
    have ht := (tendsto_nat_floor_mul_div_atTop ha).mul_const (growth n)
    have hb' : b < a * growth n := by simpa [a, div_eq_mul_inv, mul_comm] using hn
    filter_upwards [ht.eventually_const_lt hb', eventually_gt_atTop 0] with x hx hx'
    let k := ⌊a * x⌋₊
    have hk : ((k * (n + 1) : ℕ) : ℝ) ≤ x := by
      push_cast
      rw [← le_div_iff₀ (by positivity : (0 : ℝ) < n + 1), div_eq_inv_mul]
      exact Nat.floor_le (mul_nonneg ha hx'.le)
    refine lt_of_lt_of_le hx ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((interleave_log n k).trans (growth_mono (by positivity) hk))
      hx'.le
  · intro b hb
    have ht : Tendsto (fun x : ℝ => rate + 2 * rate / x) atTop (𝓝 rate) := by
      simpa using
        (tendsto_const_nhds (x := rate)).add
          ((tendsto_const_nhds (x := 2 * rate)).div_atTop (tendsto_id (α := ℝ)))
    filter_upwards [ht.eventually_lt_const hb, eventually_gt_atTop 0] with x hx hx'
    have h := (div_le_iff₀ (by positivity)).mp (rate_le ⌈x⌉₊)
    refine lt_of_le_of_lt ((div_le_iff₀ hx').mpr ?_) hx
    refine (growth_mono hx'.le (Nat.le_ceil x)).trans (h.trans ?_)
    rw [add_mul, div_mul_cancel₀ _ hx'.ne']
    nlinarith [Nat.ceil_lt_add_one hx'.le, rate_pos]

private theorem squares : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

/-- A linear factor in a quadratically growing cutoff contributes zero to the rate. -/
private theorem tag_rate
    {H : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c) (hH : Tendsto (fun n : ℕ ↦ (H n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 c))
    : Tendsto (fun n : ℕ ↦ log ((H n + 1 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ ↦ log (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have h := (hH.add (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) squares)).log (by positivity)
  have g := (h.div_atTop tendsto_natCast_atTop_atTop).add (hl.const_mul 2)
  simp only [mul_zero, add_zero] at g
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← add_div, log_div (by positivity) (by positivity), log_pow]
  push_cast
  ring

/--
A positive quadratic energy rate determines the normalized logarithmic
state count.
-/
private theorem state_rate
    {B : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (hB : Tendsto (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (w / rate ^ 2)))
    : Tendsto (fun n : ℕ ↦ log ((states (B n)).card) / n) atTop (𝓝 (√w)) := by
  have hc := rate_pos
  let X (n : ℕ) : ℝ := (B n : ℝ)
  have hp : 0 < w / rate ^ 2 := by positivity
  have hX : Tendsto X atTop atTop := by
    refine (hB.pos_mul_atTop hp squares).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hs : Tendsto (fun n : ℕ ↦ √(X n) / n) atTop (𝓝 (√w / rate)) := by
    simpa only [Real.sqrt_div (show 0 ≤ w from hw.le), Real.sqrt_sq hc.le,
        Real.sqrt_div' _ (sq_nonneg (_ : ℝ)), Real.sqrt_sq (Nat.cast_nonneg _)]
      using hB.sqrt
  have ha := (tendsto_growth.comp (Real.tendsto_sqrt_atTop.comp hX)).mul hs
  change Tendsto _ _ (𝓝 (rate * (√w / rate))) at ha
  rw [show rate * (√w / rate) = √w by rw [mul_comm, div_mul_cancel₀ _ hc.ne']] at ha
  refine ha.congr' ?_
  filter_upwards [hX.eventually_gt_atTop 0] with n hn
  change growth (√(X n)) / √(X n) * (√(X n) / n) = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ (sqrt_pos.mpr hn).ne', growth, sq_sqrt hn.le]
  simp [X]

open Compound (Input Output)

/-- Fixing the number of particles costs at most a factor B+1 on each wire.
The two copies of the input double the rate. -/
private theorem input_rate {B : ℕ → ℕ} {x : ℝ} (hx : 0 < x)
    (hB : Tendsto (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 ((x / 2) ^ 2 / rate ^ 2))) :
    Tendsto (fun n : ℕ ↦ log (Fintype.card (Input (B n))) / n) atTop (𝓝 x) := by
  have hc := rate_pos
  have h := state_rate (by positivity) hB
  have htag := tag_rate (by positivity) hB
  have lo := h.sub htag
  rw [sub_zero] at lo
  have mid : Tendsto (fun n : ℕ ↦ log (Fintype.card (Label (B n))) / n) atTop (𝓝 (x / 2)) := by
    rw [← sqrt_sq (show 0 ≤ x / 2 by positivity)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo h ?_ ?_
    · intro n
      have hp : (0 : ℝ) < (states (B n)).card := by
        exact_mod_cast card_pos.mpr ⟨_, empty_mem_states_nat _⟩
      have le : ((states (B n)).card : ℝ) ≤
          ((B n + 1 : ℕ) : ℝ) * Fintype.card (Label (B n)) := by exact_mod_cast card_label (B n)
      dsimp only
      rw [← sub_div, ← log_div hp.ne' (by positivity)]
      exact div_le_div_of_nonneg_right
        (log_le_log (by positivity) ((div_le_iff₀' (by positivity)).mpr le)) (by positivity)
    · intro n
      have hp : 0 < Fintype.card (Label (B n)) := Nat.pos_of_ne_zero fun ht => by
        have hle := card_label (B n)
        rw [ht, mul_zero] at hle
        exact (card_pos.mpr ⟨_, empty_mem_states_nat _⟩).not_ge hle
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply log_le_log (by positivity)
      rw [Fintype.card_coe, Nat.cast_le]
      exact card_filter_le _ _
  convert mid.add mid using 1
  · funext n
    rw [Fintype.card_prod, ← pow_two, Nat.cast_pow, log_pow]
    push_cast
    ring
  · congr 1
    ring

private theorem output_rate {B : ℕ → ℕ} {x : ℝ} (hx : 0 < x)
    (hB : Tendsto (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (x / rate ^ 2))) :
    Tendsto (fun n : ℕ ↦ log (Fintype.card (Output (B n))) / n) atTop (𝓝 (√x)) := by
  have hc := rate_pos
  have h := (state_rate hx hB).add (tag_rate (by positivity) hB)
  rw [add_zero] at h
  refine h.congr fun n => ?_
  have hp := card_pos.mpr ⟨_, empty_mem_states_nat (B n)⟩
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul,
    log_mul (by positivity) (by positivity), add_div]

theorem exists_scaled_dimensions
    (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u) (hlo : -(t ^ 2 + u ^ 2) < δ) (hhi : δ < t ^ 2 + u ^ 2)
    : ∃ H E T W : ℕ → ℕ,
      (∀ᶠ n in atTop, T n + W n = 8 * (H n + E n)) ∧
      Tendsto (fun n : ℕ ↦ log (Fintype.card (Input (H n))) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ ↦ log (Fintype.card (Input (E n))) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ ↦ log (Fintype.card (Output (T n))) / n) atTop (𝓝 (√(t ^ 2 + u ^ 2 + δ))) ∧
      Tendsto (fun n : ℕ ↦ log (Fintype.card (Output (W n))) / n)
        atTop (𝓝 (√(t ^ 2 + u ^ 2 - δ))) := by
  let a (x : ℝ) (n : ℕ) := ⌊(x / rate ^ 2) * (n : ℝ) ^ 2⌋₊
  have ha (x : ℝ) (hx : 0 ≤ x)
      : Tendsto (fun n : ℕ ↦ (a x n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (x / rate ^ 2)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ x / rate ^ 2)).comp squares
  let H := a ((t / 2) ^ 2)
  let E := a ((u / 2) ^ 2)
  let T := a (t ^ 2 + u ^ 2 + δ)
  let W n := 8 * (H n + E n) - T n
  have hH := ha ((t / 2) ^ 2) (sq_nonneg _)
  have hE := ha ((u / 2) ^ 2) (sq_nonneg _)
  have hT := ha (t ^ 2 + u ^ 2 + δ) (by linarith)
  have hW : Tendsto (fun n : ℕ ↦ (8 * ((H n : ℝ) + E n) - T n) / (n : ℝ) ^ 2) atTop
      (𝓝 ((t ^ 2 + u ^ 2 - δ) / rate ^ 2)) := by
    convert ((hH.add hE).const_mul 8).sub hT using 1
    · funext n
      dsimp [H, E, T]
      ring
    · congr 1
      ring
  have pos : ∀ᶠ n in atTop, T n ≤ 8 * (H n + E n) := by
    have := rate_pos
    filter_upwards [hW.eventually_const_lt (div_pos (by linarith) (by positivity))] with n hn
    have h : (T n : ℝ) ≤ 8 * ((H n : ℝ) + E n) := by
      by_contra! h
      exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sq_nonneg _))
    exact_mod_cast h
  refine ⟨H, E, T, W, pos.mono (fun n hn => Nat.add_sub_of_le hn), input_rate ht hH,
    input_rate hu hE, output_rate (by linarith) hT, output_rate (by linarith) ?_⟩
  refine hW.congr' ?_
  filter_upwards [pos] with n hn
  simp [W, Nat.cast_sub hn]

end Fermion
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
