/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Draw
public import OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Transfer
public import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Local
import OAI.NumberTheory.EllipticRank.Housing.MCash

/-!
## Localizing a prediction to a pair

Price the error of each label separately. For a minimal set of labels
whose combined net mass exceeds the guessing budget on some interval,
the surplus is bounded above by each of the individual net masses on
every interval. Any pair from this set can therefore be balanced.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

lemma pick_pair {L ι : Type*} [Lattice L]
    (m d : ι → Seg L → ℝ) (mp : ∀ i I, 0 ≤ m i I) (ma : ∀ i, AddMass (m i))
    (db : ∀ i, Budget (d i)) {g} (bg : Budget g) (guess : ∀ i I, m i I ≤ g I)
    {e : ℝ} (he : 0 < e) (small : e ≤ 1) (s : Finset ι) (K)
    (win : g K < ∑ i ∈ s, (m i K - d i K)) :
    ∃ i j, i ≠ j ∧ ∃ I, d i I < m i I ∧ d j I < m j I ∧
      ∃ b, 0 < b ∧ b * m i I = m j I ∧ ∀ J ≤ I, b * m i J ≤ m j J + 2 * e * m j I := by
  classical
  induction s using Finset.strongInductionOn generalizing K with
  | _ s ih =>
    by_cases smaller : ∃ t ⊂ s, ∃ J, g J < ∑ i ∈ t, (m i J - d i J)
    · obtain ⟨t,h,J,w⟩ := smaller
      exact ih t h J w
    push Not at smaller
    have many : s.Nontrivial := by
      by_contra few
      rcases s.eq_empty_or_nonempty with h|⟨i,hi⟩
      · rw [h, Finset.sum_empty] at win
        exact not_lt_of_ge (bg.nn K) win
      have h : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun j hj => by by_contra ne; exact few ⟨j,hj,i,hi,ne⟩⟩
      subst s
      rw [Finset.sum_singleton] at win
      linarith [(db i).nn K, guess i K]
    obtain ⟨i,hi,j,hj,ne⟩ := many
    let F I := (∑ k ∈ s, (m k I - d k I)) - g I
    have upper {k} (hk : k ∈ s) (I) : F I ≤ m k I - d k I := by
      unfold F
      rw [← Finset.add_sum_erase _ _ hk]
      linarith [smaller _ (Finset.erase_ssubset hk) I]
    have sub (I : Seg L) {x} (h : x ∈ I) : F I ≤ F (I.left h) + F (I.right h) := by
      unfold F
      rw [sub_add_sub_comm, ← Finset.sum_add_distrib]
      refine sub_le_sub (Finset.sum_le_sum fun k _ => ?_) (bg.split I h)
      linear_combination (db k).split I h - ma k I h
    obtain ⟨I,w,t⟩ := balance_pair (mp i) (mp j) (ma i) (ma j) sub
      (fun I => (upper hi I).trans (sub_le_self _ ((db i).nn I)))
      (fun I => (upper hj I).trans (sub_le_self _ ((db j).nn I))) ⟨K,sub_pos.mpr win⟩ he small
    exact ⟨i,j,ne,I,sub_pos.mp (w.trans_le (upper hi I)),sub_pos.mp (w.trans_le (upper hj I)),t⟩

namespace Frame
universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L} (r : Frame D)

def price (n : ℕ) (i : ι) (I : Seg r.Tan) :=
  p.P^20 * localErr (r.ν (some i)) (r.predictor n) (r.signal n i) I

lemma price_budget (n i) : Budget (r.price n i) where
  nn _ := mul_nonneg (pow_pos p.P_pos _).le (localErr_nn ..)
  split _ _ h := by
    unfold price
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((localErr_budget ..).split _ h) (pow_pos p.P_pos _).le

lemma window [Nonempty ι] :
    ∃ i j, i ≠ j ∧ ∃ (I : Seg r.Tan) (n : ℕ), r.Early n I ∧
      r.price n i I < I.d (r.ν (some i)) ∧ r.price n j I < I.d (r.ν (some j)) ∧
      ∃ b, 0 < b ∧ b * I.d (r.ν (some i)) = I.d (r.ν (some j)) ∧
        ∀ J ≤ I, b * J.d (r.ν (some i)) ≤ J.d (r.ν (some j)) + 2 * δ p * I.d (r.ν (some j)) := by
  obtain ⟨G,b,q,guess⟩ := r.guess r.aux_small
  have hn := N_pos ι
  have total n : ∑ i, r.price n i ⊤ ≤ N ι * (p.P^20 * (1/p.P^30)) := by
    simp only [price, localErr_top, ← Finset.mul_sum, ← N_mul_avg]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (r.prediction n)
      (pow_pos p.P_pos _).le) hn.le
  -- The fresh index depends on the interval. Take simultaneous limits of
  -- the prices first, then recover strict savings at one fresh index.
  have lim i I : ∃ c, Tendsto (fun n => r.price n i I) (Ultrafilter.of (atTop : Filter ℕ))
      (𝓝 c) :=
    converges_bounded (.of_forall fun n => ⟨(r.price_budget n i).nn I,
      ((r.price_budget n i).mono le_top).trans ((Finset.single_le_sum
        (fun j _ => (r.price_budget n j).nn ⊤) (Finset.mem_univ i)).trans (total n))⟩)
  choose d tend using lim
  have db i : Budget (d i) := by
    refine ⟨fun I => ge_of_tendsto' (tend i I) (fun n => (r.price_budget n i).nn _), ?_⟩
    intro I x h
    exact le_of_tendsto_of_tendsto' ((tend i _).add (tend i _)) (tend i I)
      fun n => (r.price_budget n i).split I h
  let m (i : ι) (I : Seg r.Tan) := I.d (r.ν (some i))
  have bg : Budget (fun I => N ι * G I) := by
    refine ⟨fun I => mul_nonneg hn.le (b.nn I), fun I x h => ?_⟩
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (b.split I h) hn.le
  have win : N ι * G ⊤ < ∑ i, (m i ⊤ - d i ⊤) := by
    rw [Finset.sum_sub_distrib, lt_sub_iff_add_lt]
    have h : ∑ i, m i ⊤ = N ι := by
      unfold m
      rw [← N_mul_avg, r.d_avg]
      simp [Seg.d, Seg.top_fst, Seg.top_snd]
    rw [h]
    apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left q hn.le)
      (le_of_tendsto' (tendsto_finsetSum _ fun i _ => tend i ⊤) total))
    rw [← mul_add]
    apply mul_lt_of_lt_one_right hn
    mcash only [thermal_size p] unfold [δ]
  obtain ⟨i,j,ne,I,hi,hj,t⟩ := pick_pair m d
    (fun i I => I.d_nonneg (r.ν _).mono) (fun _ I _ h => I.d_split h _)
    db bg (fun i I => (div_le_iff₀' hn).mp (guess I i))
    (δ_pos p) ((δ_le_quarter p).trans (by norm_num)) _ _ win
  obtain ⟨n,fi,fj,h⟩ := (((tend i I).eventually (gt_mem_nhds hi)).and
    (((tend j I).eventually (gt_mem_nhds hj)).and
      ((r.eventually_early I).filter_mono (Ultrafilter.of_le atTop)))).exists
  exact ⟨i,j,ne,I,n,h,fi,fj,t⟩

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
