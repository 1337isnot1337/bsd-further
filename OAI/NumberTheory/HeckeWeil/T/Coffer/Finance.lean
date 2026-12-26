/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Coffer.Boiler
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu

/-!
# Finance a transaction

It suffices to finance a covering menu by price comparison after arbitrary site maps.
We absorb powers, spectators and restrictions into this test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Pointwise Classical
open Filter

variable {K S : Type} [Field K] [NumberField K] [Ports K]

/--
Finance a lower target via an upper budget at arbitrarily
negative mass, via an extended menu.
-/
def Facility (lo hi : Price K S → ℝ) : Prop :=
  ∀ a : ℝ, ∃ (J : ℕ) (_ : 0 < J),
    ∃ (T : Type) (_ : Finite T) (i : S → T) (_ : Function.Injective i),
      ∃ (P : Policy K T (Price K S)) (_ : ∀ p, (P.price p).pull i = p), ∃ U : Menu K T,
        Fund P U (J * a) (fun p => J * hi p) ∧ ∀ q : Price K T, J * lo (q.pull i) ≤ q.pay U

/-- Finance one menu within another's price budget. -/
def Finance (D Y : Menu K S) : Prop := Facility (fun p => p.pay D) (fun p => p.pay Y)

universe u

/-- Crude finance of a menu, with no discount. -/
theorem crude (d : Menu K S)
    : ∃ a, ∀ {T} {I : Type u} (P : Policy K T I) (i : S → T),
      Fund P (Menu.map i d) a (fun p => ((P.price p).pull i).pay d) := by
  choose mass h using fun x : d => Bond.crude.{u} x.val
  obtain ⟨y, hy⟩ := Finite.exists_max mass
  refine ⟨mass y, fun P i => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (h ⟨x, hx⟩ P i).mono (hy _) (fun p => ((P.price p).pull i).le_pay hx)

namespace Finance

variable {D Y : Menu K S}

lemma pow (h : Finance D Y) {n : ℕ} (hn : 0 < n) :
    Finance (D ^ n) (Y ^ n) := by
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a / n)
  refine ⟨J, hj, T, ft, i, hi, P, ext, U ^ n, (fund.pow n).mono ?_ ?_, fun q => ?_⟩
  · rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  · intro p
    dsimp only
    rw [mul_left_comm, p.pay_pow]
  · dsimp only
    rw [Price.pay_pow, q.pay_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (low q) (Nat.cast_nonneg _)

lemma credit (s : Menu K S)
    (h : Facility (fun p => p.pay D - p.pay s) (fun p => p.pay Y - p.pay s)) :
    Finance D Y := by
  obtain ⟨b, crude⟩ := crude.{1} s
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a - b)
  refine ⟨J, hj, T, ft, i, hi, P, ext, (Menu.map i s) ^ J * U,
    (((crude P i).pow J).mul fund).mono (by linarith only) ?_, fun q => ?_⟩
  · intro p
    rw [ext]
    linarith only
  · rw [q.pay_mul, q.pay_pow, ← q.pay_pull]
    linarith only [low q]

lemma spectator (h : Finance D Y) (s : Menu K S) :
    Finance (s * D) (s * Y) := by
  apply credit s
  simpa only [Finance, Price.pay_mul, add_sub_cancel_left] using h

variable [Laws]

lemma buy [Finite S] [Nonempty S] (h : Finance D Y)
    {x z : Obj K S} (hx : x ∈ D) (rel : x.Res z) :
    AsymptoticSpan z Y := by
  obtain ⟨r, rfl⟩ := z.exists_rep
  apply TensorPrice.splice _ _ Y.live
  intro c hc ε he
  let a := -(ε / 2 + c + 2 * bits r.X)
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨j, hj, T, ft, f, hf, P, ext, U, fund, low⟩ := h (a - ε / 4)
  have : Nonempty T := Nonempty.map f inferInstance
  obtain ⟨y, hy, yn⟩ := U.live
  -- Increase the common length so that the coordinate vectors are available.
  obtain ⟨k, hk, complete⟩ := Bond.complete hj hd yn (fund y hy)
  let J := j * k
  have pos : 0 < J := Nat.mul_pos hj hk
  have buy : AsymptoticSpan ((Obj.map f r.obj) ^ J) (U ^ k) := by
    refine buy_of_prices _ _ (Menu.finite_pow U.finite k) (U.live.pow k) (fun q => ?_)
    obtain ⟨w, hw, _, eq⟩ := q.pay_achieve U
    refine ⟨w ^ k, Set.pow_mem_pow hw, ?_⟩
    rw [show J = j * k from rfl, pow_mul, q.pow, q.pow, q.pow, ← q.pull_apply]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine le_trans ?_ ((low q).trans eq.le)
    exact mul_le_mul_of_nonneg_left (((q.pull f).res rel).trans
      ((q.pull f).le_pay hx)) (Nat.cast_nonneg _)
  obtain ⟨A, fa, hb, tickets⟩ := Fund.pad pos (by
    simp only [J, Nat.mul_comm j, Nat.cast_mul, mul_assoc]
    exact fund.pow k) buy complete hd hc (half_pos he)
  have room : a + ε / 2 + c + 2 * bits r.X ≤ 0 := by unfold a; linarith only
  obtain ⟨B, fb, cheap, upgrade⟩ := redeem fa (r.map f) hc he room hb
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  refine ⟨J, pos, B.pre f, Alpha.finite_pre fb hg, fun m y hy _ => ?_, ?_⟩
  · refine buy_of_prices _ _ (Menu.finite_pow Y.finite m) (Y.live.pow m) (fun i => ?_)
    obtain ⟨z, hz, _, eq⟩ := i.pay_achieve Y
    have hi : i y ≤ m * i.pay Y :=
      (congrArg (fun q : Price K S => q y) (ext i)).symm.trans_le (cheap m (Obj.map f y) hy i)
    exact ⟨z ^ m, Set.pow_mem_pow hz, hi.trans_eq (by rw [i.pow, eq])⟩
  · have tend : Tendsto (J * ·) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n pos) tendsto_id
    filter_upwards [tickets, tend.eventually upgrade] with n t u
    apply DualBound.word_unmap hg
    rw [map_pow]
    exact u t

lemma tx (h : ∀ {T} [Finite T] [Nonempty T] (f : S → T),
    Finance (Menu.map f D) (Menu.map f Y)) :
    AsymptoticOrder (D : Set (Obj K S)) Y := by
  intro T ft nt f m x hx s z rel
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [pow_zero] at hx ⊢
    exact AsymptoticSpan.res ⟨_, Set.mul_mem_mul (Set.mem_singleton _) hx, rel⟩
  by_cases hz : z = 0
  · rw [hz]
    exact AsymptoticSpan.zero _
  have hs := left_ne_zero_of_mul (rel.ne hz)
  exact (((h f).pow pos).spectator (Menu.single s hs)).buy
    (Menu.mul_mem (Menu.mem_single hs |>.mpr rfl) hx) rel

end Finance

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
