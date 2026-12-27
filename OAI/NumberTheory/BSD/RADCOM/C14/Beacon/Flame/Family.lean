/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Sort
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Scaled
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Register

/-!
# Folding equivariance and padding
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet NFlag Beacon

variable {W : Coh} [W.Metric] {σ : Type}
  {A B : W.C.Ob} {f : W.C.Back.Arr}
  {x : σ → Fl W} {y : Fl W}

namespace Beacon

variable [BackAPI]

theorem Family.iso (hx : Family W A x) (hb : W.Register B)
    (hf : f :ₒ A.back ⟶ B.back) (i : f.Iso) :
    Family W B (fun v => (W.Harr f).act (x v)) :=
  ⟨hb, fun v => (hx.test v).act hf i hb.neutral⟩

theorem Good.iso (hx : Good W A x) (hb : W.Register B)
    (hf : f :ₒ A.back ⟶ B.back) (i : f.Iso) :
    Good W B (fun v => (W.Harr f).act (x v)) := by
  have p := (W.iso_Harr i).push
  have h v : (x v).host = (W.Harr f).src :=
    (hx.test v).host.trans (by wt)
  exact ⟨hx.toFamily.iso hb hf i, fun v => p.inCap (h v) (hx.small v),
    fun v => (p.mean (h v)).trans (hx.mean v)⟩

omit [W.Metric] in
theorem posH (ha : W.Register A) : 0 < (W.H A).rk := by simpa using ha.pos

theorem posFlag (ha : W.Register A) (h : y.host = W.H A) : 0 < y.host.rk :=
  h.symm ▸ posH ha

variable {P : Fold W σ}

theorem Fold.Valid.ll (h : P.Valid)
    (hx : Family W A x) (hb : W.Register B) :
    P (B*A) (fun v => (x v).ll (W.H B)) = (P A x).ll (W.H B) := by
  simp_rw [ll_eq]
  exact h.mul hb (hb.neutral.test_anchor 0) hx

variable [W.Strict] [W.TensorCompat]

theorem Family.mul (hx : Family W A x) (hb : W.Register B)
    (hy : W.TestF B y) : Family W (B*A) (fun v => y * x v) :=
  ⟨hb.mul hx.reg, fun v => hy.mul (hx.test v)⟩

theorem Family.ll (hx : Family W A x) (hb : W.Register B) :
    Family W (B*A) (fun v => (x v).ll (W.H B)) :=
  ⟨hb.mul hx.reg, fun v => (hx.test v).ll hb.neutral⟩

theorem Good.ll (hx : Good W A x) (hb : W.Register B) :
    Good W (B*A) (fun v => (x v).ll (W.H B)) := by
  have p := push_ll_one (posH hb) (W.H A)
  exact ⟨hx.toFamily.ll hb, fun v => p.inCap (hx.test v).host (hx.small v),
    fun v => (p.mean (hx.test v).host).trans (hx.mean v)⟩

theorem Family.rr (hx : Family W A x) (hb : W.Register B) :
    Family W (A*B) (fun v => (x v).rr (W.H B)) :=
  ⟨hx.reg.mul hb, fun v => (hx.test v).rr hb.neutral⟩

theorem Fold.Valid.rr (h : P.Valid)
    (hx : Family W A x) (hb : W.Register B) :
    P (A*B) (fun v => (x v).rr (W.H B)) = (P A x).rr (W.H B) := by
  have eq {z : Fl W} (hz : z.host = W.H A) :
      (W.Harr (B.back.swap A.back)).act (z.ll (W.H B)) = z.rr (W.H B) := by
    rw [W.Harr_swap, ll_eq, act_swap (host_anchor ..) hz, rr_eq]
  have e := h.iso (f := B.back.swap A.back) (hx.ll hb) (hx.reg.mul hb) (by wt) (by wt)
  rw [h.ll hx hb, eq (h.host hx)] at e
  simp_rw [fun v => eq (hx.test v).host] at e
  exact e

/-- Compare the folded output after adding a common test and shifting. -/
theorem Fold.Valid.disp_mul (h : P.Valid)
    (hx : Family W A x) (hb : W.Register B) (hy : W.TestF B y)
    (hf : f :ₒ (B*A).back ⟶ (B*A).back) (i : f.Iso) {τ : ℝ}
    (bound : ∀ v, (y*x v).d₁ ((W.Harr f).act (y*x v)) ≤ τ) :
    (y * P A x).d₁ ((W.Harr f).act (y * P A x)) ≤ τ := by
  have t := hx.mul hb hy
  rw [← h.mul hb hy hx, ← h.iso t t.reg hf i]
  exact h.d₁ t (t.iso t.reg hf i) bound

end Beacon

namespace Pad
open OAI.NumberTheory.HeckeWeil.Information OAI.NumberTheory.ShaFiniteness

variable {G α γ : Type} [AddCommGroup G] {q : Param}
  {S : Pad W G}
  [Coh.Book.Enc.Laws S.book] [BackAPI] [W.Strict]

theorem shift_scaled (e : S.book.Enc α) (q : Param) {r : α → γ}
    (hr : Uniform r) (f : α → G) :
    (S.shift e f).act ((e.scaled q r).rr (W.H S.sep)) =
      (e.scaled q r).rr (W.H S.sep) := by
  unfold Coh.Book.Enc.scaled
  have functor := push_rr (W.H e.box) (W.H S.sep)
  rwₒ [functor.smul, (S.iso_shift ..).push.smul, shift_read _ _ _ hr]

variable [W.TensorCompat]

/-- Stability is needed only for the folded flag. -/
@[expose] def Steady (S : Pad W G) (q : Param) (τ : ℝ) (z : Fl W) : Prop :=
  ∀ {α γ : Type} [AddCommGroup γ] (e : S.book.Enc α) {r : α → γ},
    Uniform r → ∀ f : γ → G,
      let y := e.scaled q r * z
      y.d₁ ((S.shift e (f ∘ r)).act y) ≤ τ

variable {d : ℕ}

theorem Plain.good_aimed (hx : S.Plain x)
    (e : S.book.Enc α) (z : α → Fin d → ℤ) (g : Fin d → G) :
    Good W (e.box * S.sep) (S.aimed x e z g) :=
  (hx.toGood.ll e.register).iso (f := S.move e (fun a => dot (z a) g))
    (e.register.mul hx.reg) (by wt) (by wt)

theorem Plain.fold_aimed {P : Fold W σ}
    (hx : S.Plain x) (valid : P.Valid)
    (e : S.book.Enc α) (z : α → Fin d → ℤ) (g : Fin d → G) :
    P (e.box * S.sep) (S.aimed x e z g) =
      (S.shift e (fun a => dot (z a) g)).act ((P S.sep x).ll (W.H e.box)) := by
  rw [← valid.ll hx.toFamily e.register]
  exact valid.iso (f := S.move e (fun a => dot (z a) g))
    (hx.toFamily.ll e.register) (e.register.mul hx.reg) (by wt) (by wt)

end Pad
end OAI.NumberTheory.BSD.RADCOM.C14
