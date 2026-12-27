/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Drift
public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Ticket

/-!
# From shelf collision to low-price translations

Charge each detector ray with the same ticket. Iterating the kick
multiplies the price of drift by at most the absolute coefficient.
Only cyclic wrap of the packet digits requires a correction.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Gadget

open OAI.NumberTheory.ShaFiniteness Sheet NFlag OAI.NumberTheory.HeckeWeil.Information
open scoped Real

variable {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] [BackAPI]
    {p : Param} {G α β γ : Type} [AddCommGroup G]
    {g : Gadget W p G} [Coh.Book.Enc.Laws g.book]
    {τ : ℝ} (hτ : 1 / p.L ≤ τ) (h : g.Good τ)

include hτ h

theorem stamp (s : g.Stable β τ)
    (b : g.book.Enc α) (c : g.book.Enc γ) {t : α → β} (ht : Uniform t) :
    ∃ m, g.Mark b m ∧ g.Mark (b.prod c) (m.rr (W.H c.box)) ∧
      ∀ t' : α × γ → β, Uniform t' →
        ((b.prod c).read t').d₂ ((b.prod c).read (fun z => t z.1)) ≤ 1 / p.L ^ 4 →
        ∀ f : β → G, g.motion (b.prod c) (m.rr (W.H c.box)) (f ∘ t') ≤ 1.5 * τ := by
  have := (b.prod c).finite
  have := (b.prod c).nonempty
  have u : Uniform (fun z : α × γ => t z.1) := ht.comp (uniform_fst _ _)
  -- `2 / L ^ 4 ≤ 1 / L ^ 3`, as `2 ≤ L`.
  have two : 1 / p.L ^ 4 + 1 / p.L ^ 4 ≤ 1 / p.L ^ 3 := by
    have h : 2 / p.L ^ 4 ≤ 1 / p.L ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos p.L_pos _) (pow_pos p.L_pos _)]
      calc 2 * p.L ^ 3 ≤ p.L * p.L ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith [p.L_large]) (pow_nonneg p.L_pos.le _)
        _ = 1 * p.L ^ 4 := by ring
    linear_combination h
  obtain ⟨l, hl⟩ := exists_rnd (read_rk ..) ((b.prod c).mean_read u)
    (ε := 1 / p.L ^ 4) (one_div_pos.mpr (pow_pos p.L_pos 4))
  refine ⟨_, (h.mark b ht l).smul (p.L/2), ?_⟩
  have r : 0 < (W.H c.box).rk := by rw [W.rk_H]; exact c.register.pos
  have k := push_rr_one (W.H b.box) r
  rwₒ [k.smul, k.rnd, ← b.read_fst c ht]
  refine ⟨(h.mark _ u l).smul _, fun t' ht' hd f => ?_⟩
  refine h.motion_le hτ s _ ht' f (by wt)
    ((d₂_triangle (y := (b.prod c).read (fun z => t z.1)) (by wt) (by wt)).trans
      ((add_le_add hd hl.le).trans two))

variable [Fintype G] {B : ℕ} [NeZero B] (c : g.book.Enc (ZMod B))

theorem marker {e : Dir p} (he : IsEdge e)
    (hb : B ≤ p.Pn) {k : ℤ} (hk : |k| ≤ p.Pn) :
    ∃ m, g.Mark g.pkt m ∧
      g.Mark (g.word c) (m.rr (W.H c.box)) ∧
      ∀ r, g.motion (g.word c) (m.rr (W.H c.box))
        (fun w => p.dotX w.1.1 r + (dirty e r k w + -w.1.2)) ≤ 4.5 * τ := by
  let y : p.Pkt G → G := Prod.snd
  obtain ⟨m,hx,mx,bx⟩ := stamp hτ h h.digits g.pkt c (uniform_fst _ _)
  obtain ⟨n,hy,my,by'⟩ := stamp hτ h h.stable g.pkt c (uniform_snd _ _)
  refine ⟨_,hx.add hy,?_⟩
  rwₒ [(push_rr (W.H g.pkt.box) _).add]
  refine ⟨mx.add my, fun r => ?_⟩
  have v := uniform_fst (p.Pkt G) (ZMod B)
  have vx := (uniform_fst p.Digits G).comp v
  have vy := (uniform_snd p.Digits G).comp v
  have bd : ((g.word c).read (dirty e r k)).d₂
      ((g.word c).read (fun z => y z.1)) ≤ 1 / p.L ^ 4 := by
    refine (rare_read (g := g) _ (uniform_dirty e r k) vy
      (by rw [h.logCard]; linarith [p.L_pos]) (dirty_rare he r hb hk)).trans ?_
    exact one_div_le_one_div_of_le (pow_pos p.L_pos _)
      ((pow_le_pow_left₀ p.L_pos.le (L_le_P p) 4).trans
        (pow_le_pow_right₀ p.one_lt_P.le (by norm_num)))
  have hL4 : 0 ≤ 1 / p.L ^ 4 := (one_div_pos.mpr (pow_pos p.L_pos _)).le
  have a := bx _ vx (by rw [d₂_self]; exact hL4) (fun x => p.dotX x r)
  have b := by' _ (uniform_dirty e r k) bd id
  have neg := by' _ vy (by rw [d₂_self]; exact hL4) (fun y => -y)
  refine (mx.split my _ _).trans ?_
  exact (add_le_add a ((motion_add _ _ my.test.host _ _).trans
    (add_le_add b neg))).trans_eq (by ring)

theorem payout [Coh.BackLocal] {Z : Sector W (p.Labels G)} {v : W.Place}
    {A : W.C.Ob} {err : ℝ} {f : W.G.Back.NFlag} (ok : (g.lodge Z).OK v p.T err A f)
    {i j : Index p} (hne : i ≠ j)
    (close : ((g.torch c).spark A i f).d₁ ((g.torch c).spark A j f) ≤ 1 / p.P ^ 2)
    (hb : B ≤ p.Pn) (k : ℤ) (hk : |k| ≤ p.Pn) :
    Z.price v p.T (c.box * g.sep)
      (fun r => g.out c (fun a => (a.val : ℤ) • (k • p.dotE (bits i - bits j) r))) ≤
    10 * W.fee p.T g.sep g.X + 100 * τ + err := by
  obtain ⟨m,t,mark,motion⟩ := marker hτ h c (bits_edge hne) hb hk
  have u : g.Ticket Z v err A g.pkt (fun r w => p.dotPkt w r) f :=
    ⟨ok.register, ok.cheap⟩
  let e := bits i - bits j
  let x := f.rr (W.H c.box)
  have d : (((W.H A).id * W.Harr ((g.word c).arrow (g.word c) (kick G (k • e)))).act x).d₁
      x ≤ τ := by
    refine (Drift.drift_mul (A := A) (c := g.word c) (x := x) (by unfold x; wt)
      (bits i) (bits j) k).trans ?_
    have hk' : (|k| : ℤ) ≤ p.P := by rw [← p.Pn_real]; exact_mod_cast hk
    refine (mul_le_mul_of_nonneg_left close (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right hk' (by positivity)).trans ?_
    rw [show p.P * (1 / p.P ^ 2) = 1 / p.P by field_simp [p.P_pos.ne']]
    exact (one_div_le_one_div_of_le p.L_pos (L_le_P p)).trans hτ
  have ticket := (u.extend c).pull (kick G (k • e))
  refine (Ticket.redeem g.pkt c (fun r a => (a.val : ℤ) • (k • p.dotE e r)) _ ?_
    ticket h.regular.le u.cheap.test d t.test mark motion).trans ?_
  · intro r w
    dsimp only [Function.comp_apply]
    rw [Param.dotPkt, dirty, mul_smul]
    abel
  · have hf := h.regular.fee_nonneg h.sep p.T_pos
    linarith [one_div_pos.mpr p.L_pos]

end OAI.NumberTheory.BSD.RADCOM.C14.Gadget

namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet

theorem collision [Shelf] [BackAPI] [Coh.BackLocal] [Coh.Book.EncAPI] : Collision where
  edge n _ _ _ _ _ _ _ hτ h _ lodge win _ _ c hb lo := by
    obtain ⟨i,j,A,f,ne,ok,close⟩ := Shelf.collision n lodge win (h.torch_good c hτ _ hb lo)
    exact ⟨_, Gadget.bits_edge ne, Gadget.payout hτ h c ok ne close hb⟩

end OAI.NumberTheory.BSD.RADCOM.C14
