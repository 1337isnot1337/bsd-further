/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Motion
public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Letters
public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Defs

/-!
# The torch for a binary gadget

A tag has two terms: rounded Gaussian reading on y, and on y + x·r
for orbit representative r. This gives invariance in orbit, and
stability using two motions. For the kick tests, first ignore rounding:
it's just the margin estimate comparing labels (or labels paired with z).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Gadget
open OAI.NumberTheory.ShaFiniteness Sheet NFlag OAI.NumberTheory.HeckeWeil.Information
open scoped Real

variable {p : Param} {G α β : Type}

def rep [AddCommGroup G] (r : p.Labels G) : p.Labels G :=
  Quotient.out (Quotient.mk (orbitRel p G) r)

theorem rep_rel [AddCommGroup G] (r : p.Labels G) : (orbitRel p G).r (rep r) r :=
  Quotient.exact (s := orbitRel p G) (Quotient.out_eq _)

variable {W : Coh} [W.Metric] (g : Gadget W p G)
    {B : ℕ} [NeZero B] (c : g.book.Enc (ZMod B))

/-- The packet together with the actual detector digit. -/
abbrev word : g.book.Enc (Word p G B) := g.pkt.prod c

variable [AddCommGroup G]

def tag (r : p.Labels G) : W.G.Back.NFlag :=
  (g.pkt.read Prod.snd).rnd (caps p) + (g.pkt.read (label r)).rnd (caps p)

def gen : W.G.Back.NFlag := (c.read id).rnd (caps p)

def torch : Torch W (p.Labels G) (Index p) G where
  tag r := g.tag (rep r)
  fresh := c.box
  gen := (g.gen c)
  move i := (g.word c).arrow (g.word c) (kick G (bits i))
  code r i := p.dotE (bits i) (rep r)

variable {g} {τ : ℝ}

theorem Good.logCard (h : g.Good τ) :
    Real.log (Nat.card G) = 400e6 * p.L := by
  rw [h.card, Nat.cast_pow, p.D_real, pow_mul, ← Param.P, Real.log_pow, Real.log_pow, p.log_P, Param.B]
  push_cast
  ring

variable [Coh.Book.Enc.Laws g.book]

variable [BackAPI]

section
omit [AddCommGroup G]

theorem caps_close (b : g.book.Enc α) {t : α → β}
    (ht : Uniform t) (hn : Real.log (Nat.card β) ≤ 400e6 * p.L) :
    (b.read t).d₂ ((b.read t).rnd (caps p)) ≤ 1 / p.P ^ 50000 := by
  apply caps_error p (by rw [b.host_read, W.rk_H]; exact b.register.pos)
    (b.law_read ht)
  rw [Real.coe_toNNReal']
  exact max_le hn (mul_nonneg (by norm_num) p.L_pos.le)

theorem read_rk (b : g.book.Enc α) (t : α → β) : 0 < (b.read t).host.rk := by
  rw [b.host_read, W.rk_H]
  exact b.register.pos

omit [BackAPI] in
theorem log_digit (hb : B ≤ p.Pn) : Real.log (Nat.card (ZMod B)) ≤ p.L := by
  rw [Nat.card_eq_fintype_card, ZMod.card, ← p.log_P, ← p.Pn_real]
  exact Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (by exact_mod_cast hb)

theorem gen_close (hb : B ≤ p.Pn) :
    (c.read id).d₂ (g.gen c) ≤ 1 / p.P ^ 50000 :=
  caps_close (g := g) c (uniform_id _) (by
    linarith [log_digit hb, p.L_pos])

theorem gen_size (hb : B ≤ p.Pn) (lo : 4 ≤ Real.log B) :
    (g.gen c).size ∈ Set.Icc 1 p.L := by
  have u := c.host_read id
  have v : (g.gen c).host = W.H c.box := (host_rnd ..).trans u
  have w : (c.read id).size = √(Real.log (Nat.card (ZMod B))) := c.size_read (uniform_id _)
  have hc := gen_close c hb
  have h₁ : 1 / p.P ^ 50000 ≤ 1 := by
    rw [div_le_one (pow_pos p.P_pos _)]; exact one_le_pow₀ p.one_lt_P.le
  constructor
  · have h := d₂_triangle (u.trans v.symm)
      (z := (W.H c.box).anchor 0) (by wt)
    rw [d₂_zero u, d₂_zero v, w] at h
    have h₂ : 2 ≤ √(Real.log (Nat.card (ZMod B))) := by
      rw [Real.le_sqrt' (by norm_num), Nat.card_eq_fintype_card, ZMod.card]
      linarith
    linarith
  · have h := d₂_triangle (v.trans u.symm)
      (z := (W.H c.box).anchor 0) (by wt)
    rw [d₂_zero u, d₂_zero v, w, d₂_comm (v.trans u.symm)] at h
    have hL := p.L_large
    have h₂ : √(Real.log (Nat.card (ZMod B))) ≤ p.L - 1 :=
      (Real.sqrt_le_left (by linarith)).mpr ((log_digit hb).trans (by nlinarith))
    linarith

end

section Tags

variable [W.Strict] [W.TensorCompat] [Finite G] (h : g.Good τ)
include h

omit [Finite G] in
theorem Good.caps_motion (hτ : 1/p.L ≤ τ)
    (b : g.book.Enc α) {t : α → G} (ht : Uniform t) (f : G → G) :
    g.motion b ((p.L/2) • (b.read t).rnd (caps p)) (f ∘ t) ≤ 1.5 * τ :=
  h.motion_le hτ h.stable b ht f (by wt)
    ((caps_close (g := g) b ht h.logCard.le).trans
      -- `L ^ 3 ≤ P ^ 3 ≤ P ^ 50000`, as `L ≤ P`.
      (one_div_le_one_div_of_le (pow_pos p.L_pos 3)
        ((pow_le_pow_left₀ p.L_pos.le (L_le_P p) 3).trans
          (pow_le_pow_right₀ p.one_lt_P.le (by norm_num)))))

theorem Good.mark_tag (r : p.Labels G) : g.Mark g.pkt (g.tag r) :=
  (h.mark _ (uniform_snd _ _) _).add (h.mark _ (uniform_label r) _)

theorem Good.tag_motion (hτ : 1/p.L ≤ τ) (r : p.Labels G) :
    g.motion g.pkt ((p.L/2) • g.tag (rep r)) (fun w => p.dotPkt w r) ≤ 3*τ := by
  obtain ⟨e, he⟩ := rep_rel r
  have eq : (fun w => p.dotPkt w r) =
      fun w => -(e w.2) + e (label (rep r) w) := by
    funext w
    simp [label, Param.dotPkt, Param.dotX, Param.dotE, map_sum, map_zsmul, he]
  rwₒ [eq, tag, NFlag.smul_add]
  have y := uniform_snd p.Digits G
  have x := uniform_label (rep r)
  refine (Mark.split ((h.mark _ y _).smul _) ((h.mark _ x _).smul _)
    ((fun z => -(e z)) ∘ Prod.snd) (e ∘ label (rep r))).trans
      ((add_le_add (h.caps_motion hτ _ y _) (h.caps_motion hτ _ x _)).trans_eq (by ring))

omit [NeZero B] in
theorem Good.tags (hτ : 1/p.L ≤ τ) (Z : Sector W (p.Labels G)) :
    (g.lodge Z).Tags p (3*τ) (g.torch c).tag where
  register := g.pkt.register
  test r := (h.mark_tag _).test
  invariant {r s} e := by
    have : rep r = rep s := congrArg Quotient.out (Quotient.sound (s := orbitRel p G) e)
    exact congrArg g.tag this
  mean r := by
    change (g.tag (rep r)).mean = 0
    rwₒ [tag, mean_add, mean_rnd _ (read_rk ..), mean_rnd _ (read_rk ..), add_zero]
  cap r := by
    have a := caps_in p (read_rk (g := g) g.pkt Prod.snd)
    have b := caps_in p (read_rk (g := g) g.pkt (label (rep r)))
    simpa only [← neg_add, add_halves] using! a.add b (by wt)
  fixed r s := (h.mark_tag _).fixed _
  motion := h.tag_motion hτ

end Tags

omit [AddCommGroup G] [BackAPI] in
theorem rare_read (b : g.book.Enc α) {t s : α → β} (ht : Uniform t) (hs : Uniform s)
    (hc : Real.log (Nat.card β) ≤ 1e9 * p.L)
    (hp : prob (fun a => t a ≠ s a) ≤ 1 / p.P ^ 59000) :
    (b.read t).d₂ (b.read s) ≤ 1 / p.P ^ 13000 := by
  refine (b.d₂_le ht hs).trans ?_
  have hL := p.L_pos
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) (by norm_num))
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hp)) (Real.sqrt_nonneg _) (by positivity)).trans ?_
  -- `√√(1 / P ^ 59000) = 1 / P ^ 14750` and `1000 * (1e9 * L + 1) ≤ 2 ^ 40 * P ≤ P ^ 2`,
  -- using `L ≤ P` and `1 ≤ P`.
  have hP : 0 ≤ 1 / p.P ^ 14750 := (one_div_pos.mpr (pow_pos p.P_pos _)).le
  have hs : √√(1 / p.P ^ 59000) = 1 / p.P ^ 14750 := by
    rw [show (1 : ℝ) / p.P ^ 59000 = ((1 / p.P ^ 14750) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hP]
  have hc : 1000 * (1e9 * p.L + 1) ≤ p.P ^ 2 := by
    have h40 := p.two_pow_le_P (k := 40) (by norm_num)
    calc 1000 * (1e9 * p.L + 1) ≤ 2 ^ 40 * p.P := by linarith [L_le_P p, p.one_lt_P]
      _ ≤ p.P * p.P := mul_le_mul_of_nonneg_right h40 p.P_pos.le
      _ = p.P ^ 2 := by ring
  rw [hs]
  calc 1000 * (1e9 * p.L + 1) * (1 / p.P ^ 14750) ≤ p.P ^ 2 * (1 / p.P ^ 14750) :=
        mul_le_mul_of_nonneg_right hc hP
    _ = 1 / p.P ^ 14748 := by field_simp
    _ ≤ 1 / p.P ^ 13000 :=
        one_div_le_one_div_of_le (pow_pos p.P_pos _) (pow_le_pow_right₀ p.one_lt_P.le (by norm_num))

section Tests
variable [Finite G]

omit [AddCommGroup G] in
private theorem hits [Nonempty G] {t : Word p G B → β} (ht : Uniform t)
    (hc : Real.log (Nat.card β) ≤ 1e9 * p.L)
    (i j : Equiv.Perm (Word p G B)) (e : β ≃ β)
    (hy : ∀ a, (i a).1.2 = (j a).1.2)
    (he : ∀ a, Interior a.1.1 → t (i a) = e (t (j a)))
    {z : W.G.Back.NFlag} (hz : z.host = W.H (g.word c).box)
    (near : ((g.word c).read (fun a => a.1.2) + (g.word c).read t).d₂ z ≤ 1 / p.P^49000) :
    ((W.Harr ((g.word c).arrow (g.word c) i)).act z).d₂
      ((W.Harr ((g.word c).arrow (g.word c) j)).act z) ≤ 1 / p.P^12000 := by
  let m : Word p G B → G := fun a => a.1.2
  have hm : Uniform m := (uniform_snd _ _).comp (uniform_fst _ _)
  have h : m ∘ i = m ∘ j := funext hy
  let x := (g.word c).read m + (g.word c).read t
  have iso (k) : (W.Harr ((g.word c).arrow (g.word c) k)).Iso := by wt
  have hp : prob (fun a => t (i a) ≠ e (t (j a))) ≤ 1 / p.P ^ 59000 :=
    prob_edge_le ((uniform_fst _ _).comp (uniform_fst _ _))
      (fun a ha => not_not.mpr (he a ha))
  refine (d₂_triangle (y := (W.Harr ((g.word c).arrow (g.word c) i)).act x)
    (by wt) (by wt)).trans ?_
  refine (add_le_add le_rfl
    (d₂_triangle (y := (W.Harr ((g.word c).arrow (g.word c) j)).act x) (by wt) (by wt))).trans ?_
  rwₒ [(iso i).push.d₂, (iso j).push.d₂, d₂_comm]
  -- `2 / P ^ 49000 + 1 / P ^ 13000 ≤ 3 / P ^ 13000 ≤ 1 / P ^ 12000`.
  have sum : 1 / p.P ^ 49000 + (1 / p.P ^ 13000 + 1 / p.P ^ 49000) ≤ 1 / p.P ^ 12000 := by
    have a : 1 / p.P ^ 49000 ≤ 1 / p.P ^ 13000 :=
      one_div_le_one_div_of_le (pow_pos p.P_pos _) (pow_le_pow_right₀ p.one_lt_P.le (by norm_num))
    have b : 3 / p.P ^ 13000 ≤ 1 / p.P ^ 12000 := p.div_P_pow_le (by norm_num) (by norm_num)
    linear_combination 2 * a + b
  refine (add_le_add near (add_le_add (show _ ≤ 1 / p.P^13000 from ?_) near)).trans sum
  unfold x
  rwₒ [(iso i).push.add, (iso j).push.add,
    (g.word c).act_read _ _ hm, (g.word c).act_read _ _ ht,
    (g.word c).act_read _ _ hm, (g.word c).act_read _ _ ht, h]
  refine (d₂_add (by wt) (by wt) (by wt)).trans ?_
  have ti : Uniform (t ∘ i) := ht.comp (uniform_equiv i)
  have tj : Uniform (t ∘ j) := ht.comp (uniform_equiv j)
  rw [d₂_self, zero_add, ← (g.word c).read_map tj e]
  exact rare_read (g := g) (g.word c) ti ((uniform_equiv e).comp tj) hc hp

omit [NeZero B] in
theorem Good.near (h : g.Good τ) (r : p.Labels G)
    {t : Word p G B → β} {x z : W.G.Back.NFlag}
    (eq : (g.word c).read t = g.pkt.read (label r) * x)
    (hx : x.host = W.H c.box) (hz : z.host = W.H c.box)
    (d : x.d₂ z ≤ 1 / p.P^50000) :
    ((g.word c).read (fun a => a.1.2) + (g.word c).read t).d₂ (g.tag r * z) ≤ 1 / p.P^49000 := by
  have a := caps_close (g := g) g.pkt (uniform_snd _ _) h.logCard.le
  have b := caps_close (g := g) g.pkt (uniform_label r) h.logCard.le
  have ht : (g.tag r).host = W.H g.pkt.box := by unfold tag; wt
  have hr : 0 < x.host.rk := by rw [hx, W.rk_H]; exact c.register.pos
  have hs : 0 < (g.tag r).host.rk := by rw [ht, W.rk_H]; exact g.pkt.register.pos
  rwₒ [eq, g.pkt.read_fst c (uniform_snd _ _), ← hx, rr_add_mul]
  refine (d₂_triangle (y := g.tag r * x) (by wt) (by wt)).trans ?_
  rwₒ [d₂_mul_right _ hr, d₂_mul_left hs, tag]
  refine (add_le_add ((d₂_add (by wt) (by wt) (by wt)).trans (add_le_add a b)) d).trans ?_
  -- `3 / P ^ 50000 ≤ 1 / P ^ 49000`.
  have := p.div_P_pow_le (c := 3) (a := 49000) (b := 50000) (by norm_num) (by norm_num)
  linear_combination this

variable [W.Strict]

theorem Good.coherence (h : g.Good τ) (hb : B ≤ p.Pn) (r : p.Labels G) (i j : Index p)
    (eq : p.dotE (bits i) r = p.dotE (bits j) r) :
    let y := (g.tag r).rr (W.H c.box)
    (((g.torch c).hit i).act y).d₂ (((g.torch c).hit j).act y) ≤ 1 / p.P^12000 := by
  dsimp only
  rw [rr_eq]
  refine hits c ((uniform_label r).comp (uniform_fst _ (ZMod B)))
    (by rw [h.logCard]; exact mul_le_mul_of_nonneg_right (by norm_num) p.L_pos.le)
    (kick G (bits i)) (kick G (bits j)) (Equiv.refl G) (fun _ => rfl) ?_
    (by unfold tag; wt) ?_
  · intro a ha
    dsimp
    rw [kick_label _ hb _ ha, kick_label _ hb _ ha, eq]
  · refine h.near c r ((g.pkt.read_fst c (uniform_label r)).trans (rr_eq ..))
      (by wt) (by wt) ?_
    rw [d₂_self]
    exact (one_div_pos.mpr (pow_pos p.P_pos _)).le

theorem Good.kick_motion (h : g.Good τ) (hb : B ≤ p.Pn) (r : p.Labels G) (i : Index p) :
    let y := g.tag r * (g.gen c)
    (((g.torch c).hit i).act y).d₂ y ≤ 1 / p.P^12000 := by
  have u := uniform_label r
  have v : Uniform (@id (ZMod B)) := uniform_id _
  have k : Real.log (Nat.card (G × ZMod B)) ≤ 1e9 * p.L := by
    rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, h.logCard]
    · linarith [p.L_pos, log_digit hb]
    · exact_mod_cast Nat.card_pos.ne'
    · exact_mod_cast Nat.card_pos.ne'
  have hz : (g.tag r * (g.gen c)).host = W.H (g.word c).box := by unfold tag gen; wt
  have e := hits c (t := joint r) (u.prod v) k
    (kick G (bits i)) (Equiv.refl _) (shearZ B _) (fun _ => rfl)
    (fun _ ha => kick_joint r hb i ha) hz
    (h.near c r (g.pkt.read_prod c u v) (by wt) (by unfold gen; wt) (gen_close c hb))
  rw [(g.word c).arrow_refl, W.Harr_id, Arr.act_id hz] at e
  exact e

end Tests

theorem Good.torch_good [W.Strict] [W.TensorCompat] [Fintype G]
    (h : g.Good τ) (hτ : 1/p.L ≤ τ) (Z : Sector W (p.Labels G))
    (hb : B ≤ p.Pn) (lo : 4 ≤ Real.log B) :
    (g.torch c).Good (g.lodge Z) p (3*τ) where
  tags := h.tags c hτ Z
  register := c.register
  test := (c.freeF_read (uniform_id _)).rnd _
  mean := mean_rnd _ (read_rk ..)
  size := gen_size c hb lo
  on _ := (g.word c).arrow_on _ _
  iso _ := (g.word c).arrow_iso _ _
  card := logIndex p
  codes := by
    rw [← Nat.card_eq_fintype_card, h.logCard]
    rw [le_div_iff₀ (by norm_num), Param.P]
    have h := p.absorb (a := 800e6) (k := 1) (n := 100) (by norm_num) (by decide) (by decide)
    linear_combination h
  motion r := h.kick_motion c hb (rep r)
  coh r := h.coherence c hb (rep r)

end OAI.NumberTheory.BSD.RADCOM.C14.Gadget
