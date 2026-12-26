/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cap
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Basic
import OAI.NumberTheory.BSD.RADCOM.Midpoint

/-!
# Variable-denominator triangles

Take the join over subbands of the constant-denominator capped triangles,
always using the frequency at left endpoint (times a fixed scale).
Use a translated band to allow coordination between different flags.

By subdivision and constant-denominator squeeze, the area rule generalizes
to these triangles. This works even for paired super/sub masks, and also
intersected with any thinner packet; in particular the actual intersection
is precisely the capped triangle there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Overlap

private theorem split_band_at {J : Band} {x : ℝ} (hx : x ∈ J.carrier) :
    ∃ L R, J.Bin L R ∧ L.hi = x ∧ R.lo = x :=
  ⟨⟨_, _, hx.1, (sub_le_sub hx.2.le le_rfl).trans J.small⟩,
    ⟨_, _, hx.2, (sub_le_sub le_rfl hx.1.le).trans J.small⟩,
    ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

namespace Mask
variable {I : Band} {m mν : Band → ℝ}

-- Band endpoints are logarithms. Bisect the frequency interval itself.
private theorem bisect_frequency (J : Band) :
    ∃ L R, J.Bin L R ∧ L.dNu = J.dNu / 2 ∧ R.dNu = J.dNu / 2 := by
  let mid := (J.nuLo + J.nuHi) / 2
  have pos : 0 < mid := half_pos (add_pos J.nuLo_pos J.nuHi_pos)
  have em := Real.exp_log pos
  have inside : Real.log mid ∈ J.carrier := by
    rw [Band.mem_carrier, ← Real.exp_lt_exp, ← Real.exp_lt_exp (x := Real.log mid), em]
    exact ⟨left_lt_add_div_two.mpr J.nuLo_lt_nuHi, add_div_two_lt_right.mpr J.nuLo_lt_nuHi⟩
  obtain ⟨L, R, b, l, r⟩ := split_band_at inside
  refine ⟨L, R, b, ?_⟩
  simp only [Band.dNu, Band.nuHi, Band.nuLo, l, r, b.lo, b.hi, em]
  unfold mid Band.nuLo Band.nuHi
  constructor
  · ring
  · ring

variable {α : Type*} [Lattice α] [OrderBot α] (M : Mask α)

/-- Darboux squeeze. -/
theorem weighted
    (bot : M.Has ⊥ 0) (mass : I.Weighted m mν)
    {k} (hk : 0 ≤ k)
    (X : Band → α) (bin : ∀ ⦃J L R⦄, J ≤ I → J.Bin L R → X J = X L ⊔ X R ∧ X L ⊓ X R = ⊥)
    (bounds : ∀ ⦃J⦄, J ≤ I → m J * J.nuLo * k ≤ M.low (X J) ∧ M.high (X J) ≤ m J * J.nuHi * k)
    : M.Has (X I) (mν I * k) := by
  -- Both errors are bounded by the mass times the frequency spread, scaled by k.
  let bound (c : ℝ) := ∀ ⦃J : Band⦄, J ≤ I →
    mν J * k - M.low (X J) ≤ c * (m J * J.dNu * k) ∧
    M.high (X J) - mν J * k ≤ c * (m J * J.dNu * k)
  have start : bound 1 := by
    intro J h
    unfold Band.dNu
    constructor
    · linarith only [(bounds h).1, mul_le_mul_of_nonneg_right (mass.hi h) hk]
    · linarith only [(bounds h).2, mul_le_mul_of_nonneg_right (mass.lo h) hk]
  -- The two masses add and both spreads halve.
  have half (c) (hc : bound c) : bound (c / 2) := by
    intro J h
    obtain ⟨L, R, b, l, r⟩ := bisect_frequency J
    have left := hc (b.left.trans h)
    have right := hc (b.right.trans h)
    rw [l] at left
    rw [r] at right
    obtain ⟨join, disj⟩ := bin h b
    have low := M.sup_low (X L) (X R)
    have high := M.sup_high (X L) (X R)
    rw [← join, disj, bot.1] at low
    rw [← join, disj, bot.2] at high
    rw [← mass.add h b.subdivision, ← mass.addν h b.subdivision]
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    constructor
    · linarith only [left.1, right.1, low]
    · linarith only [left.2, right.2, high]
  apply M.has
  · exact sub_nonpos.mp (nonpos_of_halving start half fun _ hc ↦ (hc le_rfl).1)
  · exact sub_nonpos.mp (nonpos_of_halving start half fun _ hc ↦ (hc le_rfl).2)

end Mask

namespace Scene

private theorem bin_restrict {I L R J : Band} (b : I.Bin L R) (h : J ≤ I)
    : J ≤ L ∨ J ≤ R ∨ ∃ l r, J.Bin l r ∧ l ≤ L ∧ r ≤ R := by
  have left := b.lo.le.trans h.1
  have right := h.2.trans b.hi.ge
  rcases le_or_gt J.hi L.hi with a | a
  · exact .inl ⟨left, a⟩
  rcases le_or_gt L.hi J.lo with c | c
  · exact .inr (.inl ⟨b.mid.ge.trans c, right⟩)
  obtain ⟨l, r, split, hl, hr⟩ := split_band_at (J := J) ⟨c, a⟩
  exact .inr (.inr ⟨l, r, split, ⟨left.trans split.lo.ge, hl.le⟩,
    b.mid.ge.trans hr.ge, split.hi.le.trans right⟩)

private theorem box_bin {I L R : Band} (b : I.Bin L R) (z a : ℝ)
    : ((I.translate z).box a).Bin ((L.translate z).box a) ((R.translate z).box a) :=
  ⟨⟨congrArg (· + z) b.lo, congrArg (· + z) b.hi, congrArg (· + z) b.mid⟩, rfl, rfl⟩

variable {W : Coh} [W.Here] (s : Scene W)

/--
Capped variable-denominator triangle on band translated by z,
using denominators corresponding to scale g on original band.
-/
def tri (I : Band) (z g t a w : ℝ) : s.L w :=
  ⨆ J : Band, ⨆ (_ : J ≤ I), s.cap (J.translate z) (g*J.nuLo) t a w

/-- Room to use triangles at level t through packet width H. -/
structure Fits (I : Band) (z g t H : ℝ) : Prop where
  nn : 0 ≤ g
  dur : g * I.nuHi * t ≤ s.D
  see : s.Sees ((I.translate z).box H)

/-- Mask hypothesis throughout generating grids. -/
def Laws {w} (M : Mask (s.L w)) (m : Band → ℝ) (I : Band) (z H : ℝ) : Prop :=
  ∀ ⦃J⦄, J ≤ I → s.AreaLaw M (m J) (J.translate z) H

variable {s} {I J : Band} {z g t t' a b y H w : ℝ}

theorem tri_le_iff {X : s.L w}
    : s.tri I z g t a w ≤ X ↔ ∀ J : Band, J ≤ I → s.cap (J.translate z) (g * J.nuLo) t a w ≤ X := by
  simp only [tri, iSup_le_iff]

theorem cap_le_tri (h : J ≤ I) : s.cap (J.translate z) (g * J.nuLo) t a w ≤ s.tri I z g t a w :=
  tri_le_iff.mp le_rfl J h

theorem tri_mono (ji : J ≤ I) (le : b ≤ a) : s.tri J z g t b w ≤ s.tri I z g t a w :=
  tri_le_iff.mpr fun _ h ↦ (cap_mono_width le).trans (cap_le_tri (h.trans ji))

theorem tri_bot (ht : t < 0) : s.tri I z g t a w = ⊥ :=
  bot_unique <|
    tri_le_iff.mpr fun _ _ ↦ cap_le_iff.mpr fun _ hy _ yt ↦ False.elim (ht.not_ge (hy.trans yt))

theorem tri_full (le : t ≤ a) : s.tri I z g t a w = s.tri I z g t t w :=
  le_antisymm
    (tri_le_iff.mpr fun _ h ↦
      (cap_le_iff.mpr fun _ hy _ yt ↦ rect_le_cap hy yt yt).trans (cap_le_tri h))
    (tri_mono le_rfl le)

private theorem fit_mono {q q'} (fit : q * t ≤ s.D) (nn : 0 ≤ q') (le : q' ≤ q) : q' * t ≤ s.D := by
  rcases le_total t 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos nn h).trans s.nn
  exact (mul_le_mul_of_nonneg_right le h).trans fit

namespace Fits
variable (f : s.Fits I z g t H)
include f

theorem lo : 0 ≤ g * I.nuLo := mul_nonneg f.nn I.nuLo_pos.le

theorem hi : 0 ≤ g * I.nuHi := mul_nonneg f.nn I.nuHi_pos.le

theorem lo_hi : g * I.nuLo ≤ g * I.nuHi := mul_le_mul_of_nonneg_left I.nuLo_lt_nuHi.le f.nn

theorem dur_lo : g * I.nuLo * t ≤ s.D := fit_mono f.dur f.lo f.lo_hi

theorem earlier (le : t' ≤ t) : s.Fits I z g t' H :=
  ⟨f.nn, (mul_le_mul_of_nonneg_left le f.hi).trans f.dur, f.see⟩

theorem sub (le : J ≤ I) : s.Fits J z g t H := ⟨
  f.nn,
  fit_mono f.dur (mul_nonneg f.nn J.nuHi_pos.le)
    (mul_le_mul_of_nonneg_left (Band.nuHi_le_nuHi le) f.nn),
  f.see.mono (box_le (Band.translate_le_translate le z) le_rfl)
⟩

theorem enter
    (aH : a ≤ H) (h : J ≤ I)
    {d}
    (hy : 0 ≤ y) (ya : y ≤ a) (yt : y ≤ t) (hd : 0 ≤ d) (le : d ≤ g * J.nuLo * (t - y))
    : s.rect ((J.translate z).box y) d w ≤ s.tri I z g t a w :=
  let e := f.sub h
  ((e.see.thinner (ya.trans aH)).rect_longer hd le (dur_le e.lo e.dur_lo hy) w).trans
    ((rect_le_cap hy ya yt).trans (cap_le_tri h))

theorem mono (le : t' ≤ t) (aH : a ≤ H) : s.tri I z g t' a w ≤ s.tri I z g t a w :=
  tri_le_iff.mpr fun _ h ↦
    cap_le_iff.mpr fun _ hy ya yt ↦
      f.enter aH h hy ya (yt.trans le) (dur_nonneg (f.sub h).lo yt)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right le _) (f.sub h).lo)

private theorem top_cap (aH : a ≤ H)
    : s.tri I z g t a w ≤ s.cap (I.translate z) (g * I.nuHi) t a w := by
  refine tri_le_iff.mpr fun J h ↦ cap_le_iff.mpr fun y hy ya yt ↦ ?_
  apply le_trans _ (rect_le_cap hy ya yt)
  refine (f.see.thinner (ya.trans aH)).rect_mono (box_le (Band.translate_le_translate h z) le_rfl)
    (dur_nonneg (f.sub h).lo yt) ?_ (dur_le f.hi f.dur hy) w
  exact mul_le_mul_of_nonneg_right
    (((f.sub h).lo_hi).trans (mul_le_mul_of_nonneg_left (Band.nuHi_le_nuHi h) f.nn))
    (sub_nonneg.mpr yt)

theorem pkt_bound (aH : a ≤ H) : s.tri I z g t a w ≤ s.pkt (I.translate z) a w :=
  (f.top_cap aH).trans ((f.see.thinner aH).cap_le_pkt f.hi f.dur)

private theorem bin {A B} (bin : I.Bin A B) (aH : a ≤ H)
    : s.tri I z g t a w = s.tri A z g t a w ⊔ s.tri B z g t a w := by
  apply le_antisymm _ (sup_le (tri_mono bin.left le_rfl) (tri_mono bin.right le_rfl))
  refine tri_le_iff.mpr fun J h ↦ ?_
  rcases bin_restrict bin h with l | r | ⟨X, Y, splt, l, r⟩
  · exact (cap_le_tri l).trans le_sup_left
  · exact (cap_le_tri r).trans le_sup_right
  refine cap_le_iff.mpr fun y hy ya yt ↦ ?_
  have e := f.sub h
  have pd := dur_nonneg e.lo yt
  rw [((e.see.thinner (ya.trans aH)).rect_bin pd (dur_le e.lo e.dur_lo hy) (box_bin splt z y) w).1]
  have le {K} (k : K ≤ J) : g * J.nuLo * (t - y) ≤ g * K.nuLo * (t - y) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Band.nuLo_le_nuLo k) f.nn)
      (sub_nonneg.mpr yt)
  exact sup_le_sup ((f.sub bin.left).enter aH l hy ya yt pd (le splt.left))
    ((f.sub bin.right).enter aH r hy ya yt pd (le splt.right))

variable {M : Mask (s.L w)} {m mν : Band → ℝ}

private theorem has_inter
    (mass : I.Weighted m mν) (laws : s.Laws M m I z H) (aH : a ≤ H) (hb : 0 ≤ b) (ba : b ≤ a)
    (bt : b ≤ t)
    : M.Has (s.tri I z g t a w ⊓ s.pkt (I.translate z) b w) (g * mν I * area t b) := by
  have bH := ba.trans aH
  have zbot : M.Has ⊥ 0 := by
    have l := laws le_rfl hb bH le_rfl s.nn
    rwa [(f.see.thinner bH).rect_eq le_rfl s.nn, pref_zero, inf_bot_eq, mul_zero] at l
  rw [mul_comm g, mul_assoc]
  refine M.weighted zbot mass (mul_nonneg f.nn (area_nonneg hb bt))
    (fun J ↦ s.tri J z g t a w ⊓ s.pkt (J.translate z) b w)
    ?_ ?_
  · intro J A B h bin
    have e := f.sub h
    have l := e.sub bin.left
    have r := e.sub bin.right
    have packets := (e.see.thinner bH).rect_bin s.nn le_rfl (box_bin bin z b) w
    have disj := disjoint_iff.mpr ((e.see.thinner aH).rect_bin s.nn le_rfl (box_bin bin z a) w).2
    rw [e.bin bin aH, pkt, packets.1]
    constructor
    · exact disj.sup_inf_sup (l.pkt_bound aH) (r.pkt_bound aH)
        ((l.see.thinner aH).pkt_mono ba) ((r.see.thinner aH).pkt_mono ba)
    · exact bot_unique ((inf_le_inf inf_le_right inf_le_right).trans packets.2.le)
  · intro J h
    have e := f.sub h
    have see := e.see.thinner bH
    constructor
    · apply le_trans _
        (M.mono_low (le_inf ((cap_mono_width ba).trans (cap_le_tri le_rfl))
          (see.cap_le_pkt e.lo e.dur_lo)))
      rw [(see.mask_cap e.lo e.dur_lo (laws h) bH hb bt).1]
      exact (by ring : _ = _).le
    · apply (M.mono_high (inf_le_inf (e.top_cap aH) le_rfl)).trans
      rw [(e.see.thinner aH).cap_inf_pkt e.hi e.dur hb ba,
        (see.mask_cap e.hi e.dur (laws h) bH hb bt).2]
      exact (by ring : _ = _).le

theorem has
    (mass : I.Weighted m mν) (laws : s.Laws M m I z H) (aH : a ≤ H) (ha : 0 ≤ a) (ht : a ≤ t)
    : M.Has (s.tri I z g t a w) (g * mν I * area t a) := by
  have k := f.has_inter mass laws aH ha le_rfl ht
  rwa [inf_of_le_left (f.pkt_bound aH)] at k

theorem has_full (mass : I.Weighted m mν) (laws : s.Laws M m I z H) (ht : 0 ≤ t) (tH : t ≤ H)
    : M.Has (s.tri I z g t H w) (g * mν I * area t t) := by
  rw [tri_full tH]
  exact f.has mass laws tH ht le_rfl

omit f in
private theorem weighted (s : Scene W) (I : Band)
    : I.Weighted (fun J ↦ s.F.ρ * J.ell) (fun J ↦ s.F.ρ * J.dNu) where
  nonneg _ := mul_nonneg s.F.ρ_nonneg (Band.ell_pos _).le
  lo {J} _ := by
    rw [mul_assoc, mul_comm J.ell]
    exact mul_le_mul_of_nonneg_left J.nuLo_mul_ell_lt_dNu.le s.F.ρ_nonneg
  hi {J} _ := by
    rw [mul_assoc, mul_comm J.ell]
    exact mul_le_mul_of_nonneg_left J.dNu_lt_nuHi_mul_ell.le s.F.ρ_nonneg
  add _ _ _ _ part := by rw [← Finset.mul_sum, part.sum_ell]
  addν _ _ _ _ part := by rw [← Finset.mul_sum, part.sum_dNu]

private theorem standard_laws : s.Laws (s.standard w) (fun J ↦ s.F.ρ * J.ell) I z H := by
  intro J h
  simpa only [Band.ell_translate] using (f.sub h).see.standard_law (w := w)

theorem weight (aH : a ≤ H) (ha : 0 ≤ a) (ht : a ≤ t)
    : s.wtL (s.tri I z g t a w) = g * (s.F.ρ * I.dNu) * area t a :=
  (f.has (weighted s I) f.standard_laws aH ha ht).1

theorem inter (ha : 0 ≤ a) (aH : a ≤ H)
    : s.tri I z g t H w ⊓ s.pkt (I.translate z) a w = s.tri I z g t a w := by
  rcases le_total t a with ta | ht
  · rw [show s.tri I z g t H w = s.tri I z g t a w from
      (tri_full (ta.trans aH)).trans (tri_full ta).symm]
    exact inf_of_le_left (f.pkt_bound aH)
  symm
  apply eq_of_ge (le_inf (tri_mono le_rfl aH) (f.pkt_bound aH))
  rw [f.weight aH ha ht]
  exact (f.has_inter (weighted s I) f.standard_laws le_rfl ha aH ht).1.le

end Fits
end Scene
end OAI.NumberTheory.BSD.RADCOM.C04.Overlap
