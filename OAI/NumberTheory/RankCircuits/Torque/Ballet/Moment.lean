/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Plane

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


open Velo MeasureTheory Filter
open scoped Topology

section
variable {X : Type*} [MeasurableSpace X]

/-- Integrable with a budget. -/
structure Funds (μ : Measure X) (f : X → ℝ) (a : ℝ) : Prop where
  integrable : Integrable f μ
  bound : (∫ x, f x ∂μ) ≤ a

namespace Funds

variable {μ : Measure X} {f g : X → ℝ} {a b : ℝ}

lemma of_mean (m : HasMean μ f a) : Funds μ f a := ⟨m.integrable,m.val.le⟩

lemma const [IsProbabilityMeasure μ] (a) : Funds μ (fun _ => a) a :=
  ⟨integrable_const _, by simp⟩

lemma mono (h : Funds μ f a) (le : a ≤ b) : Funds μ f b :=
  ⟨h.integrable,h.bound.trans le⟩

lemma add (h : Funds μ f a) (k : Funds μ g b) :
    Funds μ (fun x => f x + g x) (a+b) :=
  ⟨h.integrable.add k.integrable, by
    rw [integral_add h.integrable k.integrable]; exact add_le_add h.bound k.bound⟩

lemma scale (h : Funds μ f a) (c : 0 ≤ b) :
    Funds μ (fun x => b * f x) (b*a) :=
  ⟨h.integrable.const_mul b, by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.bound c⟩


lemma pay (h : Funds μ f a) (m : HasMean μ g b) (le : ∀ x, g x ≤ f x) : b ≤ a :=
  m.val.ge.trans ((integral_mono m.integrable h.integrable le).trans h.bound)

lemma down (h : Funds μ f a) (mg : Measurable g) (nn : ∀ x, 0 ≤ g x)
    (le : ∀ x, g x ≤ f x) : Funds μ g a :=
  let i := h.integrable.mono' mg.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (nn x)]; exact le _)
  ⟨i,(integral_mono i h.integrable le).trans h.bound⟩

end Funds
end


namespace Fit
variable (hp : Fit p z K)
include hp

lemma speed_fund : Funds hp.plane.law (fun v => v.1 ^ 2) (K^2) := by
  refine (Funds.of_mean (hp.plane.square PL.first)).mono ?_
  obtain ⟨A,a,b,h⟩ := hp.base_D
  have e := hp.plane.render_dir 1 0
  simp only [one_mul,zero_mul,add_zero] at e
  rw [e, ← hp.plane.flat.base]
  simpa [show hp.plane.base = hp.baseLine from rfl,h]
    using (show A ^ 2 ≤ K ^ 2 by gcongr)

lemma signed_fund {c s} (pos : 0 < c) (sign : IsSign s) :
    Funds hp.plane.law (fun v => hinge (s*v.1-c)) ((K/(1+c)^2)^2) := by
  have x := hp.draw_line (HasSt.of_std s)
  have tail := (hp.angle.tail s c sign pos).1
  rw [hp.Y_zero] at tail
  have m := hp.plane.mean_hinge (x.pl.add (PL.const (-(q.δ d*c)))) (PL.const 0)
  rw [Plane.render_shift _ x.pl,Plane.render_zero] at m
  simp only [sub_zero] at m
  have st := x.seen.tail hp.see_zero (-(q.δ d*c))
  have cap : D (shift (hp.plane.render (fun v => q.δ d*s*v.1)) (-(q.δ d*c)) ⊔ 0) 0
      ≤ (q.δ d*(K/(1+c)^2))^2 := by
    apply Capped.back _ st
    rw [Capped, EmbedStd.pow]
    xtrop only [tail]

  convert ((Funds.of_mean m).mono cap).scale (sq_nonneg (q.δ d)⁻¹) using 1
  · funext v
    rw [hinge, hinge,← mul_pow,mul_max_of_nonneg _ _ (inv_nonneg.mpr (q.δ_pos d).le),mul_zero]
    congr 2
    field_simp [(q.δ_pos d).ne']
    rw [sub_eq_add_neg]
  · rw [← mul_pow,inv_mul_cancel_left₀ (q.δ_pos d).ne']

lemma hinge_fund {c} (pos : 0 < c) :
    Funds hp.plane.law (fun v => hinge (|v.1|-c)) (2*(K/(1+c)^2)^2) := by
  rw [two_mul]
  refine ((hp.signed_fund pos (Or.inl rfl)).add (hp.signed_fund pos (Or.inr rfl))).down
    (by unfold hinge; fun_prop) (fun _ => sq_nonneg _) (fun v => ?_)
  rw [one_mul,neg_one_mul]
  rcases abs_cases v.1 with h|h <;> rw [h.1]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

/-- Bound the squared distance by treating the error u and the linear tail
separately. The mesh uses a constant u and the lag estimate uses 4 times speed. -/
private lemma distance_of_tail {f g : Velo.Label} (hf : PL f) (hg : PL g)
    {R a : ℝ} (hR : 0 < R) (L : ℝ) (u : Velo.Label)
    (hu : Funds hp.plane.law (fun v => (u v)^2) a)
    (h : ∀ v, |f v - g v| ≤ q.δ d * (u v + L * max (|v.1| - R) 0)) :
    D (hp.plane.render f) (hp.plane.render g) ≤
      (q.δ d)^2 * (2 * (a + L^2 * (2 * (K / (1 + R)^2)^2))) := by
  have tail := (hp.hinge_fund hR).scale (sq_nonneg L)
  have total := ((hu.add tail).scale (show (0 : ℝ) ≤ 2 by norm_num)).scale (sq_nonneg (q.δ d))
  refine total.pay (hp.plane.distance hf hg) fun v => ?_
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (h v) 2).trans ?_
  rw [mul_pow, hinge, ← mul_pow L]
  exact mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg _)

/-- For each fixed slope L, choose a cutoff R and tolerance c = K / (1 + R)²
so that the resulting distance is capped by e. -/
lemma control {e : ℝ} (L : ℝ) (ep : 0 < e) :
    ∃ c > 0, ∃ R > 0, ∀ {r : ℝ} {f g : Velo.Label} {X Y},
      hp.Read r f X → hp.Read r g Y →
      (∀ v, |f v - g v| ≤ q.δ d * (c + L * max (|v.1| - R) 0)) → Capped (X.d Y) e := by
  let cost (c : ℝ) := (q.δ d)^2 * (2 * (c^2 + L^2 * (2 * c^2)))
  have decay : Tendsto (fun R : ℝ => K / (1 + R)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
  have small : ∀ᶠ R : ℝ in atTop, cost (K / (1 + R)^2) < e^2 := by
    have cont : ContinuousAt cost 0 := by
      unfold cost
      fun_prop
    have lt : cost 0 < e^2 := by simpa [cost] using pow_pos ep 2
    exact (cont.tendsto.comp decay).eventually (gt_mem_nhds lt)
  obtain ⟨R, hR, bound⟩ := ((eventually_gt_atTop 0).and small).exists
  let c := K / (1 + R)^2
  refine ⟨c, div_pos (zero_lt_one.trans_le hp.one) (by positivity), R, hR, ?_⟩
  intro r f g X Y x y le
  have dist := hp.distance_of_tail x.pl y.pl hR L (fun _ => c) (Funds.const (c^2)) le
  have s := (Capped.st (x.distance y)).mono (dist.trans bound.le)
  xrtrop +cash only [ep,s]


lemma lag {f g : Velo.Label} {X Y} (x : hp.Draw f X) (y : hp.Draw g Y)
    (h : ∀ v, |f v - g v| ≤ q.δ d * (d.N * max (|v.1|-q.C) 0 + 4*|v.1|)) :
    Capped (X.d Y) (10*room d q K) := by
  have speed : Funds hp.plane.law (fun v => (4 * |v.1|)^2) (4^2 * K^2) := by
    simpa only [mul_pow, sq_abs] using hp.speed_fund.scale (sq_nonneg 4)
  have cost := hp.distance_of_tail x.pl y.pl q.clip d.N (fun v => 4 * |v.1|) speed
    (fun v => by
      rw [add_comm (4 * |v.1|)]
      exact h v)
  rw [div_eq_mul_inv, ← Strip.tail] at cost
  have bound : (q.δ d)^2 * (2 * (4^2 * K^2 + (d.N:ℝ)^2 * (2 * (K*q.tail)^2))) ≤
      (10 * room d q K)^2 := by
    have := q.clip
    have := q.tail_pos
    apply sub_nonneg.mp
    unfold room
    ring_nf
    positivity
  have s := (Capped.st (x.seen.D y.seen)).mono (cost.trans bound)
  xrtrop +cash only [s,(room_bounds d q hp.one).1]

end Fit
