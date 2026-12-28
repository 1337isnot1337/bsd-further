/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA

/-- Mean value bound with a witness. If `2 * d` is a slope of `f` up to a square error,
then the change of `f` over `[a,b]` is at most `2 * (b-a)` times a value of `d`.
Take `t` where `d` is largest; then `f x - 2 * x * d t` cannot increase. -/
theorem NSA.Scale.exists_slope {g : Scale} {a b : g.R} (hab : a ≤ b) {f d : g.R → g.R}
    (hf : Legal f) (hd : Legal d) (c : g.R)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y ≤ f x + 2 * (y-x) * d x + c * (y-x)^2) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ f b ≤ f a + 2 * (b-a) * d t := by
  obtain ⟨t,_,hi⟩ := (Scale.covered_Icc (fun _ : fixed Unit => a) (fun _ => b)
    (by legal) (by legal) (fun _ => hab)).max (fun _ s => d s) (by legal)
  refine ⟨t (std ()),(t (std ())).property.1,(t (std ())).property.2,?_⟩
  have key := Scale.mean_value_sq hab (fun x => f x - 2 * x * d (t (std ()))) (by legal) c (by
    intro x y hx hxy hy
    cash only [h x y hx hxy hy,
      mul_le_mul_of_nonneg_left (hi (std ()) ⟨x,hx,hxy.trans hy⟩) (sub_nonneg.mpr hxy)])
  cash only [key]

namespace Arena.Pt

variable {g : Scale} {A B : Arena g} {V : A.Obj} {U : B.Obj}
    (X Y : V.Pt) (Z W : U.Pt)

/-- Weighted tail mean value. The one-sided statement with witness
is convenient for through-scale estimates. -/
theorem exists_tail_change_le_weights {a b c d : g.R}
    (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ t, a ≤ t ∧ t ≤ b ∧
      c * (X.tail Y b ^ 2 - X.tail Y a ^ 2) ≤
        d * (Z.tail W b ^ 2 - Z.tail W a ^ 2) + 2 * (b-a) * (c * X.owe Y t - d * Z.owe W t) := by
  obtain ⟨t,l,u,e⟩ := Scale.exists_slope hab
    (f := fun t => c * X.tail Y t ^ 2 - d * Z.tail W t ^ 2)
    (d := fun t => c * X.owe Y t - d * Z.owe W t) (by legal) (by legal) (c * V.mass) (by
      intro x y _ _ _
      cash only [mul_le_mul_of_nonneg_left (X.tail_sq_upper Y x y) hc,
        mul_le_mul_of_nonneg_left (Z.tail_sq_lower W x y) hd])
  exact ⟨t,l,u,by cash only [e]⟩

/-- Single squared tail via lower anchor shift where the left tail is zero. -/
theorem exists_tail_sq_le_weights {a b c d : g.R}
    (hab : a ≤ b) (ha : X.tail Y a = 0) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ t, a ≤ t ∧ t ≤ b ∧
      c * X.tail Y b ^ 2 ≤
        d * Z.tail W b ^ 2 + 2 * (b-a) * (c * X.owe Y t - d * Z.owe W t) := by
  obtain ⟨t,l,u,e⟩ := exists_tail_change_le_weights X Y Z W hab hc hd
  rw [ha] at e
  exact ⟨t,l,u,by cash⟩

theorem tail_sq_le_of_owe_le_mul {c : g.R} (hc : 0 ≤ c) (b : g.R)
    (h : ∀ t, t ≤ b → X.owe Y t ≤ c * Z.owe W t) :
    X.tail Y b ^ 2 ≤ c * Z.tail W b ^ 2 := by
  obtain ⟨r,_,hr⟩ := X.exists_box
  obtain ⟨s,_,hs⟩ := Y.exists_box
  let a := min b (-r-s)
  have le : a ≤ b := min_le_left ..
  obtain ⟨t,_,ht,p⟩ := exists_tail_sq_le_weights X Y Z W le
    (hr.tail_zero hs (by cash)) zero_le_one hc
  cash -zeta only [p,h t ht,le]

theorem d_sq_le_of_owe_le_mul {c : g.R} (hc : 0 ≤ c)
    (h : ∀ t, t ≤ 0 → X.owe Y t ≤ c * Z.owe W t)
    (k : ∀ t, t ≤ 0 → Y.owe X t ≤ c * W.owe Z t) :
    X.d Y ^ 2 ≤ c * Z.d W ^ 2 := by
  have l := X.tail_sum Y 0
  have u := Z.tail_sum W 0
  simp only [neg_zero,shift_zero] at l u
  rw [← l,← u,mul_add]
  exact add_le_add (tail_sq_le_of_owe_le_mul X Y Z W hc 0 h)
    (tail_sq_le_of_owe_le_mul Y X W Z hc 0 k)

end Arena.Pt
end OAI.NumberTheory.RankCircuits
