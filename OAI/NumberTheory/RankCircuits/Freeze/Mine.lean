/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Envelope
public import OAI.NumberTheory.RankCircuits.NSA.ShadowPart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth
open Arena St

variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Mine

theorem D_close (L : Envelope V) {X X' : V.Pt} (h : X.d X' ≺ 1) (k : L.D X ≼ 1) :
    L.D X =ₐ[2] L.D X' := by
  trop [L.abs_D_sub X X', L.radius_triangle X X']

/-- Rigidity on a segment. -/
theorem near_seg {X Y Z : V.Pt} {t w : ℝ}
    (p : 0 ≤ t) (q : t ≤ 1) (h : HasSt (X.d Y ^ 2) w)
    (i : HasSt (X.d Z ^ 2) (t^2*w)) (j : HasSt (Y.d Z ^ 2) ((1-t)^2*w)) :
    Z.d (X.seg Y (g.ofReal t)) ≺ 1 := by
  have s : (1-t)*(t^2*w) + t*((1-t)^2*w) - t*(1-t)*w = 0 := by ring
  shadow_part g.R [i,j,h] at s
  shadow_part g.R at p
  shadow_part g.R at q
  rw [Z.d_comm]
  trop only [s, X.d_seg_sq Y Z p q]

/-- Weight the diagonal bound by completing the square in the two opposite side lengths. -/
private theorem weighted_quad (X Y Z U : V.Pt) {a : g.R} (ha : 0 < a) :
    a * U.d Y ^ 2 + a * X.d Z ^ 2 ≤
      a ^ 2 * X.d Y ^ 2 + a * Z.d Y ^ 2 + a * X.d U ^ 2 + Z.d U ^ 2 := by
  have quad := X.d_quad Y U Z
  rw [Y.d_comm U, Y.d_comm Z, U.d_comm Z] at quad
  linear_combination a * quad + sq_nonneg (a * X.d Y - Z.d U)

variable [A.BoxCompact]
variable {t : ℝ} {X Y Z : V.Pt} {L : Loss V}

/-- Test the envelope at a fraction r of the way from X to F. -/
private theorem envelope_variation (L : Loss V) (X Y Z F : V.Pt) {a r : g.R}
    (ha : 0 < a) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    2 * a * L.envelope.D Y + a * X.d Z ^ 2 ≤
      X.d Y ^ 2 * a ^ 2 + a * Z.d Y ^ 2 + 2 * a * (1 - r) * L X + X.d Z ^ 2 +
        r * (2 * a * L F + Z.d F ^ 2 - X.d Z ^ 2 - X.d F ^ 2 +
          (1 + a) * X.d F ^ 2 * r) := by
  have quad := weighted_quad X Y Z (X.seg F r) ha
  rw [X.d_comm (X.seg F r), X.d_seg_start F hr hr', Z.d_comm (X.seg F r)] at quad
  have d := X.d_seg_sq F Z hr hr'
  rw [F.d_comm Z] at d
  linear_combination 2 * a * L.envelope_le Y (X.seg F r) + quad +
    2 * a * L.convex X F hr hr' + d

theorem gradient (p : 0 < t)
    (i : HasSt (X.d Y ^ 2) 3)
    (j : HasSt (X.d Z ^ 2) (t^2*3))
    (k : HasSt (Z.d Y ^ 2) ((1-t)^2*3))
    (h : 5/2 ≤ₐ[2] L.envelope.D Y)
    (u : L X ≤ₐ[2] 1)
    (F : V.Pt) (f : X.d F ≼ 1) :
    g.ofReal t ^ 2 * 3 + X.d F ^ 2 - Z.d F ^ 2 ≤ₐ[2]
      g.ofReal t * (2*(L F - 1)) := by
  have xf : X.d F ^ 2 ≼ 1 := by trop
  have zf : Z.d F ^ 2 ≼ 1 := by trop [Z.d_triangle X F, Z.d_comm X, j.bdd]
  -- A counterexample must have finite loss, so it admits a standard part.
  by_contra bad
  have lf : L F ≼ 1 := by
    shadow_part g.R at p
    have lt := lt_of_not_ge (fun le => bad (.of_le le))
    trop
  have lx : L X ≼ 1 := by trop
  have cost : L.envelope.D Y ≼ 1 := by trop [L.envelope_le Y X, i.bdd]
  have lower : 5 / 2 ≤ sts (L.envelope.D Y) := by
    shadow_part g.R [cost]
    exact h
  have upper : sts (L X) ≤ 1 := by
    shadow_part g.R [lx]
    exact u
  -- Take standard parts before letting the step size tend to zero.
  have result : t ^ 2 * 3 + sts (X.d F ^ 2) - sts (Z.d F ^ 2) ≤ t * (2 * (sts (L F) - 1)) := by
    refine le_by_small ((1 + t) * sts (X.d F ^ 2)) fun r hr hr' => ?_
    have v : 2 * t * sts (L.envelope.D Y) + t * (t ^ 2 * 3) ≤
        3 * t ^ 2 + t * ((1 - t) ^ 2 * 3) + 2 * t * (1 - r) * sts (L X) + t ^ 2 * 3 +
          r * (2 * t * sts (L F) + sts (Z.d F ^ 2) - t ^ 2 * 3 - sts (X.d F ^ 2) +
            (1 + t) * sts (X.d F ^ 2) * r) := by
      shadow_part g.R [i, j, k, xf, zf, lx, lf, cost]
      shadow_part g.R at p
      shadow_part g.R at hr
      shadow_part g.R at hr'
      exact .of_le (envelope_variation L X Y Z F p hr.le hr'.le)
    -- The terms independent of r cancel at the given envelope and loss bounds.
    apply le_of_mul_le_mul_left _ hr
    have nonneg := sub_nonneg.mpr hr'.le
    linear_combination v + 2 * t * lower + 2 * t * (1 - r) * upper
  shadow_part g.R [xf, zf, lf] at result
  exact bad result

end Mine
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
