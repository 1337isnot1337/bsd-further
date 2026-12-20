/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.EC.Cos
public import OAI.NumberTheory.RankCircuits.EC.BuildEnv

/-!
# Matching a short input with an environment

The rank test supplies a nonempty family on the given curve.
-/

public section

namespace OAI.NumberTheory.RankCircuits.EC
namespace Existence

variable {a b : ℤ}

lemma positive (hd : 4*a^3 + 27*b^2 ≠ 0) {r} (hr : 0 < r)
    (P : Fin r → Points a b ℚ) (hP : LinearIndependent ℤ P) :
    ∃ E : Env, E.Matches (shortCurve a b) r := by
  obtain ⟨T,h⟩ := exists_fits hd
  let M := h.model
  let D := standard.curve (F:=ℚ) (smooth_char_zero hd)
  let i := algebraMap ℚ ℂ
  let s := (D.map M.curve i).comp (Steps.combine P)
  have inj : Function.Injective s :=
    (D.map_injective ..).comp (Steps.injective hP)
  have rat x : M.Rational (s x) := by
    intro g
    unfold s
    rw [AddMonoidHom.comp_apply]
    apply M.curve.ext (by simp)
    · rw [Model.curve_x,M.auto_x,← M.curve_x,D.x_map M.curve]
      exact map_ratCast ..
    · rw [Model.curve_y,M.auto_y,← M.curve_y,D.y_map M.curve]
      exact map_ratCast ..
  obtain ⟨E,ha,hb,rank⟩ := Model.env hr inj rat
  refine ⟨E,rank.symm,fun p hp => ?_⟩
  rw [(E.clean_good p hp).hasse_cos,Model.tr,show E.a = a from ha,show E.b = b from hb]

end Existence

/-- The environment existence theorem. -/
theorem existence : Existence := by
  intro W hw
  obtain ⟨a, b, rfl⟩ : ∃ a b, W = shortCurve a b :=
    ⟨W.a₄, W.a₆, by ext <;> simp [shortCurve, hw.1, hw.2.1, hw.2.2.1]⟩
  have hd := hw.2.2.2
  rw [shortCurve_delta] at hd
  have nd := right_ne_zero_of_mul hd
  exact fun _ hp P h => Existence.positive nd hp P h

end OAI.NumberTheory.RankCircuits.EC
