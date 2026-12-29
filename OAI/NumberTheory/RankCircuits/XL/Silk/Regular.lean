/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Pair
public import OAI.NumberTheory.RankCircuits.XL.Silk.Krull

/-! # Regular case -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {K R I J M N m : Span F} {x y z f g : F} {n : ℕ}
variable {V : Set (AbsoluteValue F ℝ)} {v : AbsoluteValue F ℝ}

namespace Local

/-- In a two-parameter ring, two parts of a saturated module that are
independent mod the maximal ideal have zero intersection. -/
private lemma transverse (l : Local R m) (gen : m = R * (⌜x⌝ + ⌜y⌝))
    (h : Noeth R J) (le : J ≤ frac R)
    (sat : ∀ a ∈ frac R, ⌜a⌝ * m ≤ J → a ∈ J)
    (o : Over R M) (u : M ≤ J) (p : Over R N) (w : N ≤ J)
    (e : M ⊓ (N + m*J) ≤ m*M) (f' : N ⊓ (M + m*J) ≤ m*N) :
    M ⊓ N = 0 := by
  have shift {M N : Span F} (o' : Over R M) (_ : M ≤ J)
      (p' : Over R N) (_ : N ≤ J)
      (_ : M ⊓ (N + m*J) ≤ m*M) (_ : N ⊓ (M + m*J) ≤ m*N) :
      M ⊓ N ≤ ⌜x⌝ * M := by
    clear o u p w e f'
    let T := M ⊓ (N + ⌜x⌝ * J)
    have small : FG R T := h.small (by silk) (by silk)
    refine le_trans (by silk) (l.nak small (by silk) ?_)
    by_cases ny : y = 0
    · silk
    intro a ha
    obtain ⟨b,hb,_⟩ := Span.mem_add_iff.mp (Span.mem_inf.mp ha).2
    have a₀ : a ∈ ⌜y⌝ * M + ⌜x⌝ * M := by silk
    have b₀ : b ∈ ⌜y⌝ * N + ⌜x⌝ * N := by silk
    obtain ⟨_,ga,da⟩ := Span.mem_add_iff.mp a₀
    obtain ⟨_,gb,db⟩ := Span.mem_add_iff.mp b₀
    obtain ⟨c,hc,rfl⟩ := mem_atom_mul.mp ga
    obtain ⟨d,hd,rfl⟩ := mem_atom_mul.mp gb
    have rel : y * (c-d) ∈ ⌜x⌝ * J := by
      rw [mul_sub]
      silk [a-y*d]
    obtain ⟨t,ht,et⟩ := mem_atom_mul.mp rel
    have g : t/y ∈ J := by
      refine sat _ (by silk [l.box.safe_frac,l.box.le_frac]) ?_
      silk
    silk
  apply l.nak_zero (h.small (by silk) (by silk))
  silk [shift o u p w e f', shift p w o u f' e, x⁻¹]

lemma principal (l : Local R m) (gen : m = R * (⌜x⌝ + ⌜y⌝))
    (h : Noeth R J) (le : J ≤ frac R)
    (sat : ∀ a ∈ frac R, ⌜a⌝ * m ≤ J → a ∈ J) :
    ∃ a ∈ J, J = R * ⌜a⌝ := by
  by_cases trivial : J ≤ m*J
  · exact ⟨0,by silk,by silk [l.nak_zero h.fg trivial]⟩
  obtain ⟨a,ha,na⟩ := SetLike.not_le_iff_exists.mp trivial
  let M := R * ⌜a⌝
  refine ⟨a,ha,le_antisymm (l.nak h.fg (show Over R M by silk) ?_) (by silk)⟩
  by_contra fail
  obtain ⟨b,hb,nb⟩ := SetLike.not_le_iff_exists.mp fail
  let N := R * ⌜b⌝
  have e : N ⊓ (M + m*J) ≤ m*N := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_mul_atom.mp (Span.mem_inf.mp hz).1
    silk [d⁻¹]
  have g : M ⊓ (N + m*J) ≤ m*M := by
    intro z hz
    obtain ⟨t,_,_⟩ := Span.mem_add_iff.mp (Span.mem_inf.mp hz).2
    obtain ⟨d,hd,rfl⟩ := mem_mul_atom.mp (Span.mem_inf.mp hz).1
    silk [d⁻¹]
  have disj := l.transverse gen h le sat (by silk) (by silk) (by silk) (by silk) g e
  obtain ⟨d,_,_,_⟩ := l.box.mem_frac.mp
    (show a/b ∈ frac R by silk [l.box.safe_frac])
  silk [d*a]

end Local

/-- The colon of a span of fractions is saturated at the maximal ideal.
At each cut we can cancel an element of the maximal ideal of value one. -/
private lemma Sheet.saturate_colon (s : Sheet V K R m) (le : M ≤ frac R)
    (ha : x ∈ frac R) (h : ⌜x⌝ * m ≤ R / M) : x ∈ R / M := by
  refine Span.mem_div.mpr fun y hy => ?_
  have mem := s.cuts.box.safe_frac.box.mul_mem ha (le hy)
  refine s.cuts.mem.mpr ⟨s.cuts.field ▸ mem, fun v hv => ?_⟩
  obtain ⟨z, hz, vz⟩ := s.below v hv
  have xz := h (Span.mul_mem (mem_atom x) hz)
  have bound := s.cuts.bound hv (Span.mem_div.mp xz hy)
  rwa [mul_right_comm x z y, map_mul, vz, mul_one] at bound

lemma Sheet.regular (s : Sheet V K R m) (gen : m = R * (⌜x⌝ + ⌜y⌝))
    (hn : 0 < n) (r : CutRoot V K n f) : Cartier K R n f := by
  obtain ⟨t, ht, nt, integral⟩ := s.cuts.twist_integral hn r.mem
  have tk := s.cuts.le ht
  refine Cartier.untwist s.cuts.safe tk ?_
  obtain ⟨_, pair⟩ := s.cuts.pair s.noeth hn (r.twist s.cuts.safe nt tk) integral
  -- A generator of the denominator ideal clears the pair without a further multiplier.
  have p := pair.pocket
  obtain ⟨a, ha, eq⟩ := s.point.principal gen (s.noeth.sub p.over p.le)
    (p.le.trans pair.box.le_frac) (fun _ => s.saturate_colon pair.le_frac)
  apply pair.cartier_of_pay s.point s.cuts.safe s.cuts.le ha
  apply pair.detect s.point.prime pair.box.one_mem (mt Span.one_le.mpr s.point.proper)
  rw [eq, atom_one, one_mul, mul_comm]

end OAI.NumberTheory.RankCircuits.XL.Silk
