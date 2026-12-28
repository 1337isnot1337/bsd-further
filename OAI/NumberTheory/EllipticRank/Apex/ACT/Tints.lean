/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Windows

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT.Grid
variable {G : Grouping A} {s : Spec ι} {B : Block G}
variable (L : Grid s B)

variable (a : L.Key)

def column (i : Fin L.l) := L.col (fun k => Ink.left (a k), i)
def line (r : Fin L.m) := L.row (fun k => Ink.right (a k), r)

def sx (j : B.J) (p : Mom ι) := ∑ k : s.axes, Ink.score (a k) (B.w k) (p k - B.C j k)

def sy (p : Mom ι) :=
  ∑ k : s.axes, (Ink.slope (Ink.right (a k)) (B.w k) * (p k - B.D k) + Ink.fee (a k) (B.w k))

def sz (j : B.J) (p : Mom ι) :=
  ∑ k : s.axes, Ink.slope (Ink.right (a k)) (B.w k) * (p k - (B.C j k + B.D k))

lemma sx_cont (j) : Continuous (L.sx a j) := by
  unfold sx Ink.score tangent
  fun_prop

lemma sy_cont : Continuous (L.sy a) := by unfold sy; fun_prop

lemma sz_cont (j) : Continuous (L.sz a j) := by unfold sz; fun_prop

lemma add_score (j p q) :
    L.sx a j p + L.sy a q = L.sz a j (p+q) := by
  rw [sx,sy,sz,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Ink.score_eq, Pi.add_apply]
  ring

variable {L a}

/-- Column and row agreement give left-label and right-label agreement
respectively. Thus Z score uses slopes from Y and X score selects
X color against Y color. When tied, Z color is then pinned by geometry
and right label. -/
lemma Good.select (g : L.Good) {b c : L.Key} {j : B.J}
    {i i' : Fin L.l} {r r' : Fin L.m}
    (e : L.column a i = L.column b i') (f : L.line b r = L.line c r')
    {p q} (hp : p ∈ L.X a j) (hq : q ∈ L.Y b) (hz : p+q ∈ L.Z c j)
    (h : L.sx a j p + L.sy b q ≤ L.sz c j (p+q)) :
    a = c ∧ b = c ∧ i = i' ∧ r = r' := by
  obtain ⟨e1,e2⟩ := Prod.mk.inj (L.col.injective e)
  obtain ⟨f1,f2⟩ := Prod.mk.inj (L.row.injective f)
  have row : L.sz b j (p+q) = L.sz c j (p+q) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have label : Ink.right (b k) = Ink.right (c k) := congrFun f1 k
    rw [label]
  rw [← row, ← L.add_score b j, add_le_add_iff_right] at h
  have ab : a = b := by
    have pick (k : s.axes) := Ink.select (congrFun e1 k) (g.x_pin hp k)
    have tie : L.sx b j p = L.sx a j p :=
      le_antisymm (Finset.sum_le_sum fun k _ => (pick k).1) h
    funext k
    apply (pick k).2
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ => (pick i).1)).mp tie k (Finset.mem_univ _)
  subst a
  have bc : b = c := by
    funext k
    exact Ink.right_ext (congrFun f1 k)
      (knot_unique (g.z_pin (add hp hq) k) (g.z_pin hz k).le)
  exact ⟨bc,bc,e2,f2⟩

end ACT.Grid
end OAI.NumberTheory.EllipticRank.Apex
