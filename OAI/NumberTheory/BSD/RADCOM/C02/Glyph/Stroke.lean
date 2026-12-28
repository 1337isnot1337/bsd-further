/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Ore
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Icon
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsTensor

/-! # Reading literal blocks, and the ring laws -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph
open OAI.NumberTheory.HeckeWeil AR G
open Sheet Filter
open scoped Topology

namespace Stencil
open Glyph
open scoped Classical

variable {W : Coh} {F : NF} (S : Stencil W F)
variable {I J L : Slots} {n : ℕ}

variable [W.Strict]

lemma stamped (A : Bar n) :
    ∃ f, (f :ₒ S.X n ⟶ S.X n) ∧ (Ore F A → ∀ (d : Code F .two n) x, d.src = Bool.not →
      Represents d true false A → S.Holds d x → x true = f (x false)) := by
  by_cases h : Ore F A
  · obtain ⟨c,cs,cp⟩ := h.two
    obtain ⟨f,hf,fp⟩ := S.arrow_exists c cs
    refine ⟨f, hf, fun _ d x ds dp hx => fp _ (hx.imply ?_)⟩
    filter_upwards [dp.brick_eq cp] with D e z
    rw [solution_two ds, solution_two cs, e]
    exact id
  · exact ⟨(S.X n).id, ⟨by simp, by simp⟩, fun a => (h a).elim⟩

/-- Realized component, on single inputs. -/
def stroke (A : Bar n) : W.G.Arr := (S.stamped A).choose

lemma stroke_on (A : Bar n) : S.stroke A :ₒ S.X n ⟶ S.X n :=
  (S.stamped A).choose_spec.1

variable {S} {c : Code F I n} {x : I → W.G.El}

lemma Holds.two {d : Code F .two n} {x : Bool → W.G.El} {A : Bar n} (hx : S.Holds d x)
    (hs : d.src = Bool.not) (a : Ore F A) (p : Represents d true false A) :
    x true = S.stroke A (x false) :=
  (S.stamped A).choose_spec.2 a d x hs p hx

variable (S) {A B C : Bar n}

lemma stroke_zero (n) : S.stroke (0 : Bar n) = (S.X n).zero (S.X n) := by
  refine (S.stroke_on _).ext ⟨by simp, by simp⟩ (fun x hx => ?_)
  obtain ⟨z,hz,e⟩ := S.solve (axes F .two n Bool.not) fun _ => hx
  rw [← e false rfl, ← hz.two rfl Ore.zero (represents_axes ..), hz.axes_elim true rfl]
  simp

lemma stroke_braid {m k} (h : n + m = k) :
    S.stroke (braid h) = (S.X n).swap (S.X m) := by
  obtain ⟨c,hc,p⟩ := braid_code F h
  have hs : (S.X n).swap (S.X m) :ₒ S.X k ⟶ S.X k := by
    subst k
    constructor
    · simp [S.X_join]
    · rw [Nat.add_comm]; simp [S.X_join]
  refine (S.stroke_on _).ext hs fun x hx => ?_
  have q : S.Holds c (fun b => if b then ((S.X n).swap (S.X m)) x else x) := by
    refine ⟨fun b => ?_, S.swap hc x hx⟩
    split
    · exact hs.tgt ▸ Arr.apply_mem _ x
    · exact hx
  exact (q.two hc.src (Ore.braid h) p).symm

lemma stroke_one (n) : S.stroke (1 : Bar n) = (S.X n).id := by
  rw [← braid_right n, S.stroke_braid, S.X_zero]
  simp

variable {S}

/-- Matrices that solve a code literally also solve it after realization. -/
lemma Holds.column {A : I → I → Bar n} {M : I → Bar n} (a : ∀ i, Ore F (M i))
    (p : ∀ i j, c.src i = false → c.src j → Represents c i j (A i j))
    (h : ∀ i, c.src i = false → M i = ∑ j, if c.src j then A i j * M j else 0)
    {x} (hx : x ∈ (S.X n).full) : S.Holds c (fun i => S.stroke (M i) x) := by
  let O := Slots.of (Option I)
  let N : O → Bar n := fun k => k.elim 0 M
  obtain ⟨u,us,r⟩ := lift_bar (F := F) (I := O) Option.isNone (fun k _ => N k) fun k _ => by
    cases k; exacts [Ore.zero, a _]
  replace r i : Represents u (some i) none (M i) := r (some i) none rfl rfl
  have lit {D} {z : O → Vec n D F} (hz : Solution u z) i :
      z (some i) = (brick u D (some i) none).mulVec (z none) := by
    rw [hz _ (by simp [us]), Fintype.sum_eq_single none]
    intro k hk
    rw [brick_to (by cases k <;> simp_all), Matrix.zero_mulVec]
  obtain ⟨y,hy,e⟩ := S.solve u fun _ => hx
  have ys i : y (some i) = S.stroke (M i) x := by
    obtain ⟨d,ds,dp⟩ := (a i).two
    have q := hy.pull (d := d) (f := fun b => if b then some i else none)
      (by rintro (_|_) (_|_) <;> simp) (by
        filter_upwards [(r i).brick_eq dp] with D o z hz
        rw [solution_two ds, ← o]
        exact lit hz i)
    rw [← e none (by simp [us])]
    exact q.two ds (a i) dp
  simp_rw [← ys]
  refine hy.pull (Option.some_injective I) ?_
  filter_upwards [eventually_all.mpr r, eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_imp_distrib_left.mpr fun hi => eventually_imp_distrib_left.mpr (p i j hi)]
    with D u' c' z hz i hi
  have eq : brick u D (some i) none = ∑ j, brick c D i j * brick u D (some j) none := by
    apply Matrix.map_injective (ι F).injective
    beta_reduce
    rw [u', h i hi, Finset.sum_apply, ← RingHom.mapMatrix_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, u', c' i j hi ‹_›]
      rfl
    · rw [brick_to (by simp_all), zero_mul, map_zero]
      rfl
  simp only [Function.comp_apply, lit hz, eq, Matrix.sum_mulVec, Matrix.mulVec_mulVec]

/-- Thus the categorical solution also satisfies slot equations. -/
lemma Holds.row (hx : S.Holds c x) (A : I → I → Bar n) (a : ∀ i j, Ore F (A i j))
    (p : ∀ i j, c.src i = false → c.src j → Represents c i j (A i j))
    (i : I) (hi : c.src i = false) :
    x i = ∑ j, if c.src j then S.stroke (A i j) (x j) else 0 := by
  let M (j i : I) : Bar n :=
    if c.src j then if c.src i then if i = j then 1 else 0 else A i j else 0
  have h := Holds.total fun j : I => Holds.column (S := S) (c := c) (M := M j)
    (fun i => by unfold M; split_ifs; exacts [Ore.one, Ore.zero, a i j, Ore.zero]) p
    (fun i hi => by
      rw [Fintype.sum_eq_single j fun k hk => by simp +contextual [M,hk]]
      by_cases hj : c.src j <;> simp [M,hi,hj]) (hx.mem j)
  rw [congrFun (hx.unique h fun k hk => ?_) i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : c.src j <;> simp [M,hi,hj,S.stroke_zero]
  · rw [Fintype.sum_eq_single k]
    · simp [M,hk,S.stroke_one,Ob.id_apply (hx.mem k)]
    · intro j hj
      by_cases h : c.src j <;> simp [M,h,hk,hj.symm,S.stroke_zero]

variable (S)

/-- A row times a column: the source for sums, products and matrix composition. -/
lemma stroke_dot {L : Slots} {A B : L → Bar n} (a : ∀ l, Ore F (A l)) (b : ∀ l, Ore F (B l))
    {x} (hx : x ∈ (S.X n).full) :
    S.stroke (∑ l, A l * B l) x = ∑ l, S.stroke (A l) (S.stroke (B l) x) := by
  let N (j : Option L) : Bar n := j.elim 0 A
  have o j : Ore F (N j) := by cases j; exacts [Ore.zero, a _]
  obtain ⟨c,cs,p⟩ := lift_bar (I := .of (Option L)) Option.isSome (fun _ => N) fun _ => o
  rw [← cs] at p
  have h := Holds.column (S := S) (c := c) (M := fun j => j.elim (∑ l, A l * B l) B)
    (by rintro (_|_); exacts [Ore.sum _ _ fun l => (a l).mul (b l), b _]) p
    (by rintro (_|_) <;> simp [cs,N]) hx
  simpa [cs,N] using h.row _ (fun _ => o) p none (by simp [cs])

lemma stroke_mul (a : Ore F A) (b : Ore F B) :
    S.stroke (A * B) = S.stroke A ⊚ S.stroke B :=
  (S.stroke_on _).ext ((S.stroke_on A).comp (S.stroke_on B)) fun x hx => by
    simpa using S.stroke_dot (L := .of Unit) (fun _ => a) (fun _ => b) hx

lemma stroke_add (a : Ore F A) (b : Ore F B) :
    S.stroke (A + B) = S.stroke A + S.stroke B := by
  refine (S.stroke_on _).ext (by simpa using S.stroke_on A) fun x hx => ?_
  rw [Arr.add_apply ((S.stroke_on A).par (S.stroke_on B))]
  simpa [S.stroke_one, Ob.id_apply hx] using S.stroke_dot (L := .two)
    (A := fun i : Bool => if i then A else B) (B := 1)
    (by rintro (_|_); exacts [b, a]) (fun _ => Ore.one) hx

/-! ## Right cylinder, then tensor -/

variable {m k : ℕ}

lemma stroke_cyl (h : n + m = k) (a : Ore F A) :
    S.stroke (kron h A 1) = S.stroke A * (S.X m).id := by
  obtain ⟨d,hs,p⟩ := a.two
  obtain ⟨u,cy,pu⟩ := p.cyl h
  let M (b : Bool) : Bar n := if b then A else 1
  let f (b : Slots.two) := S.stroke (M b)
  let s := S.cols n Slots.two
  have hf b : f b :ₒ S.X n ⟶ s.part b := S.stroke_on _
  let g := s.lift (S.X n) f
  have im : g.im ≤ S.cut d := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Arr.mem_im.mp hy
    unfold g
    rw [s.lift_apply hf]
    have hx' : x ∈ (S.X n).full := by simpa [g] using hx
    refine (Holds.column (c := d) (M := M) (A := fun _ _ => A) ?_ ?_ ?_ hx').pack
    · rintro (_|_); exacts [Ore.one, a]
    · rintro (_|_) (_|_) <;> simp [hs,p]
    · rintro (_|_) <;> simp [hs,M]
  let w := (S.X n).tensorJoinRight (S.X m) Slots.two ⊚ (g * (S.X m).id)
  have iw : w.im ≤ S.cut u := by
    rw [S.cyl cy]
    unfold w
    rw [Arr.im_comp, Arr.im_mul, Ob.im_id]
    exact Arr.map_mono _ (mul_le_mul' im le_rfl)
  have e : S.X k = S.X n * S.X m := by rw [← h, S.X_join]
  have pw b : (S.cols k Slots.two).pr b ⊚ w = f b * (S.X m).id := by
    unfold w cols
    rw [e, ← Arr.comp_assoc, Ob.pr_tensorJoinRight, ← Arr.comp_mul_comp,
      Arr.id_comp]
    · rw [← s.pr_lift hf]
    · simp
    · simp [g,s,cols]
    · simp
  refine (S.stroke_on _).ext ?_ fun x hx => ?_
  · rw [e]
    exact (S.stroke_on _).mul (by simp)
  have y := (S.holds_of_cut (iw (w.apply_mem_im x))).two (cy.src.trans hs)
    (Ore.kron h a Ore.one) pu
  rw [← Arr.comp_apply, pw, ← Arr.comp_apply (g := (S.cols k Slots.two).pr false), pw,
    show f false = (S.X n).id from S.stroke_one n, ← Ob.id_mul, ← e, Ob.id_apply hx] at y
  exact y.symm

lemma stroke_kron (h : n + m = k) {B : Bar m} (a : Ore F A) (b : Ore F B) :
    S.stroke (kron h A B) = S.stroke A * S.stroke B := by
  have h' : m + n = k := by omega
  have left : S.stroke (kron h 1 B) = (S.X n).id * S.stroke B := by
    apply (Ob.mono_swap (S.X n) (S.X m)).cancel
    · rw [(S.stroke_on _).tgt, ← h, S.X_join, Ob.src_swap]
    · simp [(S.stroke_on B).tgt]
    have e := congrArg S.stroke (braid_kron h h' 1 B)
    rw [S.stroke_mul (Ore.braid _) (Ore.kron _ Ore.one b),
      S.stroke_mul (Ore.kron _ b Ore.one) (Ore.braid _), S.stroke_braid,
      S.stroke_cyl _ b] at e
    exact e.trans (Ob.swap_nat_on (by simp) (S.stroke_on B)).symm
  have t := kron_mul h A 1 1 B
  rw [mul_one, one_mul] at t
  rw [← t, S.stroke_mul (Ore.kron _ a Ore.one) (Ore.kron _ Ore.one b),
    S.stroke_cyl _ a, left, ← Arr.comp_mul_comp, Arr.comp_id, Arr.id_comp] <;>
    simp [(S.stroke_on A).src, (S.stroke_on B).tgt]

end Stencil
end OAI.NumberTheory.BSD.RADCOM.Graph
