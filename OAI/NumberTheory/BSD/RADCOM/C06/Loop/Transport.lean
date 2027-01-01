/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.Orthogonal
public import OAI.NumberTheory.BSD.RADCOM.C06.Loop.Path
public import OAI.NumberTheory.BSD.RADCOM.ST.QGroup
import OAI.NumberTheory.GramExtension
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.Loop

open Color Moves

abbrev Gauge := ℍ ≃ₗᵢ[ℝ] ℍ

variable {α : Type*} [Moves α] {t : List α → ℝ} {S T U : Token α}

namespace Token

def Anchor (S : Token α) (x : α) : Prop :=
  x = S.i ∨ x = rv S.i ∨ x = S.b ∨ x = rv S.b ∨ x = S.x ∨ x = rv S.x

/-- The nonzero J coordinate of the second anchor determines the coefficients
of both the anchor and its left translate by i. -/
theorem Live.anchor_coords (h : S.Live t) (q : ℍ) :
    ∃ x y z u : ℝ, x • (1 : ℍ) + (y • S.val t S.b +
      (z • qi + u • (qi * S.val t S.b))) = q := by
  let β := S.val t S.b
  let y := q.imJ / β.imJ
  let u := q.imK / β.imJ
  refine ⟨q.re - y * β.re + u * β.imI, y, q.imI - y * β.imI - u * β.re, u, ?_⟩
  ext
  · simp [β]
    ring
  · simp [β]
  · simp [h.b_normed.2, y, β, h.b_pos.ne']
  · simp [h.b_normed.2, u, β, h.b_pos.ne']

private theorem Live.four_span (h : S.Live t) (P : ℍ → Prop)
    (one : P 1) (b : P (S.val t S.b)) (i : P qi) (ib : P (qi * S.val t S.b))
    (add : ∀ {x y}, P x → P y → P (x + y)) (smul : ∀ (c : ℝ) {x}, P x → P (c • x))
    (q : ℍ) : P q := by
  obtain ⟨x, y, z, u, rfl⟩ := h.anchor_coords q
  exact add (smul x one) (add (smul y b) (add (smul z i) (smul u ib)))

/-- Quaternion induction on anchor paths. -/
theorem Live.span
    (h : S.Live t)
    (b a : Color) (P : ℍ → Prop) (path : ∀ w, Walk b w a → (∀ x ∈ w, S.Anchor x) → P (S.eval t w))
    (add : ∀ {x y}, P x → P y → P (x + y)) (smul : ∀ (c : ℝ) {x}, P x → P (c • x))
    (q : ℍ)
    : P q := by
  have m (w) (hw : Walk M w M) (ha : ∀ x ∈ w, S.Anchor x) : P (S.eval t w) := by
    have hp := path _ (((S.wh b).rev.append hw).append (S.wh a))
    rw [eval_append, eval_append, h.eval_rev, h.eval_hop, h.eval_hop, star_one, one_mul, mul_one]
      at hp
    apply hp
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · cases b <;> simp [hop] at hx; simp [hx, Anchor]
    · exact ha x hx
    · cases a <;> simp [hop] at hx; simp [hx, Anchor]
  refine h.four_span P ?_ ?_ ?_ ?_ add smul q
  · exact m [] (.nil M) (by simp)
  · simpa using m [S.b] S.wb (by simp [Anchor])
  · simpa [h.val_i] using m [S.i] S.wi (by simp [Anchor])
  · simpa [h.val_i] using m [S.i, S.b] (S.wi.append S.wb) (by simp [Anchor])

/-- Test against anchors by inner products. -/
theorem Live.inner_ext
    (h : S.Live t)
    (b a : Color)
    {x y : ℍ} (ht : ∀ w, Walk b w a → (∀ z ∈ w, S.Anchor z) → ⟪x, S.eval t w⟫ = ⟪y, S.eval t w⟫)
    : x = y := by
  apply ext_inner_right ℝ
  refine h.span b a _ ht ?_ ?_
  · intros; rw [inner_add_right, inner_add_right]; congr 1
  · intros; rw [real_inner_smul_right, real_inner_smul_right]; congr 1

/-- Test against anchors by traces. -/
theorem Live.re_mul_ext
    (h : S.Live t)
    (b a : Color)
    {x y : ℍ}
    (ht : ∀ w, Walk b w a → (∀ z ∈ w, S.Anchor z) → (x * S.eval t w).re = (y * S.eval t w).re)
    : x = y := by
  apply star_injective
  apply h.inner_ext b a
  intro w hw ha
  simpa only [real_inner_quat_def', star_star] using ht w hw ha

theorem Live.val_eq
    (h : S.Live t)
    (x : α) (q : ℍ)
    (ht
      : ∀ w, Walk (src x) w (tgt x) → (∀ z ∈ w, S.Anchor z) → t (x :: w) / 2 = (q * S.eval t w).re)
    : S.val t x = q := by
  apply h.re_mul_ext (src x) (tgt x)
  intro w hw ha
  rw [← eval_cons, h.eval_re (show Walk (tgt x) (x :: w) (tgt x) by simp [hw]), ht w hw ha]

/-- Four paths from E to M with values 1, b, i and i * b for a live token. -/
def anchorPath (S : Token α) : Fin 4 → {w : List α // Walk M w E}
  | 0 => ⟨[S.x], S.wx⟩
  | 1 => ⟨[S.b, S.x], S.wb.append S.wx⟩
  | 2 => ⟨[S.i, S.x], S.wi.append S.wx⟩
  | 3 => ⟨[S.i, S.b, S.x], S.wi.append (S.wb.append S.wx)⟩

theorem Live.path_span (h : S.Live t) :
    Submodule.span ℝ (Set.range fun j => S.eval t (S.anchorPath j).val) = ⊤ := by
  let V := Submodule.span ℝ (Set.range fun j => S.eval t (S.anchorPath j).val)
  have mem (j) : S.eval t (S.anchorPath j).val ∈ V := Submodule.subset_span ⟨j, rfl⟩
  apply top_unique
  intro q _
  refine h.four_span (fun x => x ∈ V) ?_ ?_ ?_ ?_ (fun {_ _} hp hq => V.add_mem hp hq)
    (fun c {_} hp => V.smul_mem c hp) q
  · simpa [anchorPath, h.val_x] using mem 0
  · simpa [anchorPath, h.val_x] using mem 1
  · simpa [anchorPath, h.val_x, h.val_i] using mem 2
  · simpa [anchorPath, h.val_x, h.val_i] using mem 3

/-- Agreement on the four anchor paths determines a gauge. -/
theorem Live.gauge_ext_four (h : S.Live t) {g g' : Gauge}
    (hx : g (S.eval t [S.x]) = g' (S.eval t [S.x]))
    (hb : g (S.eval t [S.b, S.x]) = g' (S.eval t [S.b, S.x]))
    (hi : g (S.eval t [S.i, S.x]) = g' (S.eval t [S.i, S.x]))
    (hib : g (S.eval t [S.i, S.b, S.x]) = g' (S.eval t [S.i, S.b, S.x])) :
    g = g' := by
  have eq : g.toLinearEquiv.toLinearMap = g'.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext_on_range h.path_span
    intro j
    fin_cases j
    · exact hx
    · exact hb
    · exact hi
    · exact hib
  exact LinearIsometryEquiv.ext (LinearMap.congr_fun eq)

theorem Live.gauge_ext
    (h : S.Live t) {g g' : Gauge} (ht : ∀ w, Walk M w E → g (S.eval t w) = g' (S.eval t w))
    : g = g' :=
  h.gauge_ext_four (ht _ S.wx) (ht _ (S.wb.append S.wx)) (ht _ (S.wi.append S.wx))
    (ht _ (S.wi.append (S.wb.append S.wx)))

theorem gauge_exists (h : S.Live t) (k : T.Live t)
    : ∃ g : Gauge, ∀ w, Walk M w E → g (T.eval t w) = S.eval t w := by
  let Path := {w : List α // Walk M w E}
  let x (w : Path) := T.eval t w.val
  let y (w : Path) := S.eval t w.val
  have mixed (w : Path) (j : Fin 4) :
      ⟪y w, y (T.anchorPath j)⟫ = ⟪x w, x (T.anchorPath j)⟫ := by
    have walk := (T.anchorPath j).property
    exact (h.eval_inner w.property walk).trans (k.eval_inner w.property walk).symm
  have bound (w : Path) : ‖y w‖ ≤ ‖x w‖ := by
    dsimp [x, y]
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
      h.eval_inner w.property w.property, k.eval_inner w.property w.property]
  obtain ⟨f, hf, _⟩ := (gram_extension x y T.anchorPath k.path_span).mpr ⟨mixed, bound⟩
  exact ⟨f.toLinearIsometryEquiv rfl, fun w hw => hf ⟨w, hw⟩⟩

end Token

open Classical in
/-- Transport on paths E → M, from T-values to S-values. -/
def transport (t : List α → ℝ) (S T : Token α) : Gauge :=
  if h : S.Live t ∧ T.Live t then (Token.gauge_exists h.1 h.2).choose else 1

theorem transport_eval (h : S.Live t) (k : T.Live t) {w : List α} (hw : Walk M w E)
    : transport t S T (T.eval t w) = S.eval t w := by
  rw [transport, dite_eq_left ⟨h, k⟩]
  exact (Token.gauge_exists h k).choose_spec w hw

theorem transport_mul (h : S.Live t) (k : T.Live t) (l : U.Live t)
    : transport t S T * transport t T U = transport t S U := by
  apply l.gauge_ext
  intro w hw
  change transport t S T (transport t T U (U.eval t w)) = _
  rw [transport_eval k l hw, transport_eval h k hw, transport_eval h l hw]

theorem transport_self (h : S.Live t) : transport t S S = 1 :=
  h.gauge_ext fun _ hw => transport_eval h h hw

/-! ### Borel -/

theorem Token.continuousAt_d (S : Token α) : ContinuousAt S.d t := by
  exact ((continuous_const.sub (continuous_apply _)).sqrt).continuousAt

theorem Token.Live.continuousAt_coords (h : S.Live t) (w)
    : ContinuousAt (fun t => S.coords t w) t := by
  have e (u : List α) : ContinuousAt (fun t => t u) t := (continuous_apply _).continuousAt
  apply continuousAt_qmk
  · exact (continuous_apply _).continuousAt.div_const _
  · exact (continuous_apply _).neg.continuousAt.div_const _
  all_goals
    apply ContinuousAt.div_const
    exact ((e _).sub (e _)).neg.div S.continuousAt_d h.d_pos.ne'

theorem Token.Live.continuousAt_val (h : S.Live t) (x) : ContinuousAt (fun t => S.val t x) t :=
  h.continuousAt_coords _

theorem Token.Live.continuousAt_eval (h : S.Live t) (w) : ContinuousAt (fun t => S.eval t w) t := by
  induction w with
  | nil => simp only [eval_nil]; exact continuousAt_const
  | cons x w ih =>
    simp only [eval_cons]
    exact (h.continuousAt_val x).mul ih

theorem continuousOn_transport
    : ContinuousOn (fun t => transport t S T) {t | S.Live t ∧ T.Live t} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Ortho.continuous_graph
  let L := {t | S.Live t ∧ T.Live t}
  have e (p : L × Gauge)
      : p.2 = transport p.1.val S T ↔ ∀ w, Walk M w E → p.2 (T.eval p.1 w) = S.eval p.1 w := ⟨
    fun a w hw => by rw [a, transport_eval p.1.property.1 p.1.property.2 hw],
    fun a =>
      p.1.property.2.gauge_ext fun w hw =>
        (a w hw).trans (transport_eval p.1.property.1 p.1.property.2 hw).symm
  ⟩
  change IsClosed {p : L × Gauge | p.2 = transport p.1.val S T}
  simp only [e, Set.ofPred_forall]
  refine isClosed_iInter fun w => isClosed_iInter fun _ => ?_
  have eval (U : Token α) (live : ∀ t ∈ L, U.Live t) :
      Continuous (fun p : L × Gauge => U.eval p.1.val w) := by
    have onL : ContinuousOn (fun t => U.eval t w) L :=
      fun t ht => ((live t ht).continuousAt_eval w).continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.mp onL).comp continuous_fst
  exact isClosed_eq (continuous_snd.eval (eval T fun _ ht => ht.2)) (eval S fun _ ht => ht.1)

theorem isClosed_isTrace : IsClosed {t : List α → ℝ | IsTrace t} := by
  have e (t : List α → ℝ)
      : IsTrace t
        ↔ t [] = 2 ∧ (∀ a b u v, Walk b u a → Walk a v b → t (u ++ v) = t (v ++ u))
          ∧ (∀ a u v, Walk a u a → Walk a v a → t (u ++ v) + t (u ++ rev v) = t u * t v) :=
    ⟨fun h => ⟨h.nil, @h.cyc, @h.skein⟩, fun h => ⟨h.1, h.2.1 _ _ _ _, h.2.2 _ _ _⟩⟩
  simp only [e, Set.ofPred_and, Set.ofPred_forall]
  have f (u : List α) : Continuous (fun t : List α → ℝ => t u) := continuous_apply u
  apply IsClosed.inter (isClosed_eq (f _) continuous_const)
  apply IsClosed.inter
  · repeat' apply isClosed_iInter; intro
    exact isClosed_eq (f _) (f _)
  · repeat' apply isClosed_iInter; intro
    exact isClosed_eq ((f _).add (f _)) ((f _).mul (f _))

private theorem Token.live_iff_conditions :
    S.Live t ↔ IsTrace t ∧ t [S.i] = 0 ∧ t [rv S.i, S.i] = 2 ∧ t [rv S.b, S.b] = 2 ∧
      t [rv S.x, S.x] = 2 ∧ S.τ t < 2 :=
  ⟨fun h => ⟨h.toIsTrace, h.i_re, h.i_back, h.b_back, h.x_back, h.lt⟩,
    fun ⟨g, i, hi, hb, hx, lt⟩ => ⟨g, i, hi, hb, hx, lt⟩⟩

variable [Countable α]

theorem Token.measurable_live (S : Token α) : MeasurableSet {t | S.Live t} := by
  simp only [live_iff_conditions, τ, Set.ofPred_and]
  apply MeasurableSet.inter isClosed_isTrace.measurableSet
  repeat'
    apply MeasurableSet.inter (isClosed_eq (continuous_apply _) continuous_const).measurableSet
  exact (isOpen_lt (continuous_apply _) continuous_const).measurableSet

theorem measurable_transport (S T : Token α) : Measurable (fun t => transport t S T) := by
  apply measurable_of_restrict_of_restrict_compl (S.measurable_live.inter T.measurable_live)
  · exact (continuousOn_iff_continuous_domRestrict.mp continuousOn_transport).measurable
  · have e
        : ({t | S.Live t} ∩ {t | T.Live t})ᶜ.domRestrict (fun t => transport t S T)
          = fun _ => 1 := by
      funext t
      exact dite_eq_right (show ¬(S.Live t ∧ T.Live t) from t.property)
    erw [e]
    exact measurable_const

end OAI.NumberTheory.BSD.RADCOM.Loop

namespace OAI.NumberTheory.BSD.RADCOM.Loop

/-! ### Restriction of trace data along move inclusions -/

open Color Moves

variable {α β : Type*} [Moves α] [Moves β]

structure Embeds (f : α → β) (t : List α → ℝ) (t' : List β → ℝ) : Prop where
  src_map (x) : src (f x) = src x
  tgt_map (x) : tgt (f x) = tgt x
  rv_map (x) : rv (f x) = f (rv x)
  trace_map : ∀ {a w}, Walk a w a → t' (w.map f) = t w

structure Anchors (f : α → β) (S : Token α) (S' : Token β) : Prop where
  i : S'.i = f S.i
  b : S'.b = f S.b
  x : S'.x = f S.x

namespace Embeds

variable {f : α → β} {t : List α → ℝ} {t' : List β → ℝ}
variable {a b : Color} {u : List α}
variable (h : Embeds f t t')
include h

theorem walk (hu : Walk b u a) : Walk b (u.map f) a := by
  induction u generalizing b with
  | nil => exact hu
  | cons x u ih =>
    rw [walk_cons] at hu
    rw [List.map_cons, walk_cons, h.tgt_map, h.src_map]
    exact ⟨hu.1, ih hu.2⟩

theorem rev_map : rev (u.map f) = (rev u).map f := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [ih, h.rv_map]

variable {S T : Token α} {S' T' : Token β} (s : Anchors f S S')
include s

theorem tau : S'.τ t' = S.τ t := by
  unfold Token.τ
  rw [s.i, s.b, h.rv_map, h.rv_map, ← h.trace_map (a := M) (by simp)]
  rfl

theorem live_iff (g : IsTrace t) (g' : IsTrace t') : S'.Live t' ↔ S.Live t := by
  have back (x : α) : t' [rv (f x), f x] = t [rv x, x] := by
    rw [h.rv_map]
    exact h.trace_map ((Walk.one x).rev.append (Walk.one x))
  have hi : t' [f S.i] = t [S.i] := h.trace_map S.wi
  rw [Token.live_iff_conditions, Token.live_iff_conditions, h.tau s, s.i, s.b, s.x,
    hi, back, back, back]
  simp only [g, g']

theorem coords (hu : Walk M u M) : S'.coords t' (u.map f) = S.coords t u := by
  unfold Token.coords
  have ex (x : α) (p : Walk M [x] M) : t' (u.map f ++ [f x]) = t (u ++ [x]) := by
    simpa using h.trace_map (hu.append p)
  have c : S'.conj = S.conj.map f := by simp [Token.conj, s.i, s.b, h.rv_map]
  rw [h.trace_map hu, c, s.i, s.b, ex _ S.wi, ex _ S.wb, ← List.map_append, ← List.map_cons,
    ← List.map_append]
  have e : [f S.i, f S.b] = [S.i, S.b].map f := rfl
  rw [e, ← List.map_append]
  unfold Token.d
  rw [h.tau s, h.trace_map (hu.append (by simp [Token.conj])), h.trace_map (hu.append (by simp)),
    h.trace_map (hu.append (by simp [Token.conj]))]

theorem val (x : α) : S'.val t' (f x) = S.val t x := by
  have hop (a) : S'.hop a = (S.hop a).map f := by cases a <;> simp [Token.hop, s.x]
  unfold Token.val
  rw [h.src_map, h.tgt_map, ← h.coords s (S.walk_route (Walk.one x))]
  simp [Token.route, hop, h.rev_map]

theorem eval : S'.eval t' (u.map f) = S.eval t u := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [ih, h.val s]

theorem transport_eq (k : Anchors f T T') (g : IsTrace t) (g' : IsTrace t')
    : transport t' S' T' = transport t S T := by
  by_cases p : S.Live t ∧ T.Live t
  · apply p.2.gauge_ext
    intro w hw
    have p₁ := (h.live_iff s g g').mpr p.1
    have p₂ := (h.live_iff k g g').mpr p.2
    rw [transport_eval p.1 p.2 hw, ← h.eval k, transport_eval p₁ p₂ (h.walk hw), h.eval s]
  · have p' : ¬(S'.Live t' ∧ T'.Live t') := by rwa [h.live_iff s g g', h.live_iff k g g']
    simp only [transport, dite_eq_right p, dite_eq_right p']

end Embeds
end OAI.NumberTheory.BSD.RADCOM.Loop
