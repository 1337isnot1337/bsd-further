/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Compare
import OAI.NumberTheory.AdditiveExtension

/-!
# View scores

Building and splitting total scores; e.g., extension to full layout despite sparsity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View.Score

open scoped Classical

variable {S X Y : Type}
variable {V : View S X} {f g : X → ℝ}

lemma zero : V.Score 0 := .const 0

lemma plus (hf : V.Score f) (hg : V.Score g) : V.Score (f + g) := .add hf hg

lemma smul (hf : V.Score f) (a : ℝ) : V.Score (a • f) := by
  induction hf with
  | const => exact .const _
  | site t h => exact .site t fun _ _ e => congrArg (a * ·) (h e)
  | @add u v _ _ i j =>
      change V.Score (a • (u + v))
      rw [smul_add]
      exact i.plus j

lemma sum {I : Type*} (s : Finset I) {u : I → X → ℝ} (h : ∀ i ∈ s, V.Score (u i)) :
    V.Score (fun x => ∑ i ∈ s, u i x) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => .add) (.const 0) h

lemma mono (hf : V.Score f) {W : View S X} (h : V ≤ W) : W.Score f := hf.comap id h

lemma prod (hf : V.Score f) {W : View S Y} {w : Y → ℝ} (hw : W.Score w) :
    (V.prod W).Score (fun x => f x.1 + w x.2) :=
  .add (hf.comap Prod.fst (fun _ _ _ e => e.1)) (hw.comap Prod.snd (fun _ _ _ e => e.2))

lemma pi {I : Type} [Fintype I] {A : I → Type} {V : ∀ i, View S (A i)}
    {f : ∀ i, A i → ℝ} (hf : ∀ i, (V i).Score (f i)) :
    (View.pi V).Score (fun x => ∑ i, f i (x i)) :=
  sum (V := View.pi V) (u := fun i x => f i (x i)) _ fun i _ =>
    (hf i).comap (W := View.pi V) (· i) (fun _ _ _ e => e i)

lemma pow (hf : V.Score f) (n : ℕ) :
    (V.pow n).Score (fun x => ∑ i, f (x i)) := pi (fun _ => hf)

lemma sum_eq_of_sameHist (hf : V.Score f) {I : Type} [Fintype I] {x y : I → X}
    (h : ∀ s, ∃ σ : Equiv.Perm I, ∀ i, V.rel s (x i) (y (σ i))) :
    ∑ i, f (x i) = ∑ i, f (y i) := by
  induction hf with
  | const => rfl
  | site s hs =>
    obtain ⟨σ, hσ⟩ := h s
    exact Fintype.sum_equiv σ _ _ fun i => hs (hσ i)
  | add _ _ ih ih' => rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih, ih']

open OAI.NumberTheory.AdditiveExtension in
/-- The finite support of the view suffices to split a functional on the
marginals into a constant and a finite sum of site scores. -/
lemma extension_iff (V : View S X) (e : Y → X) (w : Y → ℝ) :
    (∃ u, V.Score u ∧ u ∘ e = w) ↔
    ∀ (I : Type) [Fintype I] (x y : I → Y),
      (∀ s, ∃ σ : Equiv.Perm I, ∀ i, V.rel s (e (x i)) (e (y (σ i)))) →
        ∑ i, w (x i) = ∑ i, w (y i) := by
  constructor
  · rintro ⟨u, hu, rfl⟩ I _ x y h
    exact hu.sum_eq_of_sameHist (x := e ∘ x) (y := e ∘ y) h
  intro consistent
  let c (s : V.supp) (x : X) := V.encode x s
  have prescribed := (extend_marginal_iff (fun s y => c s (e y)) w).mpr (by
    intro I _ x y h
    apply consistent I x y
    intro s
    by_cases hs : s ∈ V.supp
    · obtain ⟨σ, hσ⟩ := h ⟨s, hs⟩
      exact ⟨σ, fun i => Quotient.exact (hσ i)⟩
    exact ⟨Equiv.refl _, fun _ => V.rel_of_notMem hs _ _⟩)
  obtain ⟨F, hF⟩ := prescribed
  refine ⟨fun x => F (marginal c x), ?_, funext hF⟩
  let := V.finite_supp.fintype
  let H := F.comp (AddMonoidHom.inr _ _)
  let siteValue (s : V.supp) (x : X) := H (Pi.single s ((marginal c x).2 s))
  have localScore (s : V.supp) : V.Score (siteValue s) := by
    apply Score.site s.val
    intro x y hxy
    have eq : c s x = c s y := Quotient.sound hxy
    have counts : (marginal c x).2 s = (marginal c y).2 s := by
      funext a
      by_cases ha : c s y = a
      · simp [marginal, eq, ha]
      · simp [marginal, eq, ha]
    exact congrArg (fun v => H (Pi.single s v)) counts
  have split (x : X) : F (marginal c x) = F (1, 0) + ∑ s, siteValue s x := by
    unfold siteValue
    rw [← map_sum, Finset.univ_sum_single]
    change F (marginal c x) = F (1, 0) + F (0, (marginal c x).2)
    rw [← map_add]
    simp [marginal]
  simp_rw [split]
  exact .add (.const _) (sum _ fun s _ => localScore s)

/-- Histogram invariance characterizes scores even for infinite alphabets
and views that do not separate the letters. -/
lemma iff_sameHist (V : View S X) (f : X → ℝ) :
    V.Score f ↔ ∀ (I : Type) [Fintype I] (x y : I → X),
      (∀ s, ∃ σ : Equiv.Perm I, ∀ i, V.rel s (x i) (y (σ i))) →
        ∑ i, f (x i) = ∑ i, f (y i) := by
  refine ⟨fun hf _ _ _ _ => hf.sum_eq_of_sameHist, ?_⟩
  intro h
  obtain ⟨u, hu, rfl⟩ := (extension_iff V id f).mpr h
  exact hu

lemma extend (hf : V.Score f) {W : View S Y} (e : X → Y) (h : V ≤ W.comap e) :
    ∃ u, W.Score u ∧ u ∘ e = f := by
  apply (extension_iff W e f).mpr
  intro I _ x y same
  apply hf.sum_eq_of_sameHist
  intro s
  obtain ⟨σ, hσ⟩ := same s
  exact ⟨σ, fun i => h (hσ i)⟩

lemma extend_layout [Finite X] (hf : V.Score f) :
    ∃ u, V.layout.view.Score u ∧ u ∘ V.encode = f :=
  hf.extend _ (fun _ _ _ e => Quotient.exact e)

end OAI.NumberTheory.ExtendedRiemannHypothesis.View.Score
