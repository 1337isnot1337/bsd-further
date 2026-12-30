/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Star

/-! # Packing portions in a prefix -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Fits

variable {ι : Type} {lo w : ι → ℝ} {h : ℝ}

lemma mono (H : Fits lo w h) {h' : ℝ} (le : h ≤ h') : Fits lo w h' :=
  ⟨H.lo_nonneg, H.nonneg, fun i => (H.le i).trans le, H.disjoint⟩

lemma empty [IsEmpty ι] : Fits lo w h :=
  ⟨isEmptyElim, isEmptyElim, isEmptyElim, fun i => isEmptyElim i⟩

lemma singleton [Subsingleton ι] {x : ℝ} (hx : 0 ≤ x) :
    Fits (fun _ : ι => 0) (fun _ => x) x :=
  ⟨fun _ => le_rfl, fun _ => hx, fun _ => zero_add _ |>.le,
    fun _ _ he => (he (Subsingleton.elim _ _)).elim⟩

private lemma sep {x y z t : ℝ} (hyz : y ≤ z) : Disjoint (Set.Ico x y) (Set.Ico z t) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge (hyz.trans h₂.1)

/-- Start each portion at `x` plus the sum of the preceding widths. -/
private lemma pack_from [Fintype ι] {x : ℝ} (hw : ∀ i, 0 ≤ w i) (hx : 0 ≤ x)
    (hh : x + ∑ i, w i ≤ h) : ∃ lo, Fits lo w h ∧ ∀ i, x ≤ lo i := by
  let := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let s (i : ι) := Finset.univ.filter (· < i)
  let lo i := x + ∑ j ∈ s i, w j
  have start (i) : x ≤ lo i :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hw _)
  have stop (i) : lo i + w i = x + ∑ j ∈ insert i (s i), w j := by
    rw [Finset.sum_insert (by simp [s]), add_comm (w i), ← add_assoc]
  refine ⟨lo, ⟨fun i => hx.trans (start i), hw, ?_, ?_⟩, start⟩
  · intro i
    rw [stop]
    refine le_trans (add_le_add_right ?_ x) hh
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hw _)
  · have hsep {i j : ι} (hij : i < j) : lo i + w i ≤ lo j := by
      rw [stop]
      apply add_le_add_right
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw _)
      intro k
      simp [s]
      exact fun h => h.elim (· ▸ hij) (·.trans hij)
    intro i j he
    exact (lt_or_gt_of_ne he).elim (fun h => sep (hsep h)) (fun h => (sep (hsep h)).symm)

lemma pack [Fintype ι] (hw : ∀ i, 0 ≤ w i) (hh : ∑ i, w i ≤ h) : ∃ lo, Fits lo w h := by
  obtain ⟨lo, fit, _⟩ := pack_from hw le_rfl ((zero_add _).trans_le hh)
  exact ⟨lo, fit⟩

/-- Reserve an initial portion for the extra index. -/
lemma pack_extra [Fintype ι] {x : ℝ} (hw : ∀ i, 0 ≤ w i) (hx : 0 ≤ x)
    (hh : x + ∑ i, w i ≤ h) :
    ∃ lo, Fits (Sum.elim lo (fun _ : Unit => 0)) (Sum.elim w (fun _ => x)) h := by
  obtain ⟨lo, fit, start⟩ := pack_from hw hx hh
  have total : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hxh : x ≤ h := (le_add_of_nonneg_right total).trans hh
  have initial (i) : Disjoint (Set.Ico 0 (0 + x)) (Set.Ico (lo i) (lo i + w i)) :=
    sep ((zero_add x).trans_le (start i))
  refine ⟨lo, ?_, ?_, ?_, ?_⟩
  · rw [Sum.forall]
    exact ⟨fit.lo_nonneg, fun _ => le_rfl⟩
  · rw [Sum.forall]
    exact ⟨hw, fun _ => hx⟩
  · rw [Sum.forall]
    exact ⟨fit.le, fun _ => (zero_add x).trans_le hxh⟩
  rintro (i | ⟨⟩) (j | ⟨⟩) he
  · exact fit.disjoint (fun hij => he (congrArg Sum.inl hij))
  · exact (initial i).symm
  · exact initial j
  · exact (he rfl).elim

end OAI.NumberTheory.BSD.RADCOM.C10.Fits
