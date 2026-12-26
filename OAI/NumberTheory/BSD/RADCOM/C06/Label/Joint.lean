/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Extension
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Existence of joint labels from commuting marginals

The idempotents generate a commutative subring. Read them as clopens in its
prime spectrum, extend the inverse correspondence to a label, and record
membership in these clopens as bits on a Boolean cube.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped Classical

namespace Label
variable
  {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

open MeasurableSpace
variable {ι : Type*}

/-- Coordinate event in a Boolean cube. -/
def bit (i : ι) : Set (ι → Bool) := {x | x i = true}

@[simp, measurability] lemma measurableSet_bit (i : ι) : MeasurableSet (bit i) :=
  measurable_pi_apply (X := fun _ => Bool) i (measurableSet_singleton true)

lemma gen_bit : generateFrom (range (bit (ι := ι))) = .pi := by
  apply le_antisymm
  · exact generateFrom_le (by rintro _ ⟨i,rfl⟩; exact measurableSet_bit i)
  · refine iSup_le fun i ↦ measurable_iff_comap_le.mp (measurable_to_bool ?_)
    exact GenerateMeasurable.basic (bit i) (mem_range_self i)

lemma ext_bit [RankedRing R] {A B : Label R (ι → Bool)}
    (h : ∀ i, A.event (bit i) = B.event (bit i)) : A = B :=
  ext_of_generateFrom gen_bit (by rintro _ ⟨i,rfl⟩; exact h i)

open scoped IsMulCommutative in
lemma exists_bit [RankedRing R] [CompleteSpace R]
    (p : ι → R) (hi : ∀ i, IsIdempotentElem (p i))
    (hc : Pairwise (fun i j ↦ Commute (p i) (p j))) :
    ∃ B : Label R (ι → Bool), ∀ i, B.event (bit i) = p i := by
  let A := Subring.closure (range p)
  have : IsMulCommutative A := Subring.isMulCommutative_closure (Pairwise.range_pairwise hc)
  let G := {s : Set (PrimeSpectrum A) | IsClopen s}
  let : MeasurableSpace (PrimeSpectrum A) := generateFrom G
  let T := PrimeSpectrum.isIdempotentElemEquivClopens (R := A)
  let val (x : {a : A // IsIdempotentElem a}) : R := x.1.1
  let e (s : Set (PrimeSpectrum A)) : R :=
    if hs : IsClopen s then val (T.symm ⟨s, hs⟩) else 0
  have g : OnGen G e := by
    refine ⟨⟨isClopen_empty, fun _ h ↦ IsClopen.compl h, fun _ _ h k ↦ IsClopen.union h k⟩,
      rfl, ?_, ?_, ?_⟩
    · simp only [e, dite_eq_left isClopen_univ]
      exact congrArg val (map_top T.symm)
    · intro s hs
      change IsClopen s at hs
      simp only [e, dite_eq_left hs.compl, dite_eq_left hs]
      exact congrArg val (map_compl T.symm ⟨s, hs⟩)
    · intro s t hs ht
      change IsClopen s at hs
      change IsClopen t at ht
      simp only [e, dite_eq_left (hs.inter ht), dite_eq_left hs, dite_eq_left ht]
      exact congrArg val (map_inf T.symm
        (⟨s, hs⟩ : TopologicalSpace.Clopens (PrimeSpectrum A))
        (⟨t, ht⟩ : TopologicalSpace.Clopens (PrimeSpectrum A)))
  refine Exists.elim (g.exists_of_cont ?_) ?_
  · intro s hs ha h0
    obtain ⟨i, hi⟩ := exists_subset_nhds_of_compactSpace ha.directed_ge
      (fun j ↦ IsClopen.isClosed (hs j)) (isOpen_empty.mem_nhdsSet.mpr h0.subset)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i] with j hj
    have hj : s j = ∅ := subset_empty_iff.mp ((ha hj).trans hi)
    exact (hj ▸ g.bot).symm
  intro B hB
  let q (i : ι) : {a : A // IsIdempotentElem a} :=
    ⟨⟨p i, Subring.subset_closure (mem_range_self i)⟩, Subtype.ext (hi i)⟩
  let f (x : PrimeSpectrum A) (i : ι) := decide (x ∈ T (q i))
  have pre i : f ⁻¹' bit i = ↑(T (q i)) := by ext; simp [f, bit]
  have hf : Measurable f := by
    refine Measurable.of_eval fun i ↦ measurable_to_bool ?_
    change MeasurableSet (f ⁻¹' bit i)
    rw [pre]
    exact g.meas (T (q i)).isClopen
  refine ⟨B.map f, fun i ↦ ?_⟩
  rw [B.event_map hf (measurableSet_bit _), pre, hB _ (T (q i)).isClopen]
  simp only [e, dite_eq_left (T (q i)).isClopen]
  exact congrArg val (T.symm_apply_apply (q i))

variable [RankedRing R] [CompleteSpace R] [StandardBorelSpace α] [StandardBorelSpace β]

private def bits (L : Label R α) (n : ℕ) := L.event (mapNatBool α ⁻¹' bit n)

omit [CompleteSpace R] in
private lemma extract (hr : Nontrivial R) (L : Label R α)
    (B : Label R (ι → Bool)) (h : ∀ n, ∃ i, B.event (bit i) = bits L n) :
    ∃ f, Measurable f ∧ B.map f = L := by
  choose i hi using h
  let g (x : ι → Bool) (n) := x (i n)
  have hg : Measurable g := Measurable.of_eval fun n ↦ measurable_pi_apply _
  have he : MeasurableEmbedding (mapNatBool α) :=
    (measurable_mapNatBool _).measurableEmbedding (injective_mapNatBool _)
  have hB : B.map g = L.map (mapNatBool α) := by
    refine ext_bit fun n ↦ ?_
    rw [event_map _ hg (measurableSet_bit _), event_map _ he.measurable (measurableSet_bit _)]
    exact hi n
  obtain ⟨d,hd,hd'⟩ := he.exists_measurable_extend measurable_id
    fun _ ↦ L.nonempty_of_nontrivial hr
  exact ⟨d ∘ g, hd.comp hg, by rw [← map_map _ hd hg, hB, map_map _ hd he.measurable, hd', map_id]⟩

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]

lemma coord_pi {M : ∀ i, Label R (X i)} (h : Pairwise fun i j ↦ (M i).Commutes (M j)) (i) :
    (pi M).coord i = M i := by
  rcases subsingleton_or_nontrivial R with hr | hr
  · exact Subsingleton.elim _ _
  have hc : ∀ i j, (M i).Commutes (M j) := by
    intro i j
    by_cases hij : i = j
    · subst j; exact .refl _
    exact h hij
  obtain ⟨B,hB⟩ := exists_bit (fun z : ι × ℕ ↦ bits (M z.1) z.2)
    (fun z ↦ (M z.1).event_idem _) (fun _ _ _ ↦ hc _ _ _ _)
  choose f hf e using (fun i ↦ extract hr (M i) B fun n ↦ ⟨_, hB (i,n)⟩)
  have h' : ∀ i, (B.map fun x i ↦ f i x).coord i = M i :=
    fun i ↦ (B.map_map (measurable_pi_apply (X := X) i) (Measurable.of_eval hf)).trans (e i)
  rw [pi_eq h']
  exact h' i

variable {L : Label R α} {M : Label R β}

private lemma pair_spec (h : L.Commutes M) :
    (L.pair M).fst = L ∧ (L.pair M).snd = M := by
  rcases subsingleton_or_nontrivial R with hr | hr
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let p := Sum.elim (bits L) (bits M)
  have hi : ∀ i, IsIdempotentElem (p i)
    | .inl _ => L.event_idem _
    | .inr _ => M.event_idem _
  have hc : ∀ i j, Commute (p i) (p j)
    | .inl _, .inl _ => L.event_commute _ _
    | .inr _, .inr _ => M.event_commute _ _
    | .inl _, .inr _ => h _ _
    | .inr _, .inl _ => h.symm _ _
  obtain ⟨B,hB⟩ := exists_bit p hi (fun i j _ ↦ hc i j)
  obtain ⟨f,hf,ef⟩ := extract hr L B fun n ↦ ⟨_, hB (.inl n)⟩
  obtain ⟨g,hg,eg⟩ := extract hr M B fun n ↦ ⟨_, hB (.inr n)⟩
  let J := B.map fun x ↦ (f x, g x)
  have hf' : J.fst = L := (B.map_map measurable_fst (hf.prodMk hg)).trans ef
  have hg' : J.snd = M := (B.map_map measurable_snd (hf.prodMk hg)).trans eg
  rw [pair_eq hf' hg']
  exact ⟨hf', hg'⟩

lemma fst_pair (h : L.Commutes M) : (L.pair M).fst = L := (pair_spec h).1
lemma snd_pair (h : L.Commutes M) : (L.pair M).snd = M := (pair_spec h).2

lemma map_fst_pair (h : L.Commutes M) : (L.pair M).map Prod.fst = L := fst_pair h
lemma map_snd_pair (h : L.Commutes M) : (L.pair M).map Prod.snd = M := snd_pair h

lemma map_prodMap_pair {δ : Type*} [MeasurableSpace δ]
    (h : L.Commutes M) {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (L.pair M).map (Prod.map f g) = (L.map f).pair (M.map g) := by
  refine ((L.pair M).pair_map_map (hf.comp measurable_fst) (hg.comp measurable_snd)).symm.trans ?_
  rw [← map_map _ hf measurable_fst, ← map_map _ hg measurable_snd, map_fst_pair h, map_snd_pair h]

end Label
end OAI.NumberTheory.BSD.RADCOM
