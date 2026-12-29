/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Block

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

lemma pair_eq_of_cut {X Y : Type*} [Flags X] [Flags Y] {x : X} {y z : Y} {c : ℝ}
    (ht : pair (ind (⊤ : Obj Y)) z = total (Obj X) * c)
    (h : ∀ t, pair (ind (cut y t)) z = len (cut x t) * c) :
    pair y z = len x * c := by
  rw [← integral_layer_pair, len_eq_cut, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [layer, h, ht, tailLen, sub_mul, ite_mul, zero_mul]

alias rotates_cadd := Rotates.cadd_left
alias cadd_interchange := Rotates.interchange
alias pair_cadd_cadd := Rotates.pair_cadd_cadd
alias coneFlat_cadd := ConeFlat.exists_max_sum

namespace BlockSystem

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

include S in
lemma normalized : rate (F L) = 1 := (rate_F L).trans S.total_eq

variable {A B : Set ℕ} {x x' y y' : F L}

lemma pair_eq (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y) :
    pair x y = len x * len y := by
  -- The block contains both the flag's cuts and the top cut in the layer formula.
  have fromCuts {C : Set ℕ} {w z : F L} {c : ℝ} (hw : S.On C w)
      (hp : ∀ U ∈ S.lattice C, pair (indic U) z = len U * c) :
      pair w z = len w * c :=
    pair_eq_of_cut (hp ⊤ (S.lattice C).top_mem) fun t => hp _ (hw t)
  refine fromCuts hx fun U hu => ?_
  rw [pair_comm, mul_comm]
  refine fromCuts hy fun V hv => ?_
  exact (pair_ind (X := F L) V U).trans (S.indep h.symm hv hu)

lemma rotates (h : Disjoint A B) (hx : S.On A x) (hx' : S.On A x') (hy : S.On B y) :
    Rotates x x' y := by
  rw [Rotates, S.pair_eq h (hx.cadd hx') hy, S.pair_eq h hx hy, S.pair_eq h hx' hy, len_cadd,
    add_mul]

lemma interchange (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    cadd (cadd x y) (cadd x' y') = cadd (cadd x x') (cadd y y') :=
  cadd_interchange (S.rotates h hx hx' hy) (S.rotates h hx hx' hy')
    (S.rotates h.symm hy hy' hx) (S.rotates h.symm hy hy' (hx.cadd hx'))

lemma size_sq_rect (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y) :
    size (cadd x y) ^ 2 = size x ^ 2 + size y ^ 2 + 2 * (len x * len y) := by
  rw [size_sq_cadd, S.pair_eq h hx hy]

lemma pair_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    pair (cadd x y) (cadd x' y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' := by
  rw [pair_cadd_cadd (S.rotates h hx hx' hy) (S.rotates h hx hx' hy')
    (S.rotates h.symm hy hy' hx) (S.rotates h.symm hy hy' (hx.cadd hx')),
    S.pair_eq h hx hy', S.pair_eq h.symm hy hx']

/-- Squared distances add if the two flags in the first block have the same mean.
No hypothesis on the means of the second block. -/
lemma dist_sq_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y')
    (hxx' : len x = len x') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq, S.size_sq_rect h hx hy,
    S.size_sq_rect h hx' hy', S.pair_rect h hx hy hx' hy', hxx']
  ring

lemma chord_add (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') (t) :
    chord (cadd x y) (cadd x' y') t = cadd (chord x x' t) (chord y y' t) := by
  rw [chord_eq_cadd, chord_eq_cadd, chord_eq_cadd, dil_cadd, dil_cadd]
  exact S.interchange h (hx.dil _) (hy.dil _) (hx'.dil _) (hy'.dil _)

/-- Combine two classical families supported on disjoint blocks. -/
lemma flat (h : Disjoint A B) {X Y : Set (F L)} (hX : ConeFlat X) (hY : ConeFlat Y) :
    ∃ Z : Set (F L), MaxFlat Z ∧
      (∀ x ∈ X, S.On A x → x ∈ Z) ∧
      (∀ y ∈ Y, S.On B y → y ∈ Z) := by
  have sub {C : Set ℕ} {U : Set (F L)} (hU : ConeFlat U) :
      ConeFlat (U ∩ {x | S.On C x}) :=
    ⟨⟨hU.zero_mem, S.on_zero C⟩, fun hx t => ⟨hU.dil_mem hx.1 t, hx.2.dil t⟩,
      fun hx hy => ⟨hU.cadd_mem hx.1 hy.1, hx.2.cadd hy.2⟩,
      fun hx hy hz => hU.linear hx.1 hy.1 hz.1⟩
  obtain ⟨Z, hZ, hAZ, hBZ⟩ := coneFlat_cadd (sub (C := A) hX) (sub (C := B) hY)
    (fun _ hx _ hx' _ hy => S.rotates h hx.2 hx'.2 hy.2)
    (fun _ hy _ hy' _ hx => S.rotates h.symm hy.2 hy'.2 hx.2)
  exact ⟨Z, hZ, fun x fx hx => hAZ ⟨fx, hx⟩, fun y fy hy => hBZ ⟨fy, hy⟩⟩

lemma flat_rect (h : Disjoint A B)
    (hx : S.On A x) (hy : S.On B y) (hx' : S.On A x') (hy' : S.On B y') :
    ∃ Z : Set (F L), MaxFlat Z ∧ x ∈ Z ∧ y ∈ Z ∧ x' ∈ Z ∧ y' ∈ Z := by
  obtain ⟨_, hX, fx, fx'⟩ := exists_maxFlat_pair x x'
  obtain ⟨_, hY, fy, fy'⟩ := exists_maxFlat_pair y y'
  obtain ⟨Z, hZ, xz, yz⟩ := S.flat h hX.flat hY.flat
  exact ⟨Z, hZ, xz _ fx hx, yz _ fy hy, xz _ fx' hx', yz _ fy' hy'⟩

end BlockSystem
end OAI.NumberTheory.ShaFiniteness
