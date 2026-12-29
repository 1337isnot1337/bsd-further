/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.North.Chill

/-! # Graded-line action and tame characters -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North

variable (p : Nat.Primes)

/--
Fractional action on x, reduced. Multiplicative in x, crossed multiplicative in g.
For inertia, depends only on the norm of x.
-/
@[expose]
def hue (g : GLoc p) (x : QL p) : kL p := small p (g x / x)

variable {p} {x y : QL p} {g h : GLoc p}

private lemma norm_ratio (g : GLoc p) (x : QL p) : ‖g x / x‖ ≤ 1 := by
  rw [norm_div, norm_gloc]
  exact div_self_le_one _

lemma hue_one_iff (hx : x ≠ 0) : hue p g x = 1 ↔ ‖g x - x‖ < ‖x‖ := by
  rw [hue, ← small_one p, small_eq_iff p (norm_ratio ..) (by simp),
    div_sub_one hx, norm_div, div_lt_one (norm_pos_iff.mpr hx)]

lemma wild_iff_hue : g ∈ wild p ↔ ∀ x, x ≠ 0 → hue p g x = 1 := by
  rw [mem_wild_iff]
  exact forall₂_congr fun x hx => (hue_one_iff hx).symm

lemma hue_mul (g : GLoc p) (x y : QL p) : hue p g (x*y) = hue p g x * hue p g y := by
  unfold hue
  rw [map_mul, ← div_mul_div_comm, small_mul p (norm_ratio ..) (norm_ratio ..)]

lemma hue_pow (g : GLoc p) (x : QL p) (n : ℕ) : hue p g (x^n) = hue p g x ^ n := by
  unfold hue
  rw [map_pow, ← div_pow, small_pow]

lemma hue_zpow (g : GLoc p) (x : QL p) (n : ℤ) : hue p g (x^n) = hue p g x ^ n := by
  unfold hue
  rw [map_zpow₀, ← div_zpow]
  cases n <;> simp

lemma hue_congr (hg : g ∈ inertia p) (hxy : ‖x‖ = ‖y‖) : hue p g x = hue p g y := by
  obtain rfl | hy := eq_or_ne y 0
  · have : x = 0 := by simpa using hxy
    rw [this]
  have he : ‖x/y‖ = 1 := by rw [norm_div, hxy, div_self (norm_ne_zero_iff.mpr hy)]
  have hc : hue p g (x/y) = 1 :=
    (hue_one_iff (norm_pos_iff.mp (by rw [he]; exact one_pos))).mpr (by
      rw [he]; exact (mem_inertia_iff p).mp hg _ he.le)
  rw [← div_mul_cancel₀ x hy, hue_mul, hc, one_mul]

variable {n : ℕ}

lemma level_ne_zero (hn : ¬(p : ℕ) ∣ n) : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)

lemma p_cast_ne_zero (p : Nat.Primes) : ((p : ℕ) : QL p) ≠ 0 :=
  Nat.cast_ne_zero.mpr p.2.ne_zero

lemma nonzero_radical (hn : n ≠ 0) (hx : x^n = (p : ℕ)) : x ≠ 0 :=
  fun e => p_cast_ne_zero p (hx.symm.trans (by rw [e,zero_pow hn]))

lemma exists_radical (p : Nat.Primes) (hn : n ≠ 0) : ∃ x : QL p, x^n = (p : ℕ) :=
  IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero hn)

lemma tame_action (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) (hx : x^n = (p : ℕ)) :
    g x = via p (zeta n) ^ (tame p n g).val * x := by
  have : NeZero n := ⟨level_ne_zero hn⟩
  have hx0 := nonzero_radical (level_ne_zero hn) hx
  have h : (g x / x)^n = 1 := by rw [div_pow, ← map_pow, hx, map_natCast, div_self (p_cast_ne_zero _)]
  have hz := via_primitive p (level_ne_zero hn)
  obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one h
  let P (a : ZMod n) := ∀ y : QL p, y^n = (p : ℕ) → g y = via p (zeta n)^a.val * y

  have hP : P i := by
    intro y hy
    have r : (y/x)^n = 1 := by rw [div_pow, hx, hy, div_self (p_cast_ne_zero _)]
    calc
      g y = g (y/x*x) := by rw [div_mul_cancel₀ _ hx0]
      _ = _ := by rw [map_mul, inertia_root p hg r hn, root_nat hz.pow_eq_one, hi]; ring
  rw [tame, ite_eq_left ⟨hn,hg⟩]
  exact Classical.epsilon_spec (show ∃ a, P a from ⟨_,hP⟩) x hx

lemma tame_inadmissible (g : GLoc p) (hd : (p : ℕ) ∣ n) : tame p n g = 0 := by
  simp [tame,hd]

lemma tame_eq_iff (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) (hx : x^n = (p : ℕ)) {a : ZMod n} :
    tame p n g = a ↔ g x = via p (zeta n)^a.val * x := by
  have : NeZero n := ⟨level_ne_zero hn⟩
  rw [tame_action hg hn hx]
  exact ((root_injective (via_primitive p (level_ne_zero hn))).eq_iff.trans Iff.rfl).symm.trans
    (mul_left_inj' (nonzero_radical (level_ne_zero hn) hx)).symm

lemma hue_radical (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) (hx : x^n = (p : ℕ)) :
    hue p g x = small p (via p (zeta n)) ^ (tame p n g).val := by
  rw [hue, tame_action hg hn hx, mul_div_cancel_right₀ _ (nonzero_radical (level_ne_zero hn) hx),
    small_pow]

lemma primitive_small_zeta (hn : ¬(p : ℕ) ∣ n) :
    IsPrimitiveRoot (small p (via p (zeta n))) n :=
  primitive_small p (via_primitive p (level_ne_zero hn)) hn

lemma hue_formula (hg : g ∈ inertia p) (hn : ¬(p : ℕ) ∣ n) {m : ℤ}
    (hx : ‖x‖^n = ‖((p : ℕ) : QL p)‖ ^ m) :
    hue p g x = (small p (via p (zeta n)) ^ (tame p n g).val) ^ m := by
  obtain ⟨y,hy⟩ := exists_radical p (level_ne_zero hn)
  rw [← hue_radical hg hn hy, ← hue_zpow]
  refine hue_congr hg ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (level_ne_zero hn)).mp ?_)
  rw [hx, ← norm_pow, ← zpow_natCast, ← zpow_mul, mul_comm m _, zpow_mul, zpow_natCast, hy, norm_zpow]

lemma tame_mul (hg : g ∈ inertia p) (hh : h ∈ inertia p) (n : ℕ) :
    tame p n (g*h) = tame p n g + tame p n h := by
  by_cases hd : (p : ℕ) ∣ n
  · simp [tame_inadmissible _ hd]
  have : NeZero n := ⟨level_ne_zero hd⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  -- Both x and h x are roots of X^n - p, so g acts on h x by the same multiplier.
  have hhx : (h x)^n = (p : ℕ) := by rw [← map_pow, hx, map_natCast]
  have hz := (via_primitive p (level_ne_zero hd)).pow_eq_one
  rw [tame_eq_iff ((inertia p).mul_mem hg hh) hd hx, AlgEquiv.mul_apply,
    tame_action hg hd hhx, tame_action hh hd hx, root_add hz, mul_assoc]

lemma tame_one (p : Nat.Primes) (n : ℕ) : tame p n 1 = 0 := by
  simpa using (tame_mul (inertia p).one_mem (inertia p).one_mem n).symm

lemma tame_inv (hg : g ∈ inertia p) (n : ℕ) : tame p n g⁻¹ = -tame p n g :=
  eq_neg_of_add_eq_zero_left (by rw [← tame_mul ((inertia p).inv_mem hg) hg, inv_mul_cancel, tame_one])

lemma tame_pow (hg : g ∈ inertia p) (n m : ℕ) : tame p n (g^m) = m * tame p n g := by
  induction m with
  | zero => simp [tame_one]
  | succ m ih => rw [pow_succ, tame_mul ((inertia p).pow_mem hg m) hg, ih,
      Nat.cast_succ, add_mul, one_mul]

lemma Froben.tame_conj {f : GLoc p} (hf : Froben p f) (hg : g ∈ inertia p) (n : ℕ) :
    tame p n (f*g*f⁻¹) = (p : ℕ) * tame p n g := by
  by_cases hd : (p : ℕ) ∣ n
  · simp [tame_inadmissible _ hd]
  have : NeZero n := ⟨level_ne_zero hd⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  -- Evaluate the conjugate at f x. Frobenius raises the multiplier to the p-th power.
  have hfx : (f x)^n = (p : ℕ) := by rw [← map_pow, hx, map_natCast]
  have hz := (via_primitive p (level_ne_zero hd)).pow_eq_one
  have hc := Subgroup.Normal.conj_mem (H := inertia p) inferInstance g hg f
  rw [tame_eq_iff hc hd hfx, ← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply,
    tame_action hg hd hx, map_mul, map_pow, hf.root_action hz hd, root_mul hz, root_nat hz]

lemma tame_cast (hn : ¬(p : ℕ) ∣ n) {m : ℕ} (d : m ∣ n) (g : GLoc p) :
    ZMod.castHom d (ZMod m) (tame p n g) = tame p m g := by
  by_cases hg : g ∈ inertia p
  swap
  · simp [tame,hg]
  have hm : ¬(p : ℕ) ∣ m := fun h => hn (h.trans d)
  have : NeZero n := ⟨level_ne_zero hn⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hn)
  obtain ⟨k,hk⟩ := d
  rw [mul_comm] at hk
  have hk0 : k ≠ 0 := fun e => level_ne_zero hn (hk.trans (by rw [e,zero_mul]))
  have hy : (x ^ k)^m = (p : ℕ) := by rw [← pow_mul, ← hk, hx]
  have hz : zeta n ^ k = zeta m := by rw [hk,zeta_pow hk0]
  symm
  rw [tame_eq_iff hg hm hy, map_pow, tame_action hg hn hx, mul_pow, pow_right_comm _ _ k,
    ← map_pow, hz, root_cast (via_primitive p (level_ne_zero hm)).pow_eq_one]

lemma locally_tame (p : Nat.Primes) (n : ℕ) : IsLocallyConstant (fun g : inertia p => tame p n g) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  by_cases hd : (p : ℕ) ∣ n
  · simp [tame_inadmissible _ hd]
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_eval _ g.val x)] with h hh
  exact (tame_eq_iff h.2 hd hx).mpr (hh.trans (tame_action g.2 hd hx))

lemma tame_wild (hg : g ∈ wild p) (n : ℕ) : tame p n g = 0 := by
  by_cases hd : (p : ℕ) ∣ n
  · exact tame_inadmissible _ hd
  have : NeZero n := ⟨level_ne_zero hd⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hd)
  apply root_injective (primitive_small_zeta hd)
  dsimp only
  rw [← hue_radical (wild_le_inertia p hg) hd hx, (wild_iff_hue.mp hg) x
      (nonzero_radical (level_ne_zero hd) hx)]
  simp

lemma wild_of_tame (hg : g ∈ inertia p)
    (h : ∀ n, ¬(p : ℕ) ∣ n → tame p n g = 0) : g ∈ wild p := by
  refine wild_iff_hue.mpr fun x hx => ?_
  obtain ⟨d,m,hd,e⟩ := norm_rational hx
  obtain ⟨a,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p p.2.ne_one
  rw [pow_mul, ← norm_pow] at e
  apply iterateFrobenius_inj _ p a
  rw [map_one, iterateFrobenius_def, ← hue_pow, hue_formula hg hn e, h n hn]
  simp

/-- If x has valuation 1/d and a list of d elements contains the inertia orbit,
the list is the whole orbit. -/
lemma fills_orbit {ι : Type*} [Finite ι] {d : ℕ}
    (hx : ‖x‖ ^ d = ‖((p : ℕ) : QL p)‖) (f : ι → QL p) (hc : Nat.card ι ≤ d)
    (h : ∀ g ∈ inertia p, ∃ i, f i = g x) (i : ι) :
    ∃ g ∈ inertia p, g x = f i := by
  have ee : (Set.range fun g : inertia p => (g : GLoc p) x) = Set.range f := by
    refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr fun g => h g g.2)
      ?_ (Set.finite_range _)
    apply le_trans _ (hc.trans (orbit_lower hx))
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  obtain ⟨g,hg⟩ := ee.symm.subset (Set.mem_range_self i)
  exact ⟨g,g.2,hg⟩

lemma tame_onto (hn : ¬(p : ℕ) ∣ n) (a : ZMod n) : ∃ g ∈ inertia p, tame p n g = a := by
  have : NeZero n := ⟨level_ne_zero hn⟩
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hn)
  obtain ⟨g,hg,e⟩ := fills_orbit (show ‖x‖^n = _ by rw [← norm_pow,hx])
    (fun a : ZMod n => via p (zeta n)^a.val * x) (by simp [Nat.card_eq_fintype_card])
    (fun g hg => ⟨_, (tame_action hg hn hx).symm⟩) a
  exact ⟨g,hg,(tame_eq_iff hg hn hx).mpr e⟩

/-- Impose compatible tame values together with a decreasing sequence of closed conditions.
It suffices to meet each single condition at each single level prime to p. -/
lemma joint_tame_of_antitone {S : ℕ → Set (GLoc p)} (hc : ∀ k, IsClosed (S k))
    (hm : Antitone S) (a : ∀ n : ℕ, ZMod n)
    (ha : ∀ n, ¬(p : ℕ) ∣ n → ∀ m (d : m ∣ n), ZMod.castHom d (ZMod m) (a n) = a m)
    (h : ∀ k n, ¬(p : ℕ) ∣ n → ∃ g ∈ inertia p, g ∈ S k ∧ tame p n g = a n) :
    ∃ g ∈ inertia p, (∀ k, g ∈ S k) ∧ ∀ n, ¬(p : ℕ) ∣ n → tame p n g = a n := by
  -- The prime-to-p part of k! is divisible by every level n ≤ k prime to p.
  let level (k : ℕ) := ordCompl[(p : ℕ)] (Nat.factorial k)
  have admissible (k) : ¬(p : ℕ) ∣ level k :=
    Nat.not_dvd_ordCompl p.2 (Nat.factorial_pos k).ne'
  let T (k : ℕ) : Set (inertia p) := {g | g.val ∈ S k ∧ tame p (level k) g = a (level k)}
  have closed (k) : IsClosed (T k) :=
    ((hc k).preimage continuous_subtype_val).inter
      (isClosed_eq (locally_tame p (level k)).continuous continuous_const)
  have nonempty (k) : (T k).Nonempty := by
    obtain ⟨g, hg, hgk⟩ := h k _ (admissible k)
    exact ⟨⟨g, hg⟩, hgk⟩
  have decreasing (k : ℕ) : T (k + 1) ⊆ T k := by
    have d : level k ∣ level (k + 1) :=
      Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.factorial_dvd_factorial (Nat.le_succ k)) _
    intro g hg
    refine ⟨hm (Nat.le_succ k) hg.1, ?_⟩
    rw [← tame_cast (admissible _) d, hg.2, ha _ (admissible _)]
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T decreasing nonempty (closed 0).isCompact closed
  rw [Set.mem_iInter] at hg
  refine ⟨g, g.2, fun k => (hg k).1, fun n hn => ?_⟩
  have d : n ∣ level n := Nat.dvd_ordCompl_of_dvd_not_dvd
    (Nat.dvd_factorial (Nat.pos_of_ne_zero (level_ne_zero hn)) le_rfl) hn
  rw [← tame_cast (admissible n) d, (hg n).2, ha _ (admissible n)]

lemma joint_tame {S : Set (GLoc p)} (hc : IsClosed S) (a : ∀ n : ℕ, ZMod n)
    (ha : ∀ n, ¬(p : ℕ) ∣ n → ∀ m (d : m ∣ n), ZMod.castHom d (ZMod m) (a n) = a m)
    (h : ∀ n, ¬(p : ℕ) ∣ n → ∃ g ∈ inertia p, g ∈ S ∧ tame p n g = a n) :
    ∃ g ∈ inertia p, g ∈ S ∧ ∀ n, ¬(p : ℕ) ∣ n → tame p n g = a n := by
  obtain ⟨g, hg, hs, he⟩ := joint_tame_of_antitone (S := fun _ => S)
    (fun _ => hc) (fun _ _ _ => Set.Subset.rfl) a ha (fun _ => h)
  exact ⟨g, hg, hs 0, he⟩

lemma div_wild (hg : g ∈ inertia p) (hh : h ∈ inertia p)
    (he : ∀ n, ¬(p : ℕ) ∣ n → tame p n g = tame p n h) : g / h ∈ wild p :=
  wild_of_tame ((inertia p).div_mem hg hh) fun n hn => by
    rw [div_eq_mul_inv, tame_mul hg ((inertia p).inv_mem hh), tame_inv hh, he _ hn, add_neg_cancel]

lemma generates_tide {t : GLoc p} (ht : t ∈ inertia p) (he : ∀ n, ¬(p : ℕ) ∣ n → tame p n t = 1)
    (H : Subgroup (GLoc p)) (hc : IsClosed (H : Set (GLoc p))) (hw : wild p ≤ H) (hm : t ∈ H) :
    inertia p ≤ H := by
  intro g hg
  obtain ⟨h,hi,hh,e⟩ := joint_tame hc (fun n => tame p n g)
    (fun _ hn _ d => tame_cast hn d g) (fun n hn => by
      have : NeZero n := ⟨level_ne_zero hn⟩
      exact ⟨t^(tame p n g).val, (inertia p).pow_mem ht _, H.pow_mem hm _,
        by rw [tame_pow ht, he _ hn, mul_one, ZMod.natCast_zmod_val]⟩)
  simpa using H.mul_mem (hw (div_wild hg hi (fun _ hn => (e _ hn).symm))) hh
