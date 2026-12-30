/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Flow.Motion

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Ctx

variable {F : Flow} [Laws F] {A B : Type}
variable (c y x : Ctx F) (v : Option F.V)
variable (s : c.I → ℝ) (r : x.I → ℝ) {w d : ℝ}

theorem ent_assoc (f : (c.prod (y.prod x)).Ω → A)
    : ((c.prod y).prod x).ent (fun p ↦ f (p.1.1, p.1.2, p.2)) = (c.prod (y.prod x)).ent f := by
  exact Laws.reindex ((c.prod y).prod x) (c.prod (y.prod x)) (Equiv.sumAssoc ..)
    (Equiv.prodAssoc ..) (by rintro ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> intro <;> rfl) none 0 (.exact 1 f)

private theorem charge_sum (w)
    : (∑ i : (c.prod x).I, ((Sum.elim s r i + w) -
        Sum.elim s (fun j ↦ r j + w) i) * F.e ((c.prod x).desk i))
      = w * c.ent id := by
  rw [Fintype.sum_sum_type, ent_id, Finset.mul_sum]
  simp

/--
The masked motion estimate underlying DPI. It only involves a comparison
of tests, exact signal costs, and the ready operation.
-/
theorem Q_mask
    (hw : 0 ≤ w)
    {t m : Test (F.ports v) (c.prod x).Ω} {f : (c.prod x).Ω → A} (hf : t + m ≤ Test.exact d f)
    (decode : (c.prod x).reveals (Sum.elim s r) ≤ m + (x.reveals r).pull Prod.snd)
    (free : m ≤ (c.prod x).reveals (Sum.elim s r))
    : (c.prod x).Q v (Sum.elim s r) t
      ≤ (c.prod x).Q v (Sum.elim s (fun j ↦ r j + w)) t + w * ((c.prod x).ent f - c.ent id) := by
  let a := Sum.elim s r
  let b := Sum.elim s (fun j ↦ r j + w)
  have old : a ≤ b := by
    rintro (_ | _)
    · exact le_rfl
    · exact le_add_of_nonneg_right hw
  have adv : b ≤ fun i ↦ a i + w := by
    rintro (_ | _)
    · exact le_add_of_nonneg_right hw
    · exact le_rfl
  have step := Test.shift_mono decode w
  rw [reveals_shift, Test.add_shift, Test.pull_shift, reveals_shift] at step

  rw [mul_sub, ← add_sub_assoc, le_sub_iff_add_le]
  calc
    _ = (c.prod x).Q v b (t.shift w + (c.prod x).reveals (fun i ↦ a i + w)) := by
      rw [Laws.ready _ _ adv, Q_shift, ← charge_sum c x s r]
    _ ≤ (c.prod x).Q v b ((t + m).shift w) := by
      apply Laws.mono
      dsimp [b]
      rw [Test.add_shift, reveals_prod]
      exact Test.add_le.mpr
        ⟨Test.fst_le.trans Test.fst_le, step.trans (add_le_add Test.snd_le Test.snd_le)⟩
    _ ≤ (c.prod x).Q v b (t + m) + w * (c.prod x).ent f := by
      simpa using (c.prod x).Q_growth v b 0 hf hw
    _ = _ := by
      rw [(c.prod x).Q_add_eq v b (free.trans (((c.prod x).reveals_mono old).trans Test.snd_le))]

variable [AddCommGroup A] [AddCommGroup B]

/--
DPI. An independent spectator list c, a target y with injective signal f and
common start d, and a source x starting no earlier. If adding a signal of x to
f costs little in entropy, then adding its contribution in an experiment costing
any additive test, to depth at most d+w, raises cost by at most w times this entropy
increase.
-/
theorem Q_dpi
    {f : y.Ω → A} (inj : Function.Injective f)
    (g : x.Ω → A) (k : c.Ω → B) (l : A →+ B)
    {t : Test (F.ports v) B} (add : t.Additive)
    (hw : 0 ≤ w) (bound : t.Bounded (d + w)) (start : ∀ j, d ≤ r j)
    : ((c.prod y).prod x).Q v (Sum.elim (Sum.elim s (fun _ ↦ d)) r)
        (t.pull (fun p ↦ (k p.1.1 + l (f p.1.2)) + l (g p.2)))
      ≤ (c.prod y).Q v (Sum.elim s (fun _ ↦ d)) (t.pull (fun p ↦ k p.1 + l (f p.2)))
        + w * ((y.prod x).ent (fun p ↦ f p.1 + g p.2) - y.ent f) := by
  let b := c.prod y
  let a := b.prod x
  let sb := Sum.elim s (fun _ : y.I ↦ d)
  let mix (p : a.Ω) := f p.1.2 + g p.2
  let joint (p : a.Ω) := (p.1.1, mix p)
  -- Both the test and the mask read only the spectator and the sum.
  let experiment := t.pull (fun z : c.Ω × A ↦ k z.1 + l z.2)
  let mask : Test (F.ports v) (c.Ω × A) :=
    (c.reveals s).pull Prod.fst + Test.exact d Prod.snd
  obtain ⟨e, he⟩ := (experiment + mask).exists_bounded
  have read : experiment.pull joint + mask.pull joint ≤ Test.exact e joint := by
    rw [← Test.add_pull]
    exact he.pull_le (Test.exact_le.mp le_rfl)

  -- Given the source, the sum determines the target by cancellation.
  let X : Test (F.ports v) a.Ω := (x.reveals r).pull Prod.snd
  have knowX : Test.exact d Prod.snd ≤ X := Test.pull_mono (x.exact_id_le_reveals start) Prod.snd
  have rev : a.reveals (Sum.elim sb r) =
      (c.reveals s).pull (Prod.fst ∘ Prod.fst) +
      (y.reveals (fun _ ↦ d)).pull (Prod.snd ∘ Prod.fst) + X := by
    unfold a b sb
    rw [reveals_prod, reveals_prod, Test.add_pull, Test.pull_pull, Test.pull_pull]
  have decode : a.reveals (Sum.elim sb r) ≤ mask.pull joint + X := by
    rw [rev, Test.add_pull, Test.pull_pull, Test.exact_pull]
    refine Test.add_le.mpr ⟨Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le, ?_⟩, Test.snd_le⟩
    apply (y.reveals_bounded (d := d) (fun _ ↦ le_rfl)).pull_le
    intro p q h
    have hx : p.2 = q.2 := h.eq (knowX.trans Test.snd_le)
    have hm : mix p = mix q := h.eq (Test.snd_le.trans Test.fst_le)
    unfold mix at hm
    rw [hx] at hm
    exact inj (add_right_cancel hm)
  have free : mask.pull joint ≤ a.reveals (Sum.elim sb r) := by
    rw [rev, Test.add_pull, Test.pull_pull, Test.exact_pull]
    refine Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le, Test.exact_le.mpr ?_⟩
    intro p q h
    have hy : p.1.2 = q.1.2 :=
      h.eq ((Test.pull_mono (y.exact_id_le_reveals (fun _ ↦ le_rfl))
        (Prod.snd ∘ Prod.fst)).trans (Test.snd_le.trans Test.fst_le))
    have hx : p.2 = q.2 := h.eq (knowX.trans Test.snd_le)
    exact congrArg₂ (· + ·) (congrArg f hy) (congrArg g hx)

  have ej : a.ent joint = c.ent id + (y.prod x).ent (fun p ↦ f p.1 + g p.2) :=
    (c.ent_assoc y x (fun p ↦ (p.1, f p.2.1 + g p.2.2))).trans
      (c.ent_prod (y.prod x) id (fun p ↦ f p.1 + g p.2))
  have eb : b.ent id = c.ent id + y.ent f := by
    rw [show y.ent f = y.ent id from y.ent_comp_eq inj id]
    exact c.ent_prod y id id
  -- At the later source starts, its contribution to the experiment is free.
  let h₀ (p : b.Ω) := k p.1 + l (f p.2)
  have step := b.Q_mask x v sb r hw read decode free
  have later (j) : d + w ≤ r j + w := add_le_add_left (start j) _
  have cost := b.Q_free_snd x v sb _ add h₀ (fun z ↦ l (g z)) bound later 0
  rw [Test.zero_pull, add_zero, Q_zero, add_zero] at cost
  rw [ej, eb, add_sub_add_left_eq_sub] at step
  simp only [experiment, Test.pull_pull, Function.comp_def, joint, mix, map_add,
    ← add_assoc] at step
  rw [cost] at step
  exact step

end OAI.NumberTheory.RankCircuits.Flow.Ctx
