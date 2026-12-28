/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Split

/-!
# Hidden-pin independence

Installing displayed pins adds a new summand to the pin space. The projector
onto the hidden pins is the old projector extended by zero on this summand.
We can therefore extend or restrict the entire reader matrix in `PinEmb.Free`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.PinSplit

variable {I J J' : Type} [Finite I] {P R Q : Pins I}

/-- Install the same extra displayed pins on both sides of an embedding. -/
theorem free_iff_install
    (t : PinSplit P R Q)
    [Finite J]
    {P' : Pins J} {Q' : Pins J'} {e : PinEmb P P'} {f : PinEmb Q Q'}
    (w : PinEmb P' Q') (h : e.trans w = t.left.trans f) (hs : Split w.pin (t.right.pin.trans f.pin))
    : e.Free ↔ f.Free := by
  let A := QMat.select w.anc
  let W := QMat.select w.pin
  let E := QMat.select e.pin
  let F := QMat.select f.pin
  let L := QMat.select t.left.pin
  let D := QMat.select t.right.pin
  have anc : QMat.select e.anc * A = QMat.select f.anc := by
    have ha : w.anc ∘ e.anc = f.anc ∘ t.left.anc := congrArg (fun x => (x.anc : I → J')) h
    rw [QMat.select_mul, ha, t.left_anc]
    rfl
  have pin : E * W = L * F := by
    have hp : w.pin ∘ e.pin = f.pin ∘ t.left.pin :=
      congrArg (fun x => (x.pin : P.J → Q'.J)) h
    rw [QMat.select_mul, QMat.select_mul, hp]
  have split : W.adj * W + (D * F).adj * (D * F) = 1 := by
    rw [QMat.select_mul]
    exact hs.resolution
  -- Subtract the two resolutions. The installed summand cancels.
  have proj : W.adj * (1 - E.adj * E) * W = 1 - F.adj * F := by
    have total : (L * F).adj * (L * F) + (D * F).adj * (D * F) = F.adj * F := by
      simpa only [QMat.adj_mul, QMat.mul_add, QMat.add_mul, QMat.mul_one, QMat.mul_assoc] using
        congrArg (fun M => F.adj * M * F) t.pin.resolution
    rw [QMat.mul_sub, QMat.mul_one, QMat.sub_mul, ← QMat.mul_assoc W.adj, ← QMat.adj_mul,
      QMat.mul_assoc _ E, pin, ← split, ← total, add_sub_add_right_eq_sub]
  constructor
  · rintro ⟨S, hS, read⟩
    let T := W.adj * S * A
    have restrict : T * A.adj = W.adj * S := by
      unfold T
      rw [QMat.mul_assoc, QMat.select_mul_adj w.anc.injective, QMat.mul_one]
    have zero : T * (QMat.select f.anc).adj = 0 := by
      rw [← anc, QMat.adj_mul, ← QMat.mul_assoc, restrict, QMat.mul_assoc, hS, QMat.mul_zero]
    refine ⟨T, zero, ?_⟩
    -- The extra displayed columns lie on the old anchors.
    have extra : T * Q'.mat * (D * F).adj = 0 := by
      rw [QMat.adj_mul, ← QMat.mul_assoc, QMat.mul_assoc T, f.compat,
        ← QMat.mul_assoc, zero, QMat.zero_mul, QMat.zero_mul]
    rw [← proj, ← QMat.mul_one (T * Q'.mat), ← split, QMat.mul_add,
      ← QMat.mul_assoc _ (D * F).adj, extra, QMat.zero_mul, add_zero,
      ← QMat.mul_assoc (T * Q'.mat), QMat.mul_assoc T, w.compat, ← QMat.mul_assoc,
      restrict, QMat.mul_assoc _ S, read]
  · rintro ⟨T, hT, read⟩
    refine ⟨W * T * A.adj, ?_, ?_⟩
    · rw [QMat.mul_assoc _ A.adj, ← QMat.adj_mul, anc, QMat.mul_assoc, hT, QMat.mul_zero]
    · rw [QMat.mul_assoc _ A.adj, ← w.compat, ← QMat.mul_assoc, QMat.mul_assoc W T,
        read, ← proj, ← QMat.mul_assoc W _ W, ← QMat.mul_assoc W,
        QMat.select_mul_adj w.pin.injective, QMat.one_mul, QMat.mul_assoc,
        QMat.select_mul_adj w.pin.injective, QMat.mul_one]

theorem Pair.free_iff {t : PinSplit P R Q} {α : R.J ↪ ℕ} {c : Ctx P} {d : Ctx Q} (j : t.Pair α c d)
    : c.incl.Free ↔ d.incl.Free :=
  t.free_iff_install j.toPinEmb j.comm j.split

end OAI.NumberTheory.BSD.RADCOM.C10.PinSplit
