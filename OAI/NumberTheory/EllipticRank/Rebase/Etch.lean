/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Rebase.Sight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX

namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

theorem fx_mu {s} (hs : z.Live s) :
    Frames (b.rx s.mu) (z.restrict b.L s.mu) (z.restrict b.U s.mu) :=
  b.fx (by trop)

@[legal_def 3] def etch_vx (x y A) :=
  etch (b.rx x) (b.rx y) (z.vx x y A)
    (z.Hatch x y A) (by
      intro hj
      exact Preserves.between
        (b.fx hj.1) (b.fx hj.2.1)
        (b.syncL.vx (z.hatch_pass hj))
        (b.syncU.vx (z.hatch_pass hj)))

def etch_vy (p x y A) :=
  etch (b.rf x p) (b.rf y p) (z.vy p x y A)
    (z.Has p ∧ z.Hatch x y A) (by
      rintro ⟨hp, hj⟩
      exact Preserves.between
        (b.ff hj.1 hp) (b.ff hj.2.1 hp)
        (b.syncL.vy hp (z.hatch_pass hj))
        (b.syncU.vy hp (z.hatch_pass hj)))

def etch_vy₂ (p x y A) :=
  etch (b.rf₂ x p) (b.rf₂ y p) (z.vy₂ p x y A)
    (z.Has p ∧ z.Hatch x y A) (by
      rintro ⟨hp, hj⟩
      exact Preserves.between
        (b.ff₂ hj.1 hp) (b.ff₂ hj.2.1 hp)
        (b.syncL.vy₂ hp (z.hatch_pass hj))
        (b.syncU.vy₂ hp (z.hatch_pass hj)))

@[legal_def 3] def etch_ev (s x) :=
  etch (b.rx x) (b.rx s.mu) (z.ev s x)
    (z.Live s ∧ z.Slim x) (by
      rintro ⟨hs, hx⟩
      exact Preserves.between
        (b.fx hx) (b.fx_mu hs)
        (b.syncL.ev hs (z.slim_width hx))
        (b.syncU.ev hs (z.slim_width hx)))

@[legal_def 3] def etch_br (s A) :=
  etch (b.rx s.mu) (b.rx s.mu) (z.br s A)
    (z.Live s ∧ z.ListB A) (by
      rintro ⟨hs, hd⟩
      exact Preserves.between
        (b.fx_mu hs) (b.fx_mu hs)
        (b.syncL.br hs (z.listed hd))
        (b.syncU.br hs (z.listed hd)))

@[legal_def 3] def etch_res (s t) :=
  etch (b.rx s.mu) (b.rx t.mu) (z.res s t)
    (z.Live s ∧ t ≤ s) (by
      rintro ⟨hs, ht⟩
      exact Preserves.between
        (b.fx_mu hs) (b.fx_mu (hs.mono ht))
        ((b.syncL.res hs ht).le)
        ((b.syncU.res hs ht).le))

@[legal_def 3] def etch_rad (s r) :=
  etch (b.rx s.mu) (b.rx s.mu) (z.rad s r)
    (z.Live s) (by
      intro hs
      exact Preserves.between
        (b.fx_mu hs) (b.fx_mu hs)
        ((b.syncL.cold hs).stable r)
        ((b.syncU.cold hs).stable r))

@[legal_def 3] def etch_ey (s p x) :=
  etch (b.rf x p) (b.ry s p .canon) (z.ey s p x)
    (z.Live s ∧ z.Has p ∧ z.Slim x) (by
      rintro ⟨hs, hp, hx⟩
      exact Preserves.between
        (b.ff hx hp) (b.fy hs hp .canon)
        (b.syncL.ey hs hp (z.slim_width hx))
        (b.syncU.ey hs hp (z.slim_width hx)))

@[legal_def 3] def etch_resY (s t p m) :=
  etch (b.ry s p m) (b.ry t p m) (z.resY s t p m)
    (z.Live s ∧ z.Has p ∧ t ≤ s ∧ z.Board m) (by
      rintro ⟨hs, hp, ht, hm⟩
      exact Preserves.between
        (b.fy hs hp m) (b.fy (hs.mono ht) hp m)
        (b.syncL.resY hs hp ht (z.valid hm))
        (b.syncU.resY hs hp ht (z.valid hm)))

@[legal_def 3] def etch_radY (s p m r) :=
  etch (b.ry s p m) (b.ry s p m) (z.radY s p m r)
    (z.Live s ∧ z.Has p ∧ z.Board m) (by
      rintro ⟨hs, hp, hm⟩
      exact Preserves.between
        (b.fy hs hp m) (b.fy hs hp m)
        ((b.syncL.hot hs hp (z.valid hm)).stable r)
        ((b.syncU.hot hs hp (z.valid hm)).stable r))

@[legal_def 3] def etch_fly (s p m n A) :=
  etch (b.ry s p m) (b.ry s p n) (z.fly s p m n A)
    (z.Live s ∧ z.Has p ∧ z.Board m ∧ z.Board n ∧ z.Flies s p m n A) (by
      rintro ⟨hs, hp, hm, hn, hf⟩
      exact Preserves.between
        (b.fy hs hp m) (b.fy hs hp n)
        (b.syncL.fly hs hp (z.valid hm) (z.valid hn) hf)
        (b.syncU.fly hs hp (z.valid hm) (z.valid hn) hf))

@[legal_def 3] def etch_ey₂ (s p x) :=
  etch (b.rf₂ x p) (b.ry₂ s p) (z.ey₂ s p x)
    (z.Live s ∧ z.Has p ∧ z.Slim x) (by
      rintro ⟨hs, hp, hx⟩
      exact Preserves.between
        (b.ff₂ hx hp) (b.fy₂ hs hp)
        (b.syncL.ey₂ hs hp (z.slim_width hx))
        (b.syncU.ey₂ hs hp (z.slim_width hx)))

@[legal_def 3] def etch_ver₂ (s p A) :=
  etch (b.ry₂ s p) (b.ry₂ s p) (z.ver₂ s p A)
    (z.Live s ∧ z.Has p ∧ z.OK A) (by
      rintro ⟨hs, hp, ho⟩
      exact Preserves.between
        (b.fy₂ hs hp) (b.fy₂ hs hp)
        (b.syncL.ver₂ hs hp ho)
        (b.syncU.ver₂ hs hp ho))

@[legal_def 3] def etch_res₂ (s t p) :=
  etch (b.ry₂ s p) (b.ry₂ t p) (z.res₂ s t p)
    (z.Live s ∧ z.Has p ∧ t ≤ s) (by
      rintro ⟨hs, hp, ht⟩
      exact Preserves.between
        (b.fy₂ hs hp) (b.fy₂ (hs.mono ht) hp)
        ((b.syncL.res₂ hs hp ht).le)
        ((b.syncU.res₂ hs hp ht).le))

@[legal_def 3] def etch_cut (p x y) :=
  etch (b.rf x p) (b.rf y p) (z.cut p x y)
    (z.Has p ∧ z.Slim x ∧ z.Slim y ∧ Params.Near y x) (by
      rintro ⟨hp, hx, hy, hk⟩
      exact Preserves.between
        (b.ff hx hp) (b.ff hy hp)
        (b.syncL.cut hp (z.slim_width hy) (z.slim_width hx) (z.near hk)).le
        (b.syncU.cut hp (z.slim_width hy) (z.slim_width hx) (z.near hk)).le)

@[legal_def 3] def etch_arc (p x a r) :=
  etch (b.rf x p) (b.rf x p) (z.arc p x a r)
    (z.Has p ∧ z.Slim x ∧ 0 < (a : ℝˢ)) (by
      rintro ⟨hp, hx, ha⟩
      exact Preserves.between
        (b.ff hx hp) (b.ff hx hp)
        (b.syncL.arc hp hx ha r)
        (b.syncU.arc hp hx ha r))

@[legal_def 3] def etch_lo (s t p) :=
  etch (b.ry s p .canon) (b.rl s t p) (z.lo s t p)
    (z.Wraps s t p) (by
      intro hw
      exact Preserves.between
        (b.fy hw.choose_spec.low hw.choose_spec.has .canon) (b.fl hw.choose_spec)
        (le_rfl)
        (le_rfl))

@[legal_def 3] def etch_hi (s t p) :=
  etch (b.ry t p .canon) (b.rl s t p) (z.hi s t p)
    (z.Wraps s t p) (by
      intro hw
      exact Preserves.between
        (b.fy hw.choose_spec.high hw.choose_spec.has .canon) (b.fl hw.choose_spec)
        ((b.syncL.hi hw.choose_spec).le)
        ((b.syncU.hi hw.choose_spec).le))

@[legal_def 3] def etch_focus (s t r u p) :=
  etch (b.rl s t p) (b.rl r u p) (z.focus s t r u p)
    (z.Sight s t r u p) (by
      intro hsight
      exact Preserves.between
        (b.fl hsight.choose_spec.1) (b.fl hsight.choose_spec.2.2.2)
        (b.syncL.focus hsight)
        (b.syncU.focus hsight))

@[legal_def 3] def etch_beam (s t p A B) :=
  etch (b.rl s t p) (b.rl s t p) (z.beam s t p A B)
    (z.Shines s t p A B) (by
      intro hbeam
      exact Preserves.between
        (b.fl hbeam.choose_spec.1) (b.fl hbeam.choose_spec.1)
        (b.syncL.beam hbeam)
        (b.syncU.beam hbeam))

end Span

end OAI.NumberTheory.RankCircuits.Square
