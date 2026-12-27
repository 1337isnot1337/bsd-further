/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Passive

/-! Centered segments from rational contact boxes. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sep
open OAI.NumberTheory.HeckeWeil G AR

namespace Hall

structure Segment (H : Hall) (q : Request) where
  i : Slots
  a : H.Pt ((fins q.D).prod i)
  b : H.Pt ((fins q.D).prod i)
  capA : Capped a
  capB : Capped b
  close : a ≤ shift b 20 ∧ shift b (-20) ≤ a
  passive : H.Passive a
  upper (t) (j)
    : H.dp (fins (q.tests j).k) (fins q.D) i (q.tests j).g (chord a b t)
      ≤ t * (eps q.p / 2 + fee q.D (q.tests j).k)
  lower (t) : 3e-8 * t ≤ H.dp (fins q.D) (fins q.D) i (transpose q.D) (chord a b t)

end Hall

class SegmentAPI : Prop where
  segment {H : Hall} {q : Request} : Nonempty (H.Segment q) → Nonempty (H.Witness q)

end OAI.NumberTheory.BSD.RADCOM.Sep
