/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Housing.MCash
public meta import OAI.NumberTheory.EllipticRank.Housing.MCash.Solve

/-!
Solver behind `pay`: `mcash`, also comparing the terms of each sum up to a constant factor.
With separated scales this shows that the largest term exceeds the sum of the others.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash.L.Magnitude
open Lean Proof

def tiny : Vec := .const (1 / 4096)

/-- Compare each term, up to sign, with a small multiple of every other term. -/
def gaps (ps : Points) (xs : Array Vec) : Track Unit := do
  for x in xs do
    for y in xs do
      if x == y || x == -y then continue
      compare ps x (tiny * y)
      compare ps (-x) (tiny * y)

/-- Terms of the facts with at least three terms. Shorter facts only compare two magnitudes. -/
def terms (s : Input) : Std.HashSet Nat :=
  let ps := s.facts.map (·.p) ++ s.clauses.flatMap fun c => #[c.a.p, c.b.p]
  (ps.filter (·.size > 2)).foldl (init := {}) fun m p => p.fold (fun m k _ => m.insert k) m

/-- Add log points for all terms (products of known points if needed) and their small multiples. -/
def withTerms (s : Input) : Input × Array Vec := Id.run do
  let keys := terms s
  let mut seen : Std.HashSet Nat := {}
  let mut xs := #[]
  for x in s.seeds ++ s.given.map (·.x) do
    if x.size != 1 || x.asConst?.isSome then continue
    let k := x.fold (fun _ k _ => k) 0
    unless seen.contains k do
      seen := seen.insert k
      if keys.contains k then xs := xs.push x
  let mut todo := keys.toArray.filter fun k => k != 0 && !seen.contains k
  xs := xs ++ todo.map .var
  let mut seeds := s.seeds
  let mut prods := s.prods
  while !todo.isEmpty do
    let k := todo.back!
    todo := todo.pop
    if seen.contains k then continue
    seen := seen.insert k
    seeds := seeds.push (.var k)
    if Key.degree k ≤ 1 then continue
    let (i, n, u) := Key.split k
    let m := Key.atom i * if u == 0 then n / 2 else n
    prods := prods.push (.var m, .var (k - m))
    todo := (todo.push m).push (k - m)
  let s := { s with
    seeds := (seeds ++ xs.map (tiny * ·)).push tiny
    prods := prods ++ xs.map (tiny, ·) }
  return (s, xs)

def runGaps (t : Theory) (w : World) (st : Parse.State) (s : Input) (cfg : Settings)
    : CoreM (Except Unsolved Expr) := do
  let work : Work (Except Unsolved Expr) := do
    let (s, xs) := withTerms { s with seeds := s.seeds ++ seeds st }
    let ps ← Points.create t w.atoms.size s.given s.seeds
    let go : Register (Except Cert (BaseState × Unsolved)) := do
      discard <| (do setup ps s; gaps ps xs : Track Unit).run {}
      let lo := (← get).boxes.size
      triangles ps
      search lo (← get).boxes.size {} cfg.splits cfg.splits
    match (← go.run {}).1 with
    | .error c => return .ok (Build.finish (ps.extend w) c.pf)
    | .ok (_, e) => return .error e
  return (← work cfg.effort).1

end OAI.NumberTheory.RankCircuits.Cash.L.Magnitude
