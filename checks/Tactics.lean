import OAI.NumberTheory.EllipticRank.Brief.Tactic
import OAI.NumberTheory.RankCircuits.NSA.LegalTactic

open OAI.NumberTheory.RankCircuits.NSA

variable {b : Budget} {X : Obj} {x : X}

-- An unsuccessful search must leave the next branch of `first` a chance.
example (h : Brief b x ∧ True) : Brief b x := by
  first | brief | exact h.1

-- A successful search must leave sibling goals alone.
example (h : Brief b x) : Brief b x ∧ True := by
  constructor
  brief
  trivial

-- A cycle must leave the fallback available, including cycles through another budget.
example (h : Brief b x ∧ True) (_loop : b ≤ b) : Brief b x := by
  first | brief | exact h.1

example {c : Budget} (h : Brief b x ∧ True) (_out : b ≤ c) (_back : c ≤ b) : Brief b x := by
  first | brief | exact h.1

/-- error: cycle in brief budget rules -/
#guard_msgs in
example {c : Budget} (_out : b ≤ c) (_back : c ≤ b) : Brief b x := by
  brief_rules

private abbrev aliasBudget (b : Budget) := b

-- A reducible wrapper can hide a repeated budget.
/-- error: cycle in brief budget rules -/
#guard_msgs in
example (_loop : ∀ c : Budget, aliasBudget c ≤ c) : Brief b x := by
  brief_rules

example {c d : Budget} (h : Brief b x) (_lower : b ≤ c) (_upper : c ≤ d) : Brief d x := by
  brief

variable {A : Type} {S : Space} [Law A S]

-- A rule that asks for the original plot should fail locally.
example {I : Probe} (x : I → A) (p : Plot x ∧ True) (_cycle : Plot x → Plot x) : Plot x := by
  first | legal | exact p.1

-- Opening a premise can supply the very plot that is being proved.
example {I : Probe} (x : I → A) (_rule : (Plot x → Plot x) → Plot x) : Plot x := by
  legal

example {I : Probe} (x : I → A) (_hx : Plot x) (_cycle : Plot x → Plot x) : Plot x := by
  legal

example {I : Probe} (x : I → A) (p : Plot x ∧ True)
    (_loop : (True → Plot x) → Plot x) : Plot x := by
  fail_if_success legal
  exact p.1

-- The unused argument of the newer rule cannot be inferred. Try the earlier rule.
example (x : A) (hx : Legal x) (_unusedArg : Legal (fun _ : A => x)) : Legal x := by
  legal
