/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.Slow
import OAI.NumberTheory.RankCircuits.NSA.Solo

register_simp_attr whisk_ops

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter Growth

namespace Whisk
universe u v

@[ext] structure Test where
  run : ℝˢ → Prop

/-- Swell, plus the base case `q=2`. -/
def check : Filter ℝˢ := pure 2 ⊔ Swell

def Approximates {I : Sort*} (f : I → Test) (e : I → ℝˢ) : Prop :=
  ∀ᶠ q in check, ∀ i, (f i).run q ↔ e i ≺ₐ[q] 1

/-- A plot of tests or numerical values uses one family of representatives.
The relation must hold eventually in `check`, uniformly over the probe. -/
def representedSpace {α : Type} (represents : α → ℝˢ → ℝˢ → Prop) : Space where
  Carrier := α
  plot f := ∃ e, Plot e ∧ ∀ᶠ q in check, ∀ i, represents (f i) (e i) q
  empty h _ := ⟨fun _ => 0, by legal, Eventually.of_forall fun _ i => (h ⟨i⟩).elim⟩
  reindex := by
    rintro I J x ⟨e,he,h⟩ r
    exact ⟨_,he.reindex r,h.mono fun _ u j => u (r j)⟩
  patch := by
    classical
    rintro I p x y z ⟨e,le,he⟩ ⟨d,ld,hd⟩ h k
    refine ⟨fun i => if i ∈ p then e i else d i, by legal, ?_⟩
    refine (he.and hd).mono ?_
    rintro q ⟨xe,yd⟩ i
    beta_reduce
    split
    · rename_i hi; rw [h _ hi]; exact xe _
    · rename_i hi; rw [k _ hi]; exact yd _

def space : Space :=
  representedSpace fun (t : Test) e q => t.run q ↔ e ≺ₐ[q] 1

instance : Law Test space where code := id


private theorem plot_witness {I : Probe} {f : I → Test} (h : Plot f) :
    ∃ d, Plot d ∧ Approximates f d := h

/-- For a testable index in any universe, pull back a probe representative
along a section of the retraction. -/
private theorem internal_witness {I : Obj} [Testable I] {f : I → Test} (lf : Legal f) :
    ∃ d : I ⟶ᵢ ℝˢ, Approximates f d := by
  obtain ⟨J,r,s,eq⟩ := Testable.exists_retract (A := I)
  obtain ⟨e,le,h⟩ := plot_witness (lf.map (plot_arr r))
  obtain ⟨e,rfl⟩ := le.internal
  refine ⟨icomp e s, h.mono fun q a i => ?_⟩
  simpa only [icomp_apply,eq] using a (s i)

theorem overspill {p : ℝˢ → Prop} (lf : Legal (Test.mk p)) (h : p 2) : ∀ᶠ q in Swell, p q := by
  let i : Probe.solo := std PUnit.unit
  obtain ⟨d,_,b⟩ := lf Probe.solo
  obtain ⟨e,s⟩ := eventually_sup.mp b
  filter_upwards [s,swell_tiny (((eventually_pure.mp e) i).mp h)] with q e t using (e i).mpr t

namespace Test

def const (p : Prop) : Test := ⟨fun _ => p⟩

def both (a b : Test) : Test := ⟨fun q => a.run q ∧ b.run q⟩

def either (a b : Test) : Test := ⟨fun q => a.run q ∨ b.run q⟩

@[legal] theorem legal_const : Legal const := by
  classical
  legal_intro I p lp
  exact ⟨fun i => if p i then 0 else 1, by legal, Eventually.of_forall (by
    intro q i
    change p i ↔ (if p i then 0 else 1) ≺ₐ[q] 1
    split <;> trop)⟩


@[legal] theorem legal_both : Legal both := by
  legal_intro I a la b lb
  obtain ⟨e,le,he⟩ := plot_witness la
  obtain ⟨d,ld,hd⟩ := plot_witness lb
  refine ⟨fun i => max |e i| |d i|,by legal,(he.and hd).mono ?_⟩
  rintro q ⟨xe,yd⟩ i
  change (a i).run q ∧ (b i).run q ↔ max |e i| |d i| ≺ₐ[q] 1
  rw [xe,yd]
  trop

@[legal] theorem legal_either : Legal either := by
  legal_intro I a la b lb
  obtain ⟨e,le,he⟩ := plot_witness la
  obtain ⟨d,ld,hd⟩ := plot_witness lb
  refine ⟨fun i => min |e i| |d i|,by legal,(he.and hd).mono ?_⟩
  rintro q ⟨xe,yd⟩ i
  change (a i).run q ∨ (b i).run q ↔ min |e i| |d i| ≺ₐ[q] 1
  rw [xe,yd]
  trop

def all {ι : Sort u} (f : ι → Test) : Test := ⟨fun q => ∀ i, (f i).run q⟩

def some {ι : Sort u} (f : ι → Test) : Test := ⟨fun q => ∃ i, (f i).run q⟩

variable {I : Probe}

private theorem sigma {J : I ⟶ᵢ fixed (Type u)} [∀ i, Testable (J i)]
    {f : ∀ i, Obj.El (J i) → Test} (lf : Plot f) :
    ∃ e : ∀ i, J i ⟶ᵢ ℝˢ, Legal e ∧
    ∀ᶠ q in check, ∀ i j, (f i j).run q ↔ e i j ≺ₐ[q] 1 := by
  have : Legal f := lf.asLegal
  obtain ⟨d,hd⟩ := internal_witness (f := fun p : ISigma J => f (ISigma.fst p) (ISigma.snd p)) (by legal)
  refine ⟨curryISigma d,by legal,hd.mono fun q e i j => ?_⟩
  have u := e (ISigma.mk i j)
  beta_reduce at u
  rw [ISigma.apply_mk f] at u
  rwa [show curryISigma d i j = d (ISigma.mk i j) by standardize; rfl]

section

variable {J : Obj.{u}}

@[internal] private def peak (d : J ⟶ᵢ ℝˢ) : ℝˢ :=
  ★(sSup (insert (0:ℝ) (Set.range fun j => |d j|)))

@[internal] private def valley (d : J ⟶ᵢ ℝˢ) : ℝˢ :=
  ★(sInf (insert (1:ℝ) (Set.range fun j => |d j|)))


/-- A testable family is internally finite. Its maximum is attained,
with zero covering the empty family. -/
private theorem peak_tiny [Testable J] (q) (d : J ⟶ᵢ ℝˢ) :
    peak d ≺ₐ[q] 1 ↔ ∀ j, d j ≺ₐ[q] 1 := by
  have fin : HFinite J := Testable.finite
  obtain ⟨attained, bound⟩ :
      (peak d = 0 ∨ ∃ j, |d j| = peak d) ∧ ∀ j, |d j| ≤ peak d := by
    standardize with fin
    have h := (Set.insert_nonempty ..).isGreatest_csSup
      ((Set.finite_range fun j => |d j|).insert 0)
    exact ⟨h.1, fun j => h.2 (Set.mem_insert_of_mem _ (Set.mem_range_self j))⟩
  constructor
  · intro h j
    trop only [bound j,h]
  intro h
  rcases attained with e | ⟨j,e⟩
  · trop
  · trop only [h j,e]

private theorem valley_tiny [Testable J] (q) (d : J ⟶ᵢ ℝˢ) :
    valley d ≺ₐ[q] 1 ↔ ∃ j, d j ≺ₐ[q] 1 := by
  have fin : HFinite J := Testable.finite
  obtain ⟨attained, bound⟩ :
      (valley d = 1 ∨ ∃ j, |d j| = valley d) ∧ ∀ j, valley d ≤ |d j| := by
    standardize with fin
    have h := (Set.insert_nonempty ..).isLeast_csInf
      ((Set.finite_range fun j => |d j|).insert 1)
    exact ⟨h.1, fun j => h.2 (Set.mem_insert_of_mem _ (Set.mem_range_self j))⟩
  constructor
  · intro h
    rcases attained with e | ⟨j,e⟩
    · trop
    · exact ⟨j,by trop only [h,e]⟩
  rintro ⟨j,h⟩
  have a : 0 ≤ valley d := by rcases attained with e | ⟨k,e⟩ <;> trop
  trop only [a,h,bound j]

end


@[legal] theorem legal_all : Legal (fun (J : Obj.{u}) [Testable J] => @all J) := by
  legal_intro I J lJ t _t f lf
  obtain ⟨J,rfl⟩ := lJ.internal
  obtain ⟨e,le,h⟩ := sigma lf
  refine ⟨fun i => peak (e i),by legal,h.mono fun q b i => ?_⟩
  beta_reduce
  rw [peak_tiny]
  exact forall_congr' (b i)

@[legal] theorem legal_all_prop : Legal (fun J : Prop => @all J) := by
  classical
  have eq (p : Prop) (f : p → Test) :
      all f = if h : p then f h else const True := by
    ext q; split
    · exact ⟨fun k => k (by assumption), fun e _ => e⟩
    · exact ⟨fun _ => trivial, fun _ a => (by assumption : ¬p) a |>.elim⟩
  simp_rw [show (fun J : Prop => @all J) = fun J f => _ from
    funext fun _ => funext (eq _)]
  legal

@[legal] theorem legal_some : Legal (fun (J : Obj.{u}) [Testable J] => @some J) := by
  legal_intro I J lJ t _t f lf
  obtain ⟨J,rfl⟩ := lJ.internal
  obtain ⟨e,le,h⟩ := sigma lf
  refine ⟨fun i => valley (e i),by legal,h.mono fun q b i => ?_⟩
  beta_reduce
  rw [valley_tiny]
  exact exists_congr (b i)
