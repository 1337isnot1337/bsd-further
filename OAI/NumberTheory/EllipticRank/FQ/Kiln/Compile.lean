/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Program

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open HX

namespace Runs
variable {I P : NSA.Obj.{0}} {V : (C z).Obj}

/-- Compiling a lattice schematic onto clamped inputs. -/
theorem compile [tp : Testable P] {f : P → (I → V.Sub) → V.Sub}
    (h : HX.Obj.Schematic f) :
    Runs (fun p x => (f p (fun i => V.hull (x i))).zone) := by
  induction h generalizing tp with
  | read h =>
    exact ((read h).inf (const (u := fun _ => V.num) (by legal))).sup
      (const (u := fun _ => V.den) (by legal))
  | const h => exact const (by legal)
  | inf _ _ a b => exact a.inf b
  | sup _ _ a b => exact a.sup b
  | @join P J _ f h ih =>
    have lf := h.legal
    refine output (((many (fun p i x => (f p i (fun j => V.hull (x j))).zone) ih).image
      (codiag J V.wire)).sup (const (u := fun _ => V.den) (by legal))) ?_
    intro p x hx
    have k : Legal (fun i => f p i (fun j => V.hull (x j))) := by
      let g := fun y : P ×ᵢ J => f (ifst y) (isnd y)
      have : Legal g := lf
      have : Legal (fun i => g (ipair p i) (fun j => V.hull (x j))) := by legal
      simpa [g] using this
    beta_reduce
    rw [HX.Obj.Sub.join_eq k,Hom.codiag, Descends.zone_image,HX.Obj.Sub.zone_pi]

@[internal] private def cap (N : ℕˢ) (c k : ℝˢ) (t : ℕˢ) : ℝˢ :=
  c + (min t N : ℕˢ) * k

/-- Feed the checked table to each of the first `N` transitions. -/
private theorem trace_stamps (N : ℕˢ) (c k : ℝˢ)
    (r : (HFin N ×ᵢ I) ⟶ᵢ ((I ⟶ᵢ stamps a) ⟶ᵢ stamps a)) (s : I ⟶ᵢ stamps a) :
    ∃ t : ℕˢ ⟶ᵢ (I ⟶ᵢ stamps a), t 0 = s ∧ ∀ (j : HFin N) i,
      t (hval j + 1) i = r (ipair j i)
        (opack fun l => Stamp.ensure (cap N c k (hval j)) (t (hval j) l)) := by
  std_named [T := stamps a, check := opack fun n =>
    opack fun u : Stamp a => Stamp.ensure (cap N c k n) u]
  let next (n : ℕ) (u : I → T) :=
    if h : n < N then fun i => r (⟨n, h⟩, i) (fun l => check n (u l)) else u
  let t := Nat.rec (motive := fun _ => I → T) s next
  refine ⟨t, rfl, fun j i => ?_⟩
  change next j.val (t j.val) i = _
  unfold next
  rw [dite_eq_left j.isLt]

private theorem hull_eq (W : V.Sub) : V.hull W.zone = W := by
  apply HX.Obj.Sub.zone_injective
  exact Eq.trans (congrArg (· ⊔ V.den) (inf_eq_left.mpr W.hi)) (sup_eq_left.mpr W.lo)

end Runs
open Runs

/-- Check each input stamp against the current depth budget before applying the
compiled step. This makes the step work on any table of stamps. -/
theorem idc (V : (C z).Obj) (N : ℕˢ) (lt : (N:ℝˢ) ≼ z.A) : V.IDC N := by
  intro I tp x hx f hf
  have : z.G.Small (HFin N) := Scale.small_hFin (by trop)
  have a : HX.Obj.Schematic (fun p : HFin N ×ᵢ I => f (hval (ifst p)) (isnd p)) := by
    simpa using hf.reindex (a:= fun p => ipair (hval (ifst p)) (isnd p)) (by legal)
  obtain ⟨m,k,r,hm,hk,run⟩ := compile a
  obtain ⟨M,s,hs,y⟩ := Stamp.present (U := fun i => (x i).zone) (by legal) (by legal)
  let c := max m (z.A * M)
  let d := cap N c k
  have bounds (n) : m ≤ d n ∧ d n ≼ z.A := by
    unfold d cap c
    have : 0 ≤ (min n N : ℕˢ) ∧ ((min n N : ℕˢ) : ℝˢ) ≤ (N:ℝˢ) := by standardize; simp
    have : 0 ≤ ((min n N : ℕˢ) : ℝˢ) := by standardize; positivity
    exact ⟨(le_max_left _ _).trans (le_add_of_nonneg_right (mul_nonneg this hk.1)),
      by trop [std_nat M]⟩

  obtain ⟨t, start, step⟩ := trace_stamps N c k r (opack s)
  have valid (n i) := Stamp.valid_ensure (hm.1.trans (bounds n).1) (t n i)
  let U := fun n i => (Stamp.ensure (d n) (t n i)).batch.zone ((valid n i).ready (bounds n).2)
  let w := fun n i => V.hull (U n i)
  let checked (n) := opack fun i => Stamp.ensure (d n) (t n i)
  have calls (n i) : Stamp.Calls (checked n i) (d n) (U n i) := by
    unfold checked
    rw [opack_apply (by legal)]
    exact ⟨(valid n i).ready (bounds n).2, (valid n i).2, rfl⟩
  -- A stamp presenting the required zone within budget passes the check unchanged.
  have agrees {n i} {W : V.Sub} (h : Stamp.Calls (t n i) (d n) W.zone) : w n i = W := by
    have e : U n i = W.zone := by simpa [U, Stamp.ensure, h.valid] using h.eq
    exact (congrArg V.hull e).trans (hull_eq W)
  refine ⟨w, ?_, funext fun i => agrees ?_, fun n hn i => agrees ?_⟩
  · unfold w U d
    legal
  · rw [start, opack_apply hs]
    have zero : d 0 = c := by
      unfold d
      generalize c = v
      standardize
      simp
    rw [zero]
    exact (y i).mono (le_max_right ..)
  · have budget : d (n + 1) = d n + k := by
      unfold d
      generalize c = v
      standardize with hn
      rw [min_eq_left hn, min_eq_left hn.le, Nat.cast_add, Nat.cast_one]
      ring
    obtain ⟨j, rfl⟩ : ∃ j : HFin N, n = hval j := by
      standardize with hn
      exact ⟨⟨n, hn⟩, rfl⟩
    rw [budget, step j]
    simpa only [ifst_ipair, isnd_ipair] using!
      run (ipair j i) (checked (hval j)) _ (U (hval j)) (bounds _).1 (calls _)
