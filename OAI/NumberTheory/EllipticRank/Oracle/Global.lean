/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Oracle.Defs
public import OAI.NumberTheory.EllipticRank.Oracle.AutoInt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

variable {G : Scale} {I J : Obj}
variable {f g : I → G.R}

/-!
## Global families

A uniform version of `Legal`. Internal lifts even on large domains.
-/

theorem Legal.global [Testable I] (hf : Legal f) : Global f :=
  hf.approxRes

namespace Global

theorem congr (hf : Global f) (h : ∀ i, f i = g i) : Global g :=
  funext h ▸ hf

theorem of_approx (r : I → ℝˢ)
    (h : ∀ i, r i =ₐ[G.v] (f i).val)
    (hr : IsInternal r := by is_internal) : Global f :=
  let ⟨r,e⟩ := hr
  ⟨r,e ▸ h⟩

theorem res {r : I → ℝˢ} (hm : ∀ i, G.Mod (r i))
    (hr : IsInternal r := by is_internal) :
    Global (fun i => G.res (r i)) :=
  of_approx r (fun i => Scale.res_approx (hm i)) hr

theorem legal (hf : Global f) : Legal f :=
  let ⟨_,hr⟩ := hf
  legal_of_approx _ (by legal) hr

theorem const (x : G.R) : Global (fun _ : I => x) :=
  of_approx (fun _ => x.val) (fun _ => by trop)

theorem pull (hf : Global f) (u : J → I) (hu : IsInternal u := by is_internal) :
    Global (fun j => f (u j)) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨r,h⟩ := hf
  exact of_approx (fun j => r (u j)) (fun _ => h _)

/-- Write as residue of a moderate internal family. -/
theorem lift (hf : Global f) :
    ∃ r : I ⟶ᵢ ℝˢ, (∀ i, G.Mod (r i)) ∧ f = fun i => G.res (r i) :=
  let ⟨r,h⟩ := hf
  ⟨r,(fun i => by trop only [h i]),funext fun i => (Scale.res_eq (h i)).symm⟩

/-- Apply an operation to moderate internal representatives and pass to residues. -/
theorem binary (hf : Global f) (hg : Global g)
    (op : ℝˢ → ℝˢ → ℝˢ) (opR : G.R → G.R → G.R)
    (moderate : ∀ {x y}, G.Mod x → G.Mod y → G.Mod (op x y))
    (commutes : ∀ {x y}, G.Mod x → G.Mod y → G.res (op x y) = opR (G.res x) (G.res y))
    (internal_op : ∀ r s : I ⟶ᵢ ℝˢ, IsInternal (fun i => op (r i) (s i)) := by
      intro r s
      is_internal) :
    Global (fun i => opR (f i) (g i)) := by
  obtain ⟨r, hr, rfl⟩ := hf.lift
  obtain ⟨s, hs, rfl⟩ := hg.lift
  have h := res (fun i => moderate (hr i) (hs i)) (internal_op r s)
  exact h.congr fun i => commutes (hr i) (hs i)

theorem add (hf : Global f) (hg : Global g) : Global (fun i => f i + g i) :=
  hf.binary hg (· + ·) (· + ·) Scale.Mod.add Scale.res_add

theorem sub (hf : Global f) (hg : Global g) : Global (fun i => f i - g i) :=
  hf.binary hg (· - ·) (· - ·) Scale.Mod.sub Scale.res_sub

theorem max (hf : Global f) (hg : Global g) : Global (fun i => max (f i) (g i)) :=
  hf.binary hg Max.max Max.max Scale.Mod.max Scale.res_max

theorem min (hf : Global f) (hg : Global g) : Global (fun i => min (f i) (g i)) :=
  hf.binary hg Min.min Min.min Scale.Mod.min Scale.res_min

theorem mul (hf : Global f) (hg : Global g) : Global (fun i => f i * g i) :=
  hf.binary hg (· * ·) (· * ·) Scale.Mod.mul Scale.res_mul

theorem neg (hf : Global f) : Global (fun i => -f i) :=
  ((const 0).sub hf).congr fun _ => zero_sub _

theorem abs (hf : Global f) : Global (fun i => |f i|) :=
  hf.max hf.neg

theorem pow (hf : Global f) (n : ℕ) : Global (fun i => f i ^ n) := by
  obtain ⟨r, hr, rfl⟩ := hf.lift
  exact (res (fun i => (hr i).pow n)).congr fun i => Scale.res_pow (hr i) n

theorem div_const (hf : Global f) (x : G.R) : Global (fun i => f i / x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const _)

theorem sqrt (hf : Global f) : Global (fun i => (f i).sqrt) := by
  obtain ⟨r,h,rfl⟩ := hf.lift
  have m (i : I) : G.Mod (hsqrt (r i)) := by trop only [h i]
  exact (res m).congr fun i => Scale.res_sqrt (h i)

theorem inv (hf : Global f) (hne : ∀ i, f i ≠ 0) : Global (fun i => (f i)⁻¹) := by
  obtain ⟨r,h,rfl⟩ := hf.lift
  have n (i : I) : ¬ G.Tiny (r i) :=
    fun t => hne i (Scale.res_eq (by rw [Scale.R.val_zero]; trop))
  have m (i : I) : G.Mod (r i)⁻¹ := by trop only [n i]
  exact (res m).congr fun i => Scale.res_inv (h i) (n i)

theorem div (hf : Global f) (hg : Global g) (hne : ∀ i, g i ≠ 0) :
    Global (fun i => f i / g i) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hne)

/-- Choose nonnegative representatives. -/
theorem lift_nonneg (hf : Global f) (nn : ∀ i, 0 ≤ f i) :
    ∃ r : I ⟶ᵢ ℝˢ, (∀ i, 0 ≤ r i) ∧ (∀ i, r i =ₐ[G.v] (f i).val) := by
  obtain ⟨s,h⟩ := hf
  obtain ⟨r,e⟩ : IsInternal (fun i => Max.max 0 (s i)) := by is_internal
  refine ⟨r,?_⟩
  rw [← e]
  refine ⟨(fun _ => le_max_left ..),fun i => ?_⟩
  have : (0 : ℝˢ) ≤ (f i).val := nn i
  trop [h i]

theorem ite {p : I → Prop} [DecidablePred p] (hf : Global f) (hg : Global g)
    (hp : IsPredicate p := by is_internal) :
    Global (fun i => if p i then f i else g i) := by
  classical
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  obtain ⟨q,hq⟩ := hp
  refine of_approx (fun i => if i ∈ q then r i else s i) (fun i => ?_)
  simp only [← hq]
  split
  · exact hr i
  · exact hs i

end Global
end OAI.NumberTheory.RankCircuits.NSA
