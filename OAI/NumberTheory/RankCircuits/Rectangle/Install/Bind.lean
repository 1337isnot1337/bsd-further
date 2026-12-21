/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Inlet
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wake
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.WakeDigit
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Curtain
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Port
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Light
public import OAI.NumberTheory.EllipticRank.Rebase.Mount
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Basket
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Arc
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Letter
public import OAI.NumberTheory.RankCircuits.Place.Inertia
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Carry
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Hoist
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Twin
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Exchange
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Sight
public import OAI.NumberTheory.RankCircuits.Rectangle.Gauges
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Post
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hold
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Lift
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Regatta

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NumberField WPrism

variable
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace SignalLab

/-- Evaluating an integral representative against the class of a K-value. -/
lemma eval_iff (i : Node K J) (r : P.T) (x : K) :
    P.eval i r = v (i.2 x) ↔
      P.atX (P.β i) (P.ι r) = P.atX (P.β i) (P.κ x) := by
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  change x * (b.val : K) = (a : K) at e
  have hb : (b.val : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero b.property
  have ne : v (i.2 (b.val : K)) ≠ 0 := by simp
  have hu := ((isUnit_iff_ne_zero.mpr hb).map P.κ).map (P.atX (P.β i))
  rw [← mul_left_inj' ne,← hu.mul_left_inj,
    ← map_mul v (i.2 x),← map_mul,e,← P.eval_ofR,← P.eval_ofR,
    ← map_mul,← sub_eq_zero,← map_sub,← P.beta_dvd,
    ← map_mul (P.atX _),← map_mul (P.atX _),← map_mul P.κ,e,
    P.κ_of,P.κ_of,← map_mul,P.atX_ι (P.clean_beta i)]

lemma unit_of_code (j : Shift J) (r : P.T)
    (h : ∀ σ, ‖P.eval (j,σ) r‖ = 1) : IsUnit r := by
  by_contra ne
  obtain ⟨M,hM,l⟩ := Ideal.exists_le_maximal (Ideal.span {r})
    (mt Ideal.span_singleton_eq_top.mp ne)
  have xi : P.X j ∈ M := by
    change P.Xi j ∈ M.under P.R
    rw [IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under P.R M),P.maximal]
    obtain ⟨a,b,_,_,e⟩ := P.Xi_eq j
    rw [e]
    exact sub_mem
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (dvd_pow_self _ (P.e_pos j).ne')
        (Ideal.subset_span (by simp))))
  have c : IsCoprime (P.X j) r := by
    rw [P.X_prod]
    exact IsCoprime.prod_left (fun σ _ => P.cop_beta_unit (h σ))
  obtain ⟨a,b,e⟩ := c
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (e ▸
    add_mem (M.mul_mem_left a xi) (M.mul_mem_left b (l (Ideal.subset_span (by simp))))))

variable (j : Shift J)
def cable : Subring (Gal(K/ℚ) → K) where
  carrier := {f | ∃ r : P.T, ∀ σ, P.eval (j,σ) r = v (σ (f σ))}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by rintro _ _ ⟨a, h⟩ ⟨b, k⟩; exact ⟨a + b, by simp [h, k]⟩
  mul_mem' := by rintro _ _ ⟨a, h⟩ ⟨b, k⟩; exact ⟨a * b, by simp [h, k]⟩
  neg_mem' := by rintro _ ⟨a, h⟩; exact ⟨-a, by simp [h]⟩

lemma cable_lift [PrismAPI] {f : Gal(K/ℚ) → K} (h : TensorLift p f) :
    f ∈ cable P j := by
  apply h; intro x hx
  constructor
  · obtain ⟨r,e⟩ := P.interpolate (s := Finset.univ) (g := fun σ => (j,σ)) (y := fun _ => x)
      (fun _ _ _ _ e => congrArg Prod.snd e) (fun σ _ => hx (PrismRaw.changeColor v σ))
      (fun _ _ _ _ _ => rfl) (fun _ => 1)
    refine ⟨r,fun σ => (eval_iff ..).mpr ?_⟩
    have := e σ (by simp)
    rwa [pow_one] at this
  · obtain ⟨r,e⟩ := P.ζ_lifts j x (hx v)
    exact ⟨Over.ofL K r,by simp [e]⟩

def liftUnit (f : Gal(K/ℚ) → K) : P.Tˣ :=
  Classical.epsilon (fun u => ∀ σ, P.eval (j, σ) u = v (σ (f σ)))

lemma lift_at [PrismAPI] {f : Gal(K/ℚ) → K} (h : TensorUnit p f) (σ) :
    P.atX (P.β (j,σ)) (P.ι (liftUnit P j f)) = P.atX (P.β (j,σ)) (P.κ (f σ)) := by
  rw [← eval_iff]
  apply Classical.epsilon_spec (p := fun u : P.Tˣ => ∀ σ, P.eval (j,σ) u = v (σ (f σ)))
  obtain ⟨r,e⟩ := cable_lift P j h.1
  obtain ⟨u,rfl⟩ := unit_of_code P j r (fun τ => by
    rw [e]; exact h.2 _ (PrismRaw.changeColor v τ))
  exact ⟨u,e⟩

end SignalLab
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NumberField WPrism

variable
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} (X : Cabin P)

variable {ι α : Type} [Fintype ι]

open Classical SignalLab

variable (f : α → Gal(K/ℚ) → K) (l : ι → α) (k : ι → ℤ)

def outer : Matrix ι ι P.F :=
  Matrix.diagonal (fun i => P.ι ((liftUnit P X.j (f (l i)))⁻¹ ^ k i : P.Tˣ))

def whirl (σ : Gal(K/ℚ)) : Matrix ι ι K := Matrix.diagonal (fun i => f (l i) σ ^ k i)

def trimNib := penNib (X.outer f l k)

lemma trim_cancel :
    (X.trimNib f l k).comp (X.trimNib f l (-k)) = .id := by
  have e : X.outer f l k * X.outer f l (-k) = 1 := by
    rw [outer,outer,Matrix.diagonal_mul_diagonal]
    ext i j; obtain rfl|ne := eq_or_ne i j
    · rw [Matrix.diagonal_apply_eq,← map_mul,← Units.val_mul,Pi.neg_apply,zpow_neg,
        mul_inv_cancel]; simp
    · simp [ne]
  rw [trimNib,trimNib,← penNib_mul,e,penNib_one]

lemma trim_preserves (L : P.Lattice) :
    lanes ι L ≤ (lanes ι L).comap (X.trimNib f l k) := by
  rw [trimNib,penNib_le]
  intro i j
  obtain rfl|ne := eq_or_ne i j
  · rw [outer,Matrix.diagonal_apply_eq]
    exact scale_ι ..
  · rw [outer,Matrix.diagonal_apply_ne _ ne,← map_zero P.ι]; exact scale_ι ..

variable {f}
variable (u : ∀ a, TensorUnit p (f a))

omit [Fintype ι] in
include u in
lemma whirl_ok (σ : Gal(K/ℚ)) (i j) (v : FinEmb K p) :
    ‖v (σ (whirl f l k σ i j))‖ ≤ 1 := by
  unfold whirl

  obtain rfl|ne := eq_or_ne i j
  · have h : ‖v (σ (f (l i) σ))‖ = 1 := (u (l i)).2 σ (PrismRaw.changeColor v σ)
    rw [Matrix.diagonal_apply_eq,map_zpow₀,map_zpow₀,norm_zpow,h,one_zpow]
  · simp [ne]

include u
variable [PrismAPI]

lemma outer_ratio (σ : Gal(K/ℚ)) :
    ∃ ξ : α → P.Fˣ,
      (∀ a, P.ι (P.β (X.j,σ)) ∣ (ξ a : P.F) - 1) ∧
      X.outer f l k * P.float (whirl f l k σ) =
        Matrix.diagonal (fun i => ((ξ (l i)^k i : P.Fˣ) : P.F)) := by
  have fu (a) : IsUnit (f a σ) := by
    rw [isUnit_iff_ne_zero]; intro h
    have := (u a).2 σ v; simp [h] at this
  let g a := liftUnit P X.j (f a)
  let ξ a := (Units.map P.ι.toMonoidHom ((g a)⁻¹)) *
    Units.map P.κ.toMonoidHom (fu a).unit
  refine ⟨ξ, fun a => P.atX_eq.mp ?_,?_⟩
  · change P.atX _ (P.ι ↑((g a)⁻¹) * P.κ (f a σ)) = _
    have e := lift_at P X.j (u a) σ
    rw [map_mul,← e,← map_mul,← map_mul,← Units.val_mul]

    simp [g]
  · ext i j; rw [outer,Matrix.diagonal_mul,whirl,float,Matrix.map_apply]
    obtain rfl|ne := eq_or_ne i j
    · rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
      unfold ξ
      rw [mul_zpow,← map_zpow,← map_zpow,Units.val_mul]
      congr 1
      change _ = P.κ (↑((fu _).unit ^ k i))
      simp
    · simp [ne]
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NumberField WPrism

variable
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} (X : Cabin P)

variable {ι α : Type} [Fintype ι]

open Classical SignalLab

variable (f : α → Gal(K/ℚ) → K) (l : ι → α) (k : ι → ℤ)

variable {f l k}
variable {A B : Matrix ι ι ℤ} {h : ℕ}
variable (uh : UniversalOrder A B l k h)

include uh

lemma order_here (r : P.F) (ξ : α → P.Fˣ)
    (d : ∀ a, r ∣ (ξ a : P.F) - 1) (i j : ι) :
    r^h ∣ (A.map (Int.castRingHom P.F) *
        Matrix.diagonal (fun s => ((ξ (l s)^k s : P.Fˣ) : P.F)) *
        B.map (Int.castRingHom P.F)) i j := by
  have u := uh P.F (Ideal.span {r}) ξ (fun a => Ideal.mem_span_singleton.mpr (d a)) i j
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at u
  rwa [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)] at u

variable [PrismAPI] (t : ∀ a, TensorUnit p (f a))
include t

lemma boost (W : Matrix ι ι P.F)
    (w : ∀ i j, P.Represents X.j X.m (W i j) (fun σ => whirl f l k σ i j)) (i j : ι) :
    P.ι (P.X X.j ^ min h X.m) ∣
      (A.map (Int.castRingHom P.F) *
        (X.outer f l k * (W * B.map (Int.castRingHom P.F)))) i j := by
  rw [← P.atX_zero, ← map_zero (P.atX _)]
  apply P.combine_B; intro σ; rw [map_zero]

  have e : (P.atX (P.B X.j (min h X.m) σ)).mapMatrix W =
      (P.atX (P.B X.j (min h X.m) σ)).mapMatrix (P.float (whirl f l k σ)) := by
    ext a b
    exact P.atX_mono (pow_dvd_pow _ (min_le_right h X.m)) (w a b σ)
  obtain ⟨ξ,d,m⟩ := X.outer_ratio l k t σ
  change (P.atX (P.B X.j (min h X.m) σ)).mapMatrix
    (A.map (Int.castRingHom P.F) * (X.outer f l k * (W * B.map (Int.castRingHom P.F)))) i j = _
  rw [map_mul,map_mul,map_mul,e,
    ← map_mul,← map_mul,← map_mul,← mul_assoc (X.outer f l k),m,
    RingHom.mapMatrix_apply,Matrix.map_apply,P.atX_zero, WPrism.B,map_pow,← mul_assoc]
  exact (pow_dvd_pow _ (min_le_left h X.m)).trans (order_here uh _ ξ d i j)

def spring (q : ℕ) := P.I (P.X X.j ^ min X.m (max q 1))

lemma boost_ghost (q : ℕ) {r} (w : X.Letter r (whirl f l k)) :
    lanes ι (X.spring q) ≤ (lanes ι (X.spring (q + h))).comap
      ((penNib (P.float (A.map (Int.castRingHom K)))).comp
        ((X.trimNib f l k).comp
          (r.comp (penNib (P.float (B.map (Int.castRingHom K))))))) := by
  have e (M : Matrix ι ι ℤ) : P.float (M.map (Int.castRingHom K)) =
      M.map (Int.castRingHom P.F) := by ext; simp [float]
  obtain ⟨W,rfl,w⟩ := w
  rw [trimNib,e,e,← penNib_mul,← penNib_mul,← penNib_mul,penNib_le]
  intro i j; apply scale_le.mpr
  intro x hx
  rw [spring,mem_I,P.atX_zero] at hx ⊢
  refine dvd_trans ?_ (mul_dvd_mul (X.boost uh t W w i j) hx)
  rw [← map_mul,← pow_add]
  exact map_dvd _ (pow_dvd_pow _ (by omega))
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NumberField WPrism

variable
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} {X Y Z : Cabin P}

variable [IsGalois ℚ K]

lemma frob_power (v : FinEmb K p) (k : ℕ) :
    ∀ x, ‖v x‖ ≤ 1 → ‖v ((frobeniusAt v ^ k) x) - v x ^ p.val ^ k‖ < 1 := by
  rw [← padAV_smul_pow _ _ _ (pow_ne_zero _ p.property.ne_zero)]
  intro x; rw [← Ideal.Quotient.eq,map_pow]; exact pad_frob_iter _ _ _

lemma collide_val {α : Type} {a b : Gal(K/ℚ) → α} {k : ℕ} {i j : Node K J}
    (h : j.1.val = i.1.val + k)
    (cb : ∀ g σ, IsInertia v g → b (g*σ) = b σ)
    (e : ∀ σ, a σ = b (frobeniusAt v ^ k * σ))
    (c : 0 < P.c i j) : a i.2 = b j.2 := by
  have m : IsInertia v (frobeniusAt v ^ k * i.2 * j.2⁻¹) := by
    intro x hx
    let y := j.2.symm x
    have t : j.2 y = x := by simp [y]
    have l : ‖v (i.2 y)‖ ≤ 1 := by rwa [← P.c_norm c, t]
    have r := P.c_residue c k h y l
    rw [t,norm_sub_rev] at r
    change ‖v ((frobeniusAt v ^ k) (i.2 y)) - v x‖ < 1

    rw [← sub_add_sub_cancel _ (v (i.2 y) ^ p.val ^ k)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (frob_power v k _ l) r)
  rw [e, ← cb _ j.2 m, inv_mul_cancel_right]

variable [PrismAPI]
variable {ι : Type} [Fintype ι]

lemma common {a b : Gal(K/ℚ) → Matrix ι ι K} {k : ℕ}
    (h : X.m = 0 ∧ Y.m = 0 ∨ X.j ≠ Y.j ∧ Y.j.val = X.j.val + k)
    (ia : ∀ (σ : Gal(K/ℚ)) i j, ‖v (σ (a σ i j))‖ ≤ 1)
    (ib : ∀ (σ : Gal(K/ℚ)) i j, ‖v (σ (b σ i j))‖ ≤ 1)
    (ca : ∀ g σ, IsInertia v g → a (g*σ) = a σ)
    (cb : ∀ g σ, IsInertia v g → b (g*σ) = b σ)
    (e : ∀ σ, a σ = b (frobeniusAt v ^ k * σ)) :
    ∃ r, X.Letter r a ∧ Y.Letter r b ∧ lanes ι P.O ≤ (lanes ι P.O).comap r := by
  have point (i j : ι) :
      ∃ t : P.T, P.Represents X.j X.m (P.ι t) (fun σ => a σ i j) ∧
        P.Represents Y.j Y.m (P.ι t) (fun σ => b σ i j) := by
    rcases h with ⟨x,y⟩|⟨ne,w⟩
    · rw [x,y]
      refine ⟨0,fun σ => ?_,fun σ => ?_⟩ <;> rw [B,pow_zero,atX_one,atX_one]
    let g : Gal(K/ℚ) ⊕ Gal(K/ℚ) → Node K J :=
      Sum.elim (fun σ => (X.j,σ)) (fun σ => (Y.j,σ))
    have inj : Function.Injective g := by
      rintro (σ|σ) (τ|τ) <;> simp [g,ne,Ne.symm ne]
    have co (u v) (c : 0 < P.c (g u) (g v)) : Sum.elim a b u = Sum.elim a b v := by
      rcases u with σ|σ <;> rcases v with τ|τ
      · exact collide_val (k := 0) (a := a) (by simp [g]) ca (by simp) c
      · exact collide_val (k := k) (by simpa [g]) cb e c
      · rw [P.c_symm] at c; exact (collide_val (k := k) (by simpa [g]) cb e c).symm
      · exact collide_val (k := 0) (a := b) (by simp [g]) cb (by simp) c
    obtain ⟨t,q⟩ := P.interpolate (s := Finset.univ) (y := fun u => Sum.elim a b u i j)
      inj.injOn (by rintro (σ|σ) _; exact ia ..; exact ib ..)
      (fun u _ v _ c => by rw [co u v c])
      (Sum.elim (fun _ => X.m) (fun _ => Y.m))
    exact ⟨t,fun σ => q (.inl σ) (by simp),fun σ => q (.inr σ) (by simp)⟩
  choose t x y using point
  let A := Matrix.of (fun i j => P.ι (t i j))
  exact ⟨penNib A,⟨A,rfl,x⟩,⟨A,rfl,y⟩,(penNib_le ..).mpr (fun _ _ => scale_ι _ _)⟩
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

lemma square_neg_hom {G : Scale} {σ : Sig G} {C : HX G σ} {X Y Z U : C.Obj}
    {f : X ⟶ₕ Y} {g : Z ⟶ₕ U} {a : X ⟶ₕ Z} {b : Y ⟶ₕ U}
    (h : b.comp f = g.comp a) : b.comp (-f) = (-g).comp a := by
  ext x
  rw [Hom.comp_apply,Hom.neg_apply,Hom.comp_apply,Hom.neg_apply,
    Hom.apply_neg,← Hom.comp_apply,h,Hom.comp_apply]

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

/-- Restriction by identity pen. -/
def shrinkGlass (s t r u p) := z.refract s t r u p 1

@[legal] theorem legal_shrinkGlass : Legal z.shrinkGlass := by unfold shrinkGlass; legal

variable {z} {s t : Slot} {k : ℕˢ}

namespace Hinge
variable (h : z.Hinge s t p k)
include h

lemma shrink_sights {r u} (l : r ≤ s) (m : u ≤ t) (g : z.Hinge r u p k) :
    (z.shrinkGlass s t r u p).comp (z.sightLo s t p) =
      (z.sightLo r u p).comp (z.clipHull s r p .canon) ∧
    (z.shrinkGlass s t r u p).comp (z.sightHi s t p) =
      (z.sightHi r u p).comp (z.clipHull t u p .canon) := by
  have a := h.refract g (Rod.sends_one.mpr (h.split.joint_mono l m g.split))
    (Rod.sends_one.mpr (inf_le_inf (z.berth_mono l _) (z.berth_mono m _)))

  constructor
  · refine (a.comp h.plot_Lo).eq_of
      (g.plot_Lo.comp (z.plot_clipHull h.has h.low z.valid_canon l)) ?_
    rw [one_mul,mul_one]
    exact (Wind.sends ..).mpr (h.split.polaris_mono l m g.split _)
  · refine square_neg_hom ((a.comp h.plot_aux).eq_of
      (g.plot_aux.comp (z.plot_clipHull h.has h.high z.valid_canon m)) ?_)
    rw [one_mul,mul_one,rim_swap]
    exact (Wind.sends ..).mpr (h.split.swap.polaris_mono m l g.split.swap _)
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {I : Type} [Fintype I]

/-- Single earth-preserving pen representing the two local actions. -/
def Duet (s t : Stamp) (M N : Msg k₀ p I) (r : A.Rod I I) :=
  A.Note s r M ∧ A.Note t r N ∧ A.earth I ≤ r.pull (A.earth I)

def duet (s t : Stamp) (M N : Msg k₀ p I) :=
  Classical.epsilon (A.Duet s t M N)

end Atlas
end

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

@[internal] def duet (s t : Slot) (M N : z.localMat p) : z.Pen p :=
  ★[A := z.atlas p,f := z.finite](letI := @Fintype.ofFinite _ f; A.duet s t M N)

variable {s t : Slot} {k : ℕˢ} {M N : z.localMat p}

lemma Hinge.duet {z : Boat} {M N : z.localMat p} (h : z.Hinge s t p k)
    (i : z.OkLocal M) (j : z.OkLocal N)
    (a : z.Coherent M) (b : z.Coherent N)
    (e : ∀ v σ, M v σ = N v (z.k.asHigh v k σ)) :
    z.Note s (z.duet s t M N) M ∧ z.Note t (z.duet s t M N) N ∧
      (z.duet s t M N).Sends z.earth z.earth := by
  rw [← Rod.pull_iff]
  have f := h.fit
  astd with f i j a b e
  change a₀.Duet s t M N (a₀.duet s t M N)
  unfold Atlas.duet; apply Classical.epsilon_spec

  classical
  have l (c : a₀.Chip) := Cabin.common (X := c.room s) (Y := c.room t) (k := k)
    (if y : c.Lit t then Or.inr ⟨(f.lt y).ne,f.step y⟩ else Or.inl (f.off y))
    (i c.v) (j c.v) (a c.v) (b c.v) (e c.v)
  choose r x y g using l
  exact ⟨r,x,y,g⟩

/-- Lens action (`beam`). -/
def shine (s t : Slot) (p : HPrime) (M N : z.localMat p) :=
  z.refract s t s t p (z.duet s t M N)

@[legal] theorem legal_shine : Legal z.shine := by unfold shine; legal

namespace Hinge
variable {z}

lemma shine_comm (h : z.Hinge s t p k)
    (i : z.OkLocal M) (j : z.OkLocal N)
    (a : z.Coherent M) (b : z.Coherent N)
    (e : ∀ v σ, M v σ = N v (z.k.asHigh v k σ)) :
    (z.shine s t p M N).comp (z.sightLo s t p) =
      (z.sightLo s t p).comp (z.carry s p .canon .canon M) ∧
    (z.shine s t p M N).comp (z.sightHi s t p) =
      (z.sightHi s t p).comp (z.carry t p .canon .canon N) := by
  obtain ⟨x,y,m⟩ := h.duet i j a b e
  have s₁ := x.stable .canon i (Or.inr a)
  have s₂ := y.stable .canon j (Or.inr b)
  have g := h.refract h (h.split.sends_joint m)
    ((s₁.on inf_le_left).inf (s₂.on inf_le_right))
  constructor
  · exact (g.comp h.plot_Lo).eq (h.plot_Lo.comp
      (z.cruise_note h.has h.low z.valid_canon z.valid_canon x s₁))
      (z.polaris_comm ..).symm
  · exact square_neg_hom ((g.comp h.plot_aux).eq (h.plot_aux.comp
      (z.cruise_note h.has h.high z.valid_canon z.valid_canon y s₂))
      (z.polaris_comm ..).symm)
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

lemma bow_part (l : t ≤ s) (x) (K : z.soil p) :
    (z.bow s.a x - z.bow t.a x).Sends K (z.ghost t) := by
  intro c y _
  by_cases h : c.Lit t
  · rw [Rod.sub_hit,bow,bow]
    by_cases k : c ∈ z.fog s.a x
    · rw [z.prune_on k,z.prune_on ((h.fog l x).mp k),sub_self]; simp
    · rw [z.prune_off k,z.prune_off ((h.fog l x).not.mp k),sub_self]; simp
  · exact z.ghost_all h _

def rotor (s p a) (x : ℝˢ) : RadialView (z.hull s p a).obj :=
  fun y => z.sail s s p a a (z.bow x y)

/-- Radial projectors on slot by arc masks. -/
def radar (s p a) := z.rotor s p a s.a

@[legal] theorem legal_rotor : Legal z.rotor := by unfold rotor; legal
@[legal] theorem legal_radar : Legal z.radar := by unfold radar; legal
variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha

lemma cruise_rotor (x y) : z.Cruise (z.rotor s p a x y) (z.bow x y) :=
  z.plot_sail hp hs hs ha ha (z.bow_sends ..)

lemma cruise_radar (x) : z.Cruise (z.radar s p a x) (z.bow s.a x) := z.cruise_rotor hp hs ha ..

lemma rotor_rainbow :
    z.Rainbow (z.hull s p a) (z.stern (p := p) s a) (z.bowtop s a)
      (z.rotor s p a) (z.bar*s.t) s.a s.b where
  model := z.model_hull hp hs ha
  legal := by legal
  sign x y := (z.cruise_rotor hp hs ha x y).paints
  pos := s.a_pos
  le := s.lt.le
  cap := s.b_le.trans (by rw [mul_comm]; gcongr <;> trop)
  md := by trop
  density c hc := by
    rw [stern,bowtop,←stroke_four_two,Wind.swap,density_wind]
    exact z.density_gust hs (by trop) (z.beats_bar p) a c (Cell.fog_lit.mp hc)
  total := by
    rw [mul_assoc, ←s.full.muOn,s.muOn_full]
    exact (z.model_hull hp hs ha).size.trans (z.vol_stern hp hs a)

lemma radar_on : (z.radar s p a).On s.a s.b := (z.rotor_rainbow hp hs ha).on

lemma radar_rank {x y} (c : s.Cell x y) :
    ((z.radar s p a).slice x y).range.dim = z.B * (z.unit * z.G.res (s.muOn x y)) := by
  have k := z.rotor_rainbow hp hs ha
  rw [radar,k.slice c.1 c.2.1 c.2.2]
  have d := k.dim c.1 c.2.1 c.2.2
  rw [mul_assoc,←c.muOn] at d
  rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
  rw [z.payload (by trop)]; exact (Scale.res_eq d.symm).symm

lemma clipHull_radar (l : t ≤ s) (x) :
    (z.clipHull s t p a).comp (z.radar s p a x) =
      (z.radar t p a x).comp (z.clipHull s t p a) := by
  have h := z.plot_clipHull hp hs ha l
  refine (h.comp (z.cruise_radar hp hs ha x)).eq_of
    ((z.cruise_radar hp (hs.mono l) ha x).comp h) ?_
  rw [one_mul,mul_one]
  exact (z.bow_part l x _).to (z.ghost_stern ..)

include hb

lemma radar_carry {A : z.localMat p} (h : z.Visa s a b A) (x) :
    (z.radar s p b x).comp (z.carry s p a b A) =
      (z.carry s p a b A).comp (z.radar s p a x) :=
  let k := z.cruise_poem hp hs ha hb h
  ((z.cruise_radar hp hs hb x).comp k).eq (k.comp (z.cruise_radar hp hs ha x)) (z.bow_comm ..)

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

variable [PrismAPI] (z : Boat) [Fair z]

/-- New hot operations. -/
abbrev stencil : Printing z.toSheets :=
  { z.printing with
    Y s p a := (z.hull s p a).obj
    ey := z.launch
    resY := z.clipHull
    radY := z.radar

    permit := z.permits
    fly := z.carry
    cost s p m := z.unit * z.wharf s p m

    Y₂ s p := (z.hull₂ s p).obj
    ey₂ := z.launch₂
    ver₂ := z.upright₂
    res₂ := z.clipHull₂
    tray := z.basket
    pour := z.drain

    Lens s t p := (z.glass s t p).obj
    lo := z.sightLo
    hi := z.sightHi
    focus := z.shrinkGlass
    beam := z.shine

    cut := z.snip
    arc := z.lunar

    legal_Y := by legal
    legal_ey := by legal
    legal_resY := by legal
    legal_radY := by legal
    legal_fly := by legal
    legal_cost := by legal
    legal_Y₂ := by legal
    legal_ey₂ := by legal
    legal_ver₂ := by legal
    legal_res₂ := by legal
    legal_tray := by legal
    legal_pour := by legal
    legal_Lens := by legal
    legal_lo := by legal
    legal_hi := by legal
    legal_focus := by legal
    legal_beam := by legal
    legal_cut := by legal
    legal_arc := by legal

  }

/-- Plates with these operations. -/
abbrev press := z.hoist z.stencil

lemma mild {x y : ℝˢ} (h : x ≤ₐ[z.sharp.v] y) : x ≤ₐ[z.G.v] y := z.sharp_eq ▸ h

lemma mildEq {x y : ℝˢ} (h : x =ₐ[z.sharp.v] y) : x =ₐ[z.G.v] y := z.sharp_eq ▸ h

variable {z} {s : Slot} {p : HPrime} {a b : Mode} {A : z.localMat p}

lemma flies_iff : z.press.Flies s p a b A ↔ z.Visa s a b A := z.permits_spec ..

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

section
omit [PrismAPI]

lemma slab_count (hp : z.Has p) (k : ℕˢ) (t : Slot) :
    ∃ n : ℕˢ, t.m z.n ≤ p.nat ^ k * n ∧
      z.fare p n =ₐ[z.G.v] t.t / p.num ^ k * p.log := by
  have g : 1 ≤ p.num ^ k := by
    standardize; exact one_le_pow₀ (by exact_mod_cast p.property.one_lt.le)
  refine ⟨z.step p (z.ask p t / p.num^k), ?_,?_⟩
  · generalize h : z.step _ _ = n
    rw [← show ((t.m z.n : ℤˢ) ≤ ((p.nat ^ k * n : ℕˢ) : ℤˢ)) ↔
        t.m z.n ≤ p.nat^k * n from by
      standardize; exact_mod_cast Iff.rfl,← z.fare_mono p]
    calc
      _ ≤ p.num^k * z.fare p n := (div_le_iff₀' (by trop)).mp
        (by rw [← h]; exact (z.fare_step ..).1)
      _ = _ := by standardize; push_cast; ring
  · rw [div_mul_eq_mul_div]
    refine (z.step_approx hp (by trop)).trans ?_
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact (z.ask_approx hp t).mul_right (by trop)

lemma fare_add_nat (p) (a b : ℕˢ) :
    z.fare p (a + b : ℕˢ) = z.fare p a + z.fare p b := by
  rw [← z.fare_add]; standardize; simp

lemma sub_le_fare_nat (p) (a b : ℕˢ) :
    z.fare p a - z.fare p b ≤ z.fare p (a - b : ℕˢ) := by
  rw [sub_le_iff_le_add,← z.fare_add_nat,z.fare_mono]
  standardize; omega

end
variable {z} {s t : Slot} {k : ℕˢ}

namespace Pairing
variable (h : z.Pairing s t p k)
include h

lemma slit_high_above :
    ∃ g : ℕˢ, z.fare p g =ₐ[z.G.v] (s.t + t.t / p.num^k) * p.log ∧
      z.ballast g ◃ z.plain (p := p) t ≤ z.slit t s := by
  obtain ⟨n,a,b⟩ := z.slab_count h.has k t
  refine ⟨s.m z.n + n,?_,?_⟩
  · rw [add_mul,z.fare_add_nat]; exact (z.ask_approx h.has s).add b
  refine z.through_lit (z.ghost_slit ..) (fun c y => ?_)
  have f := h.fit
  astd with f y a; simp only [lane_reduce,zpow_natCast,← (f.on y).2.1]
  exact Cabin.slit_upper (f.lt y) (c.P.e_scale k (f.step y)).ge (by rwa [(f.on y).2.2])

lemma slit_high_below :
    ∃ g : ℕˢ, (s.t - t.t / p.num^k) * p.log ≤ₐ[z.G.v] z.fare p g ∧
      z.slit t s ≤ z.ballast g ◃ z.plain (p := p) t := by
  obtain ⟨n,a,b⟩ := z.slab_count h.has k t
  refine ⟨s.m z.n - n,?_,?_⟩
  · have l : z.ask p s - z.fare p n ≤ z.fare p (s.m z.n - n : ℕˢ) :=
      z.sub_le_fare_nat ..
    rw [sub_mul]; trop [z.ask_approx h.has s]
  refine z.through_lit (z.ghost_wind_berth ..) (fun c y => ?_)
  have f := h.fit
  astd with f y a; simp only [lane_reduce,zpow_natCast,← (f.on y).2.1]
  exact Cabin.slit_lower (f.lt y) (c.P.e_scale k (f.step y)).ge (by rwa [(f.on y).2.2])
end Pairing

end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX

namespace Boat
open Params
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha

lemma tiny_power {e : ℕˢ} (l : z.fare p e =ₐ[z.G.v] 0) :
    (z.rowPower s p a e).range = ⊤ := by
  have ml : z.load e =ₐ[z.G.v] 0 := by rw [z.fare_eq] at l; trop
  have g : z.stroke 4 ◃ z.berth (p := p) s a ≤ z.ballast e ◃ z.berth s a :=
    (z.stroke_anti (show (1:ℕˢ) ≤ 4 by norm_num) _).trans
      (z.stroke_one_ballast hp hs a (by trop))
  have m := z.model_hull hp hs ha
  have d := m.leak m.marks_top m.le le_rfl (z.marks_power hp hs ha e)
    (by rw [wake_eq]; exact le_sup_left)
  rw [wake,sup_of_le_right g,bowtop,Wind.vol,← z.debt_eq (z.ballast_le_nat ..)] at d
  have := d.trans (z.debt_ballast hp hs (by trop) a)
  exact top_unique (HX.Obj.Sub.leak_eq_zero.mp (by rw [← div_left_inj' z.unit_pos.ne',zero_div]; rtrop))

lemma rowPower_add (e f) : z.rowPower s p a (e+f) =
    (z.rowPower s p a e).comp (z.rowPower s p a f) := by
  refine (z.cruise_power hp hs ha _).eq
    ((z.cruise_power hp hs ha _).comp (z.cruise_power hp hs ha _)) ?_
  rw [← Wind.pen_mul,← ballast_add,
    show ((e+f : ℕˢ) : ℤˢ) = e + f by standardize; simp]

lemma rowPower_anti {e f : ℕˢ} (l : z.fare p e ≤ₐ[z.G.v] z.fare p f) :
    (z.rowPower s p a f).range ≤ (z.rowPower s p a e).range := by
  rcases le_total e f with g|g
  · exact (z.marks_power hp hs ha _).le (z.marks_power hp hs ha _)
      (z.wake_le (z.ballast_anti (by standardize with g; exact_mod_cast g) _))
  obtain ⟨d,rfl⟩ : ∃ d, e = f + d := by standardize with g; exact Nat.exists_eq_add_of_le g
  rw [z.fare_add_nat] at l
  have k := z.tiny_power hp hs ha (e := d) (by trop [z.fare_nonneg p d])
  rw [z.rowPower_add hp hs ha]
  unfold Hom.range at *
  rw [Hom.image_comp,k]

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {z} {s t : Slot} {k : ℕˢ}

namespace Hinge
variable (h : z.Hinge s t p k)
include h

lemma fourth_slits :
    z.stroke 4 ◃ z.plain (p := p) s ≤ z.slit s t ∧
    z.stroke 4 ◃ z.plain (p := p) t ≤ z.slit t s := by
  have l : (1 : ℕˢ) ≤ 4 := by norm_num
  exact ⟨(z.stroke_anti l _).trans h.stroke_slits.1,(z.stroke_anti l _).trans h.stroke_slits.2⟩

lemma ker_Hi_above {e : ℕˢ} (l : (s.t + t.t / p.num^k) * p.log ≤ₐ[z.G.v] z.fare p e) :
    (z.rowPower t p .canon e).range ≤ (z.sightHi s t p).ker := by
  obtain ⟨g,c,a⟩ := h.slit_high_above
  exact (z.rowPower_anti h.has h.high z.valid_canon
    (e := g) (by trop)).trans
      ((z.marks_power h.has h.high z.valid_canon g).le h.marks_Hi
        (Wind.mono _ (sup_le h.fourth_slits.2 a)))

lemma ker_Hi_below {e : ℕˢ} (l : z.fare p e ≤ₐ[z.G.v] (s.t - t.t / p.num^k) * p.log) :
    (z.sightHi s t p).ker ≤ (z.rowPower t p .canon e).range := by
  obtain ⟨g,c,a⟩ := h.slit_high_below
  exact (h.marks_Hi.le (z.marks_power h.has h.high z.valid_canon g)
    (Wind.mono _ (a.trans le_sup_right))).trans
      (z.rowPower_anti h.has h.high z.valid_canon (by trop))

lemma ker_Lo_above :
    (z.hull s p .canon).obj.rollIm (z.G.res ((t.t+s.t)*p.log/t.a)) ≤
      (z.sightLo s t p).ker := by
  have hs := h.low; have ht := h.high; have hp := h.has
  obtain ⟨d,u,r⟩ := z.pulse_high (p := p) ht (by trop) (by trop)
    (show z.ask p s + z.ask p t ≤ₐ[z.G.v] ((t.t+s.t)*p.log/t.a)*t.a by
      rw [div_mul_cancel₀ _ t.a_pos.ne',add_mul]
      trop [z.ask_approx hp s,z.ask_approx hp t])
  exact (z.marks_hull_roll hp hs z.valid_canon u).le h.marks_Lo
    (Wind.mono _ (sup_le h.fourth_slits.1 (h.slits_u r).1))

lemma ker_Lo_below :
    (z.sightLo s t p).ker ≤
      (z.hull s p .canon).obj.rollIm (z.G.res ((t.t-s.t)*p.log/t.b)) := by
  have hs := h.low; have ht := h.high; have hp := h.has
  rcases le_or_gt (z.G.res ((t.t-s.t)*p.log/t.b)) 0 with neg|pos
  · rw [rollIm_nonpos' _ neg]; exact le_top
  obtain ⟨d,u,r⟩ := z.pulse_low (p := p) ht (by trop) pos
    (x := z.ask p t - z.ask p s) (by
      rw [div_mul_cancel₀ _ t.b_pos.ne',sub_mul]
      trop [z.ask_approx hp s,z.ask_approx hp t])
  exact h.marks_Lo.le (z.marks_hull_roll hp hs z.valid_canon u)
    (Wind.mono _ ((h.slit_u r).trans le_sup_right))

lemma ker_Lo_layer {w : Slot} (l : w ≤ s) (e : w.I = s.I) :
    (z.sightLo s t p).ker ⊓ (z.clipHull s w p .canon).ker ≤
      (z.hull s p .canon).obj.rollIm (z.G.res ((t.t - (s.t-w.t))*p.log/t.b)) := by
  have hs := h.low; have ht := h.high; have hp := h.has; have hw := hs.mono l
  rcases le_or_gt (z.G.res ((t.t - (s.t-w.t))*p.log/t.b)) 0 with neg|pos
  · rw [rollIm_nonpos' _ neg]; exact le_top
  obtain ⟨d,u,r⟩ := z.pulse_low (p := p) ht (by trop) pos
    (x := z.ask p t + z.ask p w - z.ask p s) (by
      rw [div_mul_cancel₀ _ t.b_pos.ne',sub_mul,sub_mul]
      trop [z.ask_approx hp s,z.ask_approx hp t,z.ask_approx hp w])
  refine (h.marks_Lo.inf (z.plot_clipHull hp hs z.valid_canon l).ker).le
    (z.marks_hull_roll hp hs z.valid_canon u) ?_
  rw [Rod.one_pull,stern,← z.stroke_two_four,wake,← Wind.inf,Wind.le_iff,
    ← z.berth_pad l .canon,Wind.sup,z.ghost_wind,
    inf_comm,sup_inf_assoc_of_le _ h.fourth_slits.1,inf_comm]
  exact sup_le_sup le_rfl (h.slit_layer l e r)
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX

namespace Boat
open Params
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

lemma CanDraw.plot {z : Boat} [Fair z] {X Y : z.Stage} {K L P Q : z.soil p} {r}
    (h : CanDraw X Y K L P Q r) : Plot X Y h.draw K L P Q r :=
  ⟨h.paints,h.source,h.target.fits,h.low,h.high⟩

@[internal] abbrev keelLens (s t : Slot) : z.soil p := z.stroke 6 ◃ z.joint s t

/-- Slot-window analogue at joint lattice. -/
def deckPair (s t : Slot) (p : HPrime) :=
  z.theater (z.keelLens (p := p) s t) (z.rimLens s t)
variable {z} {s t : Slot} {k : ℕˢ}

namespace Hinge
variable (h : z.Hinge s t p k)
include h

lemma model_deckPair :
    Model (z.deckPair s t p) (z.keelLens (p := p) s t) (z.rimLens s t) :=
  z.theater_model h.has (h.joint_sea (by norm_num))
    (z.stroke_anti (by norm_num) _)
    ((z.gust_le ..).trans (h.split.joint_roof _))

lemma canPort :
    CanDraw (z.deckPair s t p) (z.hull s p .canon)
      (z.keelLens (p := p) s t) (z.rimLens s t) (z.stern s .canon) (z.bowtop s .canon) 1 :=
  ⟨h.model_deckPair.fits,h.air.portSide,
    Rod.sends_one.mpr (Wind.mono _ (z.joint_plain ..)),
    Rod.sends_one.mpr (Wind.mono _ (z.joint_plain ..))⟩

lemma canStar :
    CanDraw (z.deckPair s t p) (z.hull t p .canon)
      (z.keelLens (p := p) s t) (z.rimLens s t) (z.stern t .canon) (z.bowtop t .canon) 1 :=
  let a := (z.joint_le (p := p) s t).trans inf_le_right
  ⟨h.model_deckPair.fits,h.air.starSide,
    Rod.sends_one.mpr (Wind.mono _ a),Rod.sends_one.mpr (Wind.mono _ a)⟩

lemma fullPort : h.canPort.draw.Surjective := by
  refine h.canPort.plot.surj h.model_deckPair h.air.portSide ?_
  rw [Rod.one_send,rimLens,bowtop,← plain,z.plain_eq,Wind.sup,z.ghost_wind]
  exact sup_le ((Wind.mono _ (z.earth_joint ..)).trans le_sup_right)
    ((z.ghost_stern ..).trans le_sup_left)

lemma fiberComm :
    (z.sightLo s t p).comp h.canPort.draw = (z.sightHi s t p).comp h.canStar.draw := by
  rw [sightHi,
    show (- (z.sightAux s t p)).comp _ = -( (z.sightAux s t p).comp h.canStar.draw) from
      Hom.ext (fun _ => by simp [Hom.neg_apply,Hom.comp_apply]),
    eq_neg_iff_add_eq_zero]
  have g := (h.plot_Lo.comp h.canPort.plot).add (h.plot_aux.comp h.canStar.plot)
  refine g.paints.eq_of (g.target.paints_zero _) g.source g.target ?_
  rw [mul_one,mul_one]
  intro c x hx
  rw [Rod.sub_hit,Rod.zero_hit,sub_zero]
  exact ((Wind.sends ..).mpr h.split.sends_sum) hx

lemma fiberFill :
    (z.sightHi s t p).ker ≤ h.canStar.draw.image h.canPort.draw.ker := by
  have a := h.model_deckPair.marks_top.inf h.canPort.plot.ker
  rw [top_inf_eq,Rod.one_pull] at a
  have b := h.canStar.paints.image h.model_deckPair h.air.starSide a
    (le_inf h.model_deckPair.le (Rod.sends_one.mp h.canPort.low)) inf_le_left
    h.canStar.low (h.canStar.high.on inf_le_left)
  refine h.marks_Hi.le b ((Wind.mono _ h.split.swap.slit_fill).trans ?_)
  rw [Rod.one_send,Wind.sup, Wind.inf,z.ghost_wind,z.ghost_wind,z.joint_swap]
  exact sup_le_sup (z.ghost_stern ..) (inf_le_inf le_rfl (z.ghost_stern ..))
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX

lemma paired_range {G : Scale} {σ : Sig G} {C : HX G σ} {X Y Z U : C.Obj}
    {f : X ⟶ₕ Y} {g : X ⟶ₕ Z} {a : Y ⟶ₕ U} {b : Z ⟶ₕ U}
    (h : a.comp f = b.comp g) (onto : f.Surjective) (fill : b.ker ≤ g.image f.ker) :
    (f.pair g).range = (a.copair (-b)).ker := by
  ext v
  rw [Hom.mem_range,Hom.mem_ker,Hom.copair_apply,Hom.neg_apply,← sub_eq_add_neg,sub_eq_zero]
  constructor
  · rintro ⟨x,rfl⟩
    rw [Hom.pair_apply,HX.Obj.El.fst_pair,HX.Obj.El.snd_pair,
      ← Hom.comp_apply,h,Hom.comp_apply]
  · intro l
    obtain ⟨x,e⟩ := onto v.fst
    have k : v.snd - g x ∈ₕ b.ker := by
      rw [Hom.mem_ker,Hom.apply_sub,sub_eq_zero,← l,← e,← Hom.comp_apply,h,Hom.comp_apply]
    obtain ⟨y,p,q⟩ := Hom.mem_image.mp (fill k)
    exact ⟨y+x, by rw [Hom.pair_apply,Hom.apply_add,Hom.apply_add,q,sub_add_cancel,
      Hom.mem_ker.mp p,e,zero_add]; simp⟩

namespace Boat
open Params
variable [PrismAPI] {z : Boat} [Fair z] {p : HPrime}
variable {s t : Slot} {k : ℕˢ} {x : ℝˢ}

namespace Hinge
variable (h : z.Hinge s t p k) (hx : z.Width x)
include h hx

lemma canPair :
    CanDraw (z.stageY p x) (z.deckPair s t p) (z.tailstock (p := p)) z.stock
      (z.keelLens s t) (z.rimLens s t) 1 := by
  have m := h.model_deckPair
  refine ⟨z.master_fitsY h.has hx.strip,m,Rod.sends_one.mpr ?_,Rod.sends_one.mpr ?_⟩
  · exact sup_le m.low (by rw [stroke_two_four]; exact Wind.mono _ (z.earth_joint ..))
  · exact sup_le m.high (Wind.mono _ (z.earth_joint ..))

lemma toPort : h.canPort.draw.comp (h.canPair hx).draw = z.launch s p x :=
  (h.canPort.plot.comp (h.canPair hx).plot).eq (z.plot_launch h.has h.low hx.strip) (one_mul _)

lemma toStar : h.canStar.draw.comp (h.canPair hx).draw = z.launch t p x :=
  (h.canStar.plot.comp (h.canPair hx).plot).eq (z.plot_launch h.has h.high hx.strip) (one_mul _)

lemma sights_launch :
    (z.sightLo s t p).comp (z.launch s p x) = (z.sightHi s t p).comp (z.launch t p x) := by
  rw [← h.toPort hx,← h.toStar hx,← Hom.comp_assoc,h.fiberComm,Hom.comp_assoc]

lemma fullJoint (l : (s.t+t.t)*p.log ≤ₐ[z.G.v] x) :
    ((h.canPair hx).draw.comp (z.lunar p x s.a s.b)).Surjective := by
  have hs := h.low; have ht := h.high; have hp := h.has
  exact z.floodArc hx h.model_deckPair (h.canPair hx).paints (z.earth_joint ..)
    (h.split.joint_roof _) (fun c off => h.off_joint ((h.fit.lit c).not.mp off) _)
    (fun _ _ hy m _ => h.joint_extra hy m (by rtrop))

lemma sights_fill (l : (s.t+t.t)*p.log ≤ₐ[z.G.v] x) :
    ((z.launch s p x).pair (z.launch t p x)).image (z.lunar p x s.a s.b).range =
      ((z.sightLo s t p).copair (-(z.sightHi s t p))).ker := by
  have e : (z.launch s p x).pair (z.launch t p x) =
      (h.canPort.draw.pair h.canStar.draw).comp (h.canPair hx).draw := by
    rw [← h.toPort hx,← h.toStar hx]; ext; simp [Hom.pair_apply,Hom.comp_apply]
  have b := Hom.range_eq_top_iff.mpr (h.fullJoint hx l)
  unfold Hom.range at b ⊢
  rw [e,Hom.image_comp,← Hom.image_comp (h.canPair hx).draw,b]
  exact paired_range h.fiberComm h.fullPort h.fiberFill
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}
variable {r : z.Pen p}

/-- Cleared after one stroke. -/
@[internal] def Prepaid (s : Slot) (r : z.Pen p) :=
  ((z.stroke 1).pen * r).Sends (z.plain s) (z.plain s)

/-- Address uncertainty. -/
@[internal] def draft (s : Slot) : z.soil p :=
  (z.stroke 1).pen.pull (z.baseboard s)

lemma draft_eq (s) : z.draft (p := p) s = z.stroke 7 ◃ z.plain s := by
  rw [draft,Wind.pull,baseboard,show (8:ℕˢ) = 1+7 by norm_num, stroke_add,Wind.mul,Wind.inv]

lemma base_draft (s) : z.baseboard (p := p) s ≤ z.draft s := by
  rw [draft_eq]; exact z.stroke_anti (by norm_num) _

lemma Prepaid.base {z : Boat} {r : z.Pen p} (h : z.Prepaid s r) :
    r.Sends (z.baseboard s) (z.draft s) := by
  rw [draft,←Rod.pull_iff,←Rod.mul_pull,Rod.pull_iff]
  exact (Wind.sends ..).mpr h
variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha hb

lemma prepaid (k : r.Sends (z.berth s a) (z.berth s b)) : z.Prepaid s r := by
  replace k := (Wind.sends (z.ballast (-a.shift)) ..).mpr k
  rw [← berth_twist, ← berth_twist] at k
  refine Rod.Sends.mul ?_ (k.on (z.berth_shape (by standardize; exact Fin.zero_le _) (by simp) s))
  rw [← Rod.send_iff]
  refine z.one_inward hp hs ?_ (by trop)
  unfold Light; rw [Mode.shift_twist, load_add,show z.load (-a.shift) = -z.load a.shift by standardize; simp [neg_div]]; trop

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX Params

namespace Boat
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {A B : z.localMat p} {r : z.Pen p}

/-- Like carry; now for the double hull. -/
def carry₂ (s p) (A : z.localMat p) :=
  z.sail₂ s s p (z.poem s A)

@[legal] theorem legal_carry₂ : Legal z.carry₂ := by unfold carry₂; legal

variable (hp : z.Has p) (hs : z.Live s)
include hp hs

lemma twin_note (n : z.Note s r A) (h : r.Sends (z.plain s) (z.plain s)) :
    z.Cruise₂ (z.carry₂ s p A) r := by
  have e := (z.note_poem s A).agree n
  refine (z.plot_sail₂ hp hs hs ?_).congr ((e _).to (z.ghost_for ..))
  intro c x m
  have := (((e _).to (z.ghost_le ..)) m).add (h m)
  rwa [Rod.sub_hit,sub_add_cancel] at this

lemma twin_visa (h : z.Visa s .canon .canon A) (n : z.Note s r A) :
    z.Cruise₂ (z.carry₂ s p A) r :=
  z.twin_note hp hs n (h.sends n)

lemma twin_poem (h : z.Visa s .canon .canon A) :
    z.Cruise₂ (z.carry₂ s p A) (z.poem s A) :=
  z.twin_visa hp hs h (z.note_poem s A)

lemma carry₂_one : z.carry₂ s p 1 = Hom.id _ :=
  (z.twin_note hp hs (z.note_one s) (Rod.sends_one.mpr le_rfl)).eq
    (z.model_hull₂ hp hs).idPlot rfl

lemma carry₂_add (h : z.Visa s .canon .canon A) (k : z.Visa s .canon .canon B) :
    z.carry₂ s p (A+B) = z.carry₂ s p A + z.carry₂ s p B :=
  (z.twin_visa hp hs (h.add k) ((z.note_poem s A).add (z.note_poem s B))).eq
    ((z.twin_poem hp hs h).add (z.twin_poem hp hs k)) rfl

lemma carry₂_mul (h : z.Visa s .canon .canon A) (k : z.Visa s .canon .canon B) :
    z.carry₂ s p (A*B) = (z.carry₂ s p A).comp (z.carry₂ s p B) :=
  (z.twin_visa hp hs (h.mul k) ((z.note_poem s A).mul (z.note_poem s B))).eq
    ((z.twin_poem hp hs h).comp (z.twin_poem hp hs k)) rfl

lemma clipHull_carry₂ (l : t ≤ s) (h : z.Visa s .canon .canon A) :
    (z.clipHull₂ s t p).comp (z.carry₂ s p A) =
      (z.carry₂ t p A).comp (z.clipHull₂ s t p) :=
  ((z.plot_clipHull₂ hp hs l).comp (z.twin_poem hp hs h)).eq
    ((z.twin_visa hp (hs.mono l) (h.mono l) ((z.note_poem s A).mono l)).comp
      (z.plot_clipHull₂ hp hs l)) (by simp)

lemma carry₂_mask (U) (f : IPred (z.k.fin p)) :
    (z.carry₂ s p (z.mask f)).image U ≤ U := by
  have h := z.twin_note hp hs (z.note_mask f s) (z.prune_sends ..)
  exact h.paints.prunes h.source U

lemma carry₂_ver {M} (ok : z.OK M) :
    z.carry₂ s p (z.vertical p M) = z.upright₂ s p M :=
  (z.twin_note hp hs (z.note_nib ..) (z.nib_berth ok ..)).eq
    (z.cruise_upright₂ hp hs ok) rfl

lemma carry_drain {q a b} (hq : z.Seat q) (ha : z.Valid a) (hb : z.Valid b)
    (h : z.Visa s .canon .canon A) (k : z.Visa s a b A) :
    Mounts (z.carry₂ s p A) (z.carry s p a b A) (z.drain s p q a) (z.drain s p q b) :=
  z.drain_mount hp hs hq ha hb hs (z.twin_poem hp hs h) (z.cruise_poem hp hs ha hb k)

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj

lemma mul_paint {o} (r s : z.Pen p) (v : z.Dye p o) :
    (r*s).paint v = r.paint (s.paint v) := Rod.comp_paint ..

lemma one_paint {o} (v : z.Dye p o) :
    (1 : z.Pen p).paint v = v := Rod.id_paint ..
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)
variable {q : ℕˢ} (hq : z.Seat q)
variable (ha : z.Valid a) (hb : z.Valid b)

variable {o : Obs z.G}
include hp hs hq

lemma draft_into (hb : z.Valid b) :
    (z.winch (p := p) q)⁻¹.pen.Sends (z.draft s) (z.stern s b) := by
  rw [← Rod.pull_iff,Wind.pull,inv_inv,winch_stern,draft_eq]
  exact z.stroke_inward hp hs (by trop) (z.light_rewind hq (by trop)) (by norm_num)

include ha hb

lemma drain_carries {f : (z.hull s p a).obj ⟶ₕ (z.hull s p b).obj} {r}
    (g : z.Cruise f r)
    {i j : z.Bit o} (h : Tint (z.draft s) (r.paint (z.dyeHot p i)) (z.dyeHot p j))
    (hi : i ∈ₕ (z.basket s p q a).obj.num)
    (hj : j ∈ₕ (z.basket s p q b).obj.num) :
    f (z.drain s p q a ((z.basket s p q a).obj.view i hi)) =
      z.drain s p q b ((z.basket s p q b).obj.view j hj) := by
  have x := g.comp (z.plot_drain hp hs hq ha)
  have y := z.plot_drain hp hs hq hb
  obtain ⟨k,hk,e⟩ := (z.hull s p b).rep (z.drain s p q b
    ((z.basket s p q b).obj.view j hj))
  rw [e, ← Hom.comp_apply]
  refine (x.paints.iff x.target hi hk).mpr ?_
  rw [← Wind.comm,mul_paint]
  exact ((z.draft_into hp hs hq hb).tint h).trans (y.paints e)

variable {x y : ℝˢ} {A : z.branch}
variable (hx : z.Width x) (hy : z.Width y)
variable (cheap : z.CheapB A)
variable (visa : z.Visa s a b (z.atPrime p A))

include hx hy cheap visa

lemma spill_elem {v w : z.Bit o} (pair : v.pair w ∈ₕ z.red₂ p (z.MM s x y A)) {hv hw}
    {i : (z.basket s p q a).obj.El o} {j : (z.basket s p q b).obj.El o}
    (e : z.launch₂ s p x ((z.stage₂ p x).view v hv) = (z.basket s p q a).inc i)
    (f : z.launch₂ s p y ((z.stage₂ p y).view w hw) = (z.basket s p q b).inc j) :
    z.carry s p a b (z.atPrime p A) (z.drain s p q a i) = z.drain s p q b j := by
  induction i using El.ind
  induction j using El.ind
  rw [Sub.inc_view] at e f
  have l := z.plot_launch₂ hp hs hx.strip
  have m := z.plot_launch₂ hp hs hy.strip
  have s₁ := l.paints e; have s₂ := m.paints f
  rw [one_paint] at s₁ s₂
  have n := z.note_poem s (z.atPrime p A)
  have paid := z.prepaid hp hs ha hb (visa.sends n)
  have h : Tint (z.draft s) ((z.poem s (z.atPrime p A)).paint (z.dyeHot p v)) (z.dyeHot p w) :=
    z.duplex hp hs hx hy cheap pair n paid
  exact z.drain_carries hp hs hq ha hb (z.cruise_visa hp hs ha hb visa n)
    ((paid.base.tint s₁.symm).trans (h.trans (s₂.mono (z.base_draft s)))) _ _

lemma spill_graph :
    ((z.drain s p q a).prod (z.drain s p q b)).image
      (((z.basket s p q a).inc.prod (z.basket s p q b).inc).preimage
        (((z.launch₂ s p x).prod (z.launch₂ s p y)).image
          (((z.stage₂ p x).obj ×ₕ (z.stage₂ p y).obj).hull (z.red₂ p (z.MM s x y A))))) ≤
      (z.carry s p a b (z.atPrime p A)).graph := by
  rw [Sub.le_iff]
  intro point m
  rw [Hom.mem_image,El.exists_pair] at m
  obtain ⟨i,j,h,rfl⟩ := m
  rw [Hom.prod_apply,El.fst_pair,El.snd_pair,Hom.pair_mem_graph]
  rw [Hom.mem_preimage,Hom.prod_apply,El.fst_pair,El.snd_pair,Hom.mem_image] at h
  obtain ⟨_,m,e⟩ := h
  rw [mem_hull,Pin.exists_pair] at m
  obtain ⟨v,w,pair,num,rfl⟩ := m
  have both : v ∈ₕ (z.stage₂ p x).obj.num ∧ w ∈ₕ (z.stage₂ p y).obj.num := by
    simpa [HX.Obj.prod] using num
  rw [Hom.prod_apply,El.pair_inj,← El.pair_view _ _ both.1 both.2,El.fst_pair,El.snd_pair] at e
  exact z.spill_elem hp hs hq ha hb hx hy cheap visa pair e.1 e.2

omit hq ha hb visa

lemma spill_graph₂ (cert : z.Visa s .canon .canon (z.atPrime p A)) :
    ((z.launch₂ s p x).prod (z.launch₂ s p y)).image
      (((z.stage₂ p x).obj ×ₕ (z.stage₂ p y).obj).hull (z.red₂ p (z.MM s x y A))) ≤
        (z.carry₂ s p (z.atPrime p A)).graph := by
  intro o _ m
  obtain ⟨_,m',rfl⟩ := Hom.mem_image.mp m
  rw [mem_hull,Pin.exists_pair] at m'
  obtain ⟨v,w,pair,num,rfl⟩ := m'
  have both : v ∈ₕ (z.stage₂ p x).obj.num ∧ w ∈ₕ (z.stage₂ p y).obj.num := by
    simpa [HX.Obj.prod] using num
  rw [Hom.prod_apply,← El.pair_view _ _ both.1 both.2,El.fst_pair,El.snd_pair,Hom.pair_mem_graph]
  have l := (z.twin_poem hp hs cert).comp (z.plot_launch₂ hp hs hx.strip)
  rw [mul_one] at l
  obtain ⟨k,hk,e⟩ := (z.hull₂ s p).rep (z.launch₂ s p y ((z.stage₂ p y).view w both.2))
  have b := (z.plot_launch₂ hp hs hy.strip).paints e
  rw [one_paint] at b
  rw [e, ← Hom.comp_apply]
  have n := z.note_poem s (z.atPrime p A)
  refine (l.paints.iff l.target both.1 hk).mpr (Tint.trans ?_ b)

  have d : z.stroke (p := p) 0 = 1 := by
    apply mul_left_cancel (a := z.stroke 1)
    rw [← stroke_add,add_zero,mul_one]
  have a := z.duplex hp hs hx hy cheap pair n (e := 0)
  rw [d,Wind.pen_one,one_mul,Rod.one_pull] at a
  exact a (cert.sends n)

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)

include hp hs

lemma extra_plain {x j} (hx : z.Width x) (m : z.Digits p j x)
    (l : z.G.res (s.t*p.log) < z.G.res x) :
    ∃ h, 0 < h ∧ ∃ d : z.Pulse p, z.Plays d h ∧
      z.ballast j ◃ z.plain s ≤ z.gust d ◃ z.plain s := by
  let a := (x - s.t*p.log) / s.b
  have pos : 0 < z.G.res a := by unfold a; rtrop
  refine ⟨_,pos,z.ballast_le_roll hp hs (by unfold a; trop) pos ?_⟩
  unfold a; rw [div_mul_cancel₀ _ s.b_pos.ne',flag_canon,mul_one]
  trop [m.approx]

variable {x : ℝˢ}

lemma launch_arc (hx : z.Width x) (l : s.t*p.log ≤ₐ[z.G.v] x) :
    ((z.launch s p x).comp (z.lunar p x s.a s.b)).Surjective :=
  z.floodArc hx (z.model_hull hp hs z.valid_canon)
    (z.plot_launch hp hs hx.strip).paints (z.earth_plain s) (z.plain_roof (z.ghost_for ..))
    (fun _ hc _ => (z.ghost_all hc _).mono (z.ghost_for ..))
    (fun _ _ hy m _ => z.extra_plain hp hs hy m (by rtrop))

lemma launch_full (hx : z.Width x) (l : s.t*p.log ≤ₐ[z.G.v] x) :
    (z.launch s p x).Surjective := by
  intro _ u; obtain ⟨v,rfl⟩ := z.launch_arc hp hs hx l u; rw [Hom.comp_apply]; exact ⟨_,rfl⟩

lemma launch₂_full (hx : z.Wide x) : (z.launch₂ s p x).Surjective := by
  have m := z.step_digits hp hx.width.strip
  obtain ⟨h,pos,d,u,k⟩ := z.extra_plain hp hs hx.width m (by rtrop)
  have a := z.earth_plain (p := p) s
  have b := z.model_hull₂ hp hs
  exact flood (z.model_stage₂ m) b pos u
    (sup_le (((Wind.mono _ a).trans k).trans le_sup_right)
      ((Wind.mono _ a).trans le_sup_left))
    (le_antisymm (sup_le b.le a) (z.plain_roof (z.ghost_for ..)))
    ((z.plot_launch₂ hp hs hx.width.strip).paints.mono le_sup_left)

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

open HX.Obj

omit [PrismAPI] in
lemma kernel_zone {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj} {f : X ⟶ₕ Y}
    (h : f.Surjective) (d : X.den = ⊥) :
    f.ker.zone.dim = X.dim - Y.dim := by
  have a := f.dim_ker_add_range
  rw [h.range, Sub.dim_top, Sub.dim, d, Zone.dim_bot, sub_zero] at a
  exact eq_sub_of_add_eq a

lemma kern {s p x} (hs : z.Live s) (hp : z.Has p) (hx : z.Wide x) :
    (z.launch₂ s p x).ker.zone = z.red₂ p (z.ev s x).ker.zone := by
  apply Eq.symm
  apply Zone.eq_of_le_of_dim_ge
  · exact z.launch₂_kernel hp hs hx.width
  · have r := (z.free_red₂ hp (z.ev s x).ker.zone).dim
    rw [Zone.dim_obj] at r
    rw [r, kernel_zone (z.ev_surj_large hs hx.width (by trop)) rfl,
      kernel_zone (z.launch₂_full hp hs hx) rfl, (z.free_hull₂ hp hs).dim,
      z.dim_V_mass hx.width, z.dim_X_mass hs]
    change (z.V₂ x p).dim - _ ≤ _
    rw [(z.free_V₂_mass hp hx.width).dim, mul_sub]

open Classical
lemma trays : TrayPage z.press where
  free_Y₂_mass s p := z.free_hull₂ p s
  ey₂_wide s p x := ⟨z.launch₂_full p s x, kern z s p x⟩
  roll_le_tray s p q := z.roll_basket p s q
  pour_surj s p q := z.drain_surj p s q
  pour_ker s p q := z.drain_ker p s q
  tray_unwind s p q := z.basket_unwind p s q
  tray_dim_mass {i v k m} s p q a := by
    apply ((div_eq_iff z.unit_pos.ne').mp (z.basket_dim p s q a)).trans
    change _ = 3*z.B/2*(z.unit*z.G.res i.mu) + z.unit*z.wharf i v m -
      if v = z.q then z.unit*z.G.res (z.fare z.q k * i.nu) else 0
    split <;> ring
  pour_sub s p q a b h := z.drain_change p s q a b (flies_iff.mp h)
  ey₂_vy₂ s p := z.launch_iy₂ p s
  res₂_ey₂ s l p x := z.clip_launch₂ p s x.strip l
  pour_res s l p q a := z.drain_res p s q a l
  pour_ver s p q a b ok h := z.drain_ver p s q a b ok (flies_iff.mp h)
  pour_ey s p q x := z.drain_launch p s q x.strip
  pour_more s p q r a := z.drain_more p s q a r

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

lemma masks : MaskPage z.press where
  emit_MM s p q x y a b c h :=
    z.spill_graph p s q a b x y c (flies_iff.mp h)

abbrev air : Air z.press where
  fly₂ := z.carry₂
  legal_fly₂ := by legal

lemma wind : AirPage z.air where
  aux_spec s p e n t m l g := by
    rw [Hom.image_le]
    exact z.aux s p e n t m l g
  fly₂_one s p := z.carry₂_one p s
  fly₂_add s p h k := z.carry₂_add p s (flies_iff.mp h) (flies_iff.mp k)
  fly₂_mul s p h k := z.carry₂_mul p s (flies_iff.mp h) (flies_iff.mp k)
  fly₂_res s p l h := z.clipHull_carry₂ p s l (flies_iff.mp h)
  fly₂_mask s p := z.carry₂_mask p s
  pour_fly s p q a b h k := z.carry_drain p s q a b (flies_iff.mp h) (flies_iff.mp k)
  fly₂_ver s p := z.carry₂_ver p s
  emit₂_MM s p x y c h := z.spill_graph₂ p s x.width y.width c (flies_iff.mp h)

lemma edges : EdgePage z.press where
  fly_edge_cleared s l p a b h k := by
    have q : z.Seat 0 := by
      rw [Params.Seat, show ((0:ℕˢ):ℤˢ) = 0 by standardize; rfl, Params.load_zero]
      trop
    apply (z.wind.pour_fly s p q a b k h).drip_le
    rw [Hom.image_le]
    intro _ x u
    rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,z.wind.fly₂_res s p l k,
      Hom.comp_apply,Hom.mem_ker.mp u, Hom.apply_zero]

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

lemma flights : FlightPage z.press where
  flies_zero s p m n := flies_iff.mpr (z.visa_zero s p m n)
  flies_add h k := flies_iff.mpr ((flies_iff.mp h).add (flies_iff.mp k))
  flies_neg h := flies_iff.mpr (flies_iff.mp h).neg
  flies_mul h k := flies_iff.mpr ((flies_iff.mp h).mul (flies_iff.mp k))
  flies_res _ l h := flies_iff.mpr ((flies_iff.mp h).mono l)
  flies_ok h := (flies_iff.mp h).1
  flies_sep h e i l s := flies_iff.mpr (z.visa_ok h (Or.inl i) e l s)
  flies_coherent h i e l s := flies_iff.mpr (z.visa_ok h (Or.inr i) e l s)
  flies_twist s p m e := flies_iff.mpr (z.visa_twist s p m e)
  sub_shape e l s p := flies_iff.mpr (z.visa_shape e l s p)
  sub_sep s p := flies_iff.mpr (z.visa_sep s p)
  sub_ratio s p := flies_iff.mpr (z.visa_ratio s p)

lemma heat : HotPage z.press where
  free_Y_mass {_ _ m} s p _ := z.free_hull p s m
  resY_self s p := z.clipHull_self p s
  resY_comp s l p a := z.clipHull_comp p s a l
  resY_surj_canon s l p := z.clipHull_surj p s z.valid_canon l
  resY_surj_thick s l p a _ := z.clipHull_surj p s a l
  resY_ey s l p x := z.clip_launch p s x.strip l
  radY_on s p := z.radar_on p s
  resY_radY s l p a := z.clipHull_radar p s a l
  radY_rank_mass s p a := z.radar_rank p s a
  ey_surj s p x l := z.launch_full p s x (z.mild l)
  ey_vy s p := z.launch_iy p s
  fly_one s p := z.carry_one p s
  fly_add s p a b h k :=
    z.carry_add p s a b (flies_iff.mp h) (flies_iff.mp k)
  fly_mul s p a b c h k :=
    z.carry_mul p s a b c (flies_iff.mp h) (flies_iff.mp k)
  resY_fly s l p a b h := z.clipHull_carry p s a b l (flies_iff.mp h)
  radY_fly s p a b h := z.radar_carry p s a b (flies_iff.mp h)
  fly_mask_le s p a U f := z.carry_mask p s a f U
  Y_off s p a := congrArg Stage.obj (z.hull_off s p a)

  powY_range_le s p a h l := z.power_range_le p s a h (z.mild l)
  le_powY_range s p a h l := z.le_power_range p s a h (z.mild l)
  cost_canon s p := by
    change z.unit * z.wharf _ _ _ = _
    rw [z.wharf_canon p s,mul_zero]
  cost_twist_mass s p a h := by
    change z.unit * z.wharf _ _ _ = _
    rw [z.wharf_twist p s a h,mul_sub]
  dim_changeY_mass {i q m n} s p a b h := by
    apply ((div_eq_iff z.unit_pos.ne').mp (z.carry_dim p s a b (flies_iff.mp h))).trans
    change _ = z.B * (z.unit * z.G.res i.mu) - (z.unit * z.wharf i q n - z.unit * z.wharf i q m)
    ring

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

lemma digits : DigitPage z.press where
  cut_vy p x y l := z.snip_iy p x y (z.mild l)
  cut_comp p x y w l _ := z.snip_comp p x.strip y.strip w.strip (z.mild l)
  arc_on p x a := (z.lunar_rainbow (z.step_digits p x.strip) a).on
  arc_step p x a := (z.lunar_rainbow (z.step_digits p x.strip) a).slice
  arc_shift {p x a} _ _ _ := z.lunar_shift p x a
  arc_free_mass p x := z.lunar_free p x.strip
  cut_arc {_ _ _ a} p x y l _ := z.snip_lunar p x.strip y.strip (z.mild l) a
  arc_vy {_ _ _ a} p g _ := z.lunar_iy p g a
  arc_shift_vy {_ _ _ _ a} p x y g _ := z.lunar_shift_iy p x y (z.mildEq g) a
  cut_shift_zero p x y g b l := z.snip_shift_zero p x y (z.mild g) b (z.mild l)
  ey_arc_surj s p x l := z.launch_arc p s x (.of_le l.le)
  ey_prefix_eq s p x b _ g h l :=
    z.level_eq s x.strip ⟨p,b.strip,z.mildEq g.symm⟩ h (z.mild l)
  prefix_le_ey s p x b _ h l :=
    z.level_slot s x.strip p b.strip h (z.mild l)

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

lemma spring_chip (s : Stamp) (q : ℕ) (c : A.Chip) :
    (c.room (s.notch n q)).ghost = (c.room s).spring q := by
  rw [Cabin.ghost,Cabin.code,Cabin.spring]
  have j : (c.room (s.notch n q)).j = (c.room s).j := rfl
  rw [j]
  by_cases l : c.Lit s
  · rw [Chip.room_on (s := s.notch n q) l, Stamp.notch_m, Chip.room_on l]
  · rw [Chip.room_off (s := s.notch n q) l,Chip.room_off l,Nat.zero_min]

def trim {I J : Type} [Fintype I] (s : Stamp) (f : J → Gal(k₀.K/ℚ) → k₀.K)
    (l : I → J) (k : I → ℤ) : A.Rod I I :=
  fun c => (c.room s).trimNib f l k

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

variable {J : NSA.Obj.{0}}
variable (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ)

@[internal] def trim (s : Slot) (p : HPrime)
    (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) : z.Pen p :=
  ★[A := z.atlas p,t := z.finite](letI := @Fintype.ofFinite _ t; A.trim s f l k)

@[internal] def antiskew (k : z.L ⟶ᵢ fixed ℤ) : z.L ⟶ᵢ fixed ℤ := ★(-k)

lemma trim_cancel (s p) : z.trim s p f l k * z.trim s p f l (z.antiskew k) = 1 := by
  astd; funext; exact Cabin.trim_cancel ..

lemma trim_preserves (s p t a) :
    (z.trim s p f l k).Sends (z.berth t a) (z.berth t a) := by
  rw [← Rod.pull_iff]
  astd; intro c; exact Cabin.trim_preserves ..

variable {f} (u : ∀ j, z.k.TensorUnit p (f j))
include u

omit [PrismAPI] in
lemma whirl_ok : z.OkLocal (z.atPrime p (z.spin f l k)) := by
  standardize with u
  intro v σ i j; exact Cabin.whirl_ok l k u σ i j v

lemma boost_ghost {A B h} (uh : z.HasOrder A B l k h) (s) {r}
    (w : z.Note s r (z.atPrime p (z.spin f l k))) (q) :
    (z.nib (z.fromInt A) * (z.trim s p f l k * (r * z.nib (z.fromInt B)))).Sends
      (z.ghost (z.notch s q)) (z.ghost (z.notch s (q + h))) := by
  rw [← Rod.pull_iff]
  astd with u uh w
  intro c
  change lanes _ (c.room _).ghost ≤ (lanes _ (c.room _).ghost).comap _
  rw [Atlas.spring_chip, Atlas.spring_chip]
  exact Cabin.boost_ghost _ uh u q (w c)

end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

variable {J : NSA.Obj.{0}}
variable (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ)
variable (hp : z.Has p) (hs : z.Live s)

section
include hp hs

lemma plot_trim :
    z.Cruise (z.sail s s p .sep .sep (z.trim s p f l k)) (z.trim s p f l k) :=
  z.plot_sail hp hs hs z.valid_sep z.valid_sep (z.trim_preserves ..)

lemma bij_trim : (z.sail s s p .sep .sep (z.trim s p f l k)).Bijective := by
  have g := z.plot_trim f l k hp hs
  have h := z.plot_trim f l (z.antiskew k) hp hs
  have m := (z.model_hull hp hs z.valid_sep).idPlot
  -- The source and target are the same hull, so a right inverse suffices.
  have c := (g.comp h).eq m (z.trim_cancel ..)
  exact Hom.Surjective.bijective (fun _ y =>
    ⟨z.sail s s p .sep .sep (z.trim s p f l (z.antiskew k)) y, by simpa using Hom.congr c y⟩) le_rfl

end

open Classical in
/-- Gauge correction on separated mode. -/
def trueGlass (s : Slot) (p : HPrime) {J : NSA.Obj.{0}}
    (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) :
    (z.hull s p .sep).obj.Aut :=
  if h : z.Live s ∧ z.Has p then ⟨_,z.bij_trim f l k h.2 h.1⟩ else .refl _

include hp hs

lemma plot_trueGlass :
    z.Cruise (z.trueGlass s p f l k).hom (z.trim s p f l k) := by
  rw [trueGlass,dite_eq_left (And.intro hs hp)]
  exact z.plot_trim f l k hp hs

lemma fix_true {U L} (m : Marks (z.hull s p .sep) U L) (d : z.stern s .sep ≤ L)
    (h : (z.trim s p f l k).Sends L L) :
    (z.trueGlass s p f l k).hom.image U = U :=
  HX.Obj.Sub.eq_of_le_of_dim_ge ((z.plot_trueGlass f l k hp hs).paints.maps m m d h)
    ((z.trueGlass s p f l k).dim_image U).ge

lemma true_canon :
    (z.trueGlass s p f l k).hom.image (z.carry s p .canon .sep 1).range =
      (z.carry s p .canon .sep 1).range := by
  refine z.fix_true f l k hp hs (z.carry_one_range hp hs z.valid_canon z.valid_sep ?_)
    (z.stern_top hp hs z.valid_sep z.valid_canon)
    ((Wind.sends ..).mpr (z.trim_preserves ..))
  exact z.visa_one (by standardize; decide) (z.berth_shape (by standardize; decide) (by standardize; decide) _)

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

variable {J : NSA.Obj.{0}}
variable (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ)
variable (hp : z.Has p) (hs : z.Live s)

/-- Tail via kernel toward notched slot. -/
def fishtail (s : Slot) (p : HPrime) (q : ℕˢ) :=
  (z.clipHull s (z.notch s q) p .sep).ker

include hp hs

lemma marks_fishtail (q) :
    Marks (z.hull s p .sep) (z.fishtail s p q)
      (z.stern (p := p) s .sep ⊔ z.ghost (z.notch s q)) := by
  have m := (z.plot_clipHull hp hs z.valid_sep (z.notch_le s q)).ker
  rwa [Rod.one_pull,stern,← z.berth_pad (z.notch_le s q),Wind.sup,z.ghost_wind] at m

lemma raise_tail {r : z.Pen p} {g : (z.hull s p .sep).obj.End} (c : z.Cruise g r)
    {a b} (d : r.Sends (z.ghost (z.notch s a)) (z.ghost (z.notch s b))) :
    g.image (z.fishtail s p a) ≤ z.fishtail s p b :=
  c.paints.maps (z.marks_fishtail hp hs _) (z.marks_fishtail hp hs _) le_sup_left
    ((c.low.to le_sup_left).sup (d.to le_sup_right))

variable {f} (u : ∀ j, z.k.TensorUnit p (f j))
include u

lemma true_torque {A B h} (uh : z.HasOrder A B l k h) (q) :
    ((z.upright s p .sep .sep (z.fromInt A)).comp
      ((z.trueGlass s p f l k).hom.comp
      ((z.carry s p .sep .sep (z.atPrime p (z.spin f l k))).comp
      (z.upright s p .sep .sep (z.fromInt B))))).image (z.fishtail s p q)
        ≤ z.fishtail s p (q+h) := by
  have n := z.note_poem s (z.atPrime p (z.spin f l k))
  have c := z.cruise_note hp hs z.valid_sep z.valid_sep n
    (n.stable _ (z.whirl_ok l k u) (Or.inl le_rfl))
  exact z.raise_tail hp hs
    ((z.cruise_upright hp hs z.valid_sep (z.ok_fromInt A)).comp
      ((z.plot_trueGlass f l k hp hs).comp
        (c.comp (z.cruise_upright hp hs z.valid_sep (z.ok_fromInt B)))))
    (z.boost_ghost l k u uh s n q)

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

open Hinge

lemma lenses : LensPage z.press where
  lo_surj := full_Lo (z := z)
  hi_surj := full_Hi (z := z)
  dim_Lens_mass := glass_dim (z := z)
  lo_ey := sights_launch (z := z)
  ey_joint h x g := sights_fill (z := z) h x (.of_le g.le)
  le_lo_ker h := ker_Lo_above (z := z) h
  lo_ker_le h := ker_Lo_below (z := z) h
  le_hi_ker h g := ker_Hi_above (z := z) h (z.mild g)
  hi_ker_le h g := ker_Hi_below (z := z) h (z.mild g)
  lo_ker_layer h := ker_Lo_layer (z := z) h
  focus_comm h := shrink_sights (z := z) h
  beam_comm h := shine_comm (z := z) h

lemma gauges : Gauges z.press where
  correct f l k hs hp u :=
    ⟨z.trueGlass _ _ f l k, z.true_canon f l k hp hs, z.true_torque l k hp hs u⟩
  sep_surj hs hp l := z.clipHull_surj hp hs z.valid_sep l

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

theorem fitted : Pages z.press where
  toSectionPage := z.hoist_sections _
  toColdPage := z.hoist_cold _
  toFlightPage := z.flights
  toHotPage := z.heat
  toTrayPage := z.trays
  toEdgePage := z.edges
  toMaskPage := z.masks
  toDigitPage := z.digits
  toLensPage := z.lenses

end Boat

theorem regatta [PrismAPI] : Regatta := by
  intro z fair
  exact ⟨z.stencil,z.fitted,z.gauges,z.air,z.wind⟩

end OAI.NumberTheory.RankCircuits.Square
