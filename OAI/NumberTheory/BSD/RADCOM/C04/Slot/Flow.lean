/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.AffineRate
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpLoss

/-!
# Flow degree is affine

For a fixed flow and shift step its degree increment doesn't change if we
translate in width: compare two shifts in a square using an other-prime
shift, which is a local isomorphism at the first prime. Now increments are
additive nonnegative, hence linear.

Also for stable cuts: we restrict the flow, then apply the speed result to
get affine degrees. Thus rates turn supermodularity into modularity.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

namespace Sheet.Table

open Arr OAI.NumberTheory.HeckeWeil.AR Coh

variable {W : Coh} [W.Here]
  {X Y : W.C.Radial} {Q : Set Nat.Primes} {B : Box}
  {u v : ℝ} {p : Nat.Primes} {x y : ℝ → W.G.Cut}


namespace IsFlow

variable (h : X.IsFlow Q)
include h

theorem r_eq (u v : ℝ) : W.r (X.obj u) = W.r (X.obj v) := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  rcases le_total u v with l|l
  · exact (h.isogeny hp l).r_eq
  · exact (h.isogeny hp l).r_eq.symm

theorem localIso {q : Nat.Primes} (hp : p ∈ Q) (ne : q ≠ p) (le : u ≤ v) :
    (W.place q).LocalIso (X.rad p u v) :=
  (h.isSharp hp le).localIso (W.coprime (by simpa))

theorem d_mono : Monotone fun u ↦ W.d (X.obj u) := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  exact fun _ _ le ↦ (h.isogeny hp le).d_le

private theorem incr (d : ℝ) (hd : 0 ≤ d) (le : u ≤ v) :
    W.d (X.obj (u+d)) - W.d (X.obj u) =
      W.d (X.obj (v+d)) - W.d (X.obj v) := by
  obtain ⟨p,hp,q,hq,ne⟩ := h.two
  have su := le_add_of_nonneg_right (a := u) hd
  have sv := le_add_of_nonneg_right (a := v) hd
  exact (h.isSharp hp su).d_square (h.isSharp hp sv) (by wt) (by wt)
    (h.localIso hq ne le) (h.localIso hq ne (by linarith))
    (h.rad_comm hp hq su le (by ring))

theorem hasRate : HasRate (fun u ↦ W.d (X.obj u)) X.speed := by
  refine HasRate.of_incr h.d_mono ?_
  intro d hd a b
  rcases le_total a b with le|le
  · exact h.incr d hd le
  · exact (h.incr d hd le).symm

end IsFlow

/-! ## Pass to stable cuts -/

section

omit [W.Here] in
theorem Valid.rad_pre (h : X.Valid) (x : ℝ → W.G.Cut) (p : Nat.Primes) (u v : ℝ) :
    (X.pre x).rad p u v = W.preMap (X.rad p u v) (x u) (x v) := by
  rw [preMap, (h.rad p u v).src, (h.rad p u v).tgt]
  rfl

namespace IsFlow

variable (h : X.IsFlow Q) (s : X.Stable Q x)
include h s

/-- Restricting a flow to a stable cut. The subobject and quotient cases
differ only in the cut operation and its induced map, so both are proved
here from the laws those operations satisfy. -/
private theorem cut (Y : W.C.Radial)
    (cut : W.C.Ob → W.G.Cut → W.C.Ob)
    (map : W.C.Arr → W.G.Cut → W.G.Cut → W.C.Arr)
    (rad_eq : ∀ p u v, Y.rad p u v = map (X.rad p u v) (x u) (x v))
    (obj_eq : ∀ u, Y.obj u = cut (X.obj u) (x u))
    (map_on : ∀ {f A B}, f :ₒ A ⟶ B → ∀ a b, map f a b :ₒ cut A a ⟶ cut B b)
    (map_id : ∀ A a, map A.id a a = (cut A a).id)
    (map_comp : ∀ {A B a b f g D c}, f :ₒ A ⟶ B → g :ₒ B ⟶ D →
      W.Reg A a → W.Reg B b → W.Reg D c →
      (W.η.arr f).map a ≤ b → (W.η.arr g).map b ≤ c →
      map (g ⊚ f) a c = map g b c ⊚ map f a b)
    (sharp_map : ∀ {p u v}, p ∈ Q → u ≤ v →
      (W.place p).IsSharp (cut (X.obj u) (x u)) (cut (X.obj v) (x v))
        (map (X.rad p u v) (x u) (x v))) :
    Y.IsFlow Q where
  valid := by
    intro e
    obtain ⟨p,u,v⟩ := e
    change Y.rad p u v :ₒ Y.obj u ⟶ Y.obj v
    rw [rad_eq, obj_eq, obj_eq]
    exact map_on (h.valid.rad p u v) _ _
  two := h.two
  rad_self hp u := by rw [rad_eq, h.rad_self hp, map_id, obj_eq]
  rad_comp hp u v w hu hv := by
    rw [rad_eq, rad_eq, rad_eq,
      ← map_comp (by wt) (by wt) (s.reg u) (s.reg v) (s.reg w)
        (s.map_eq hp hu).le (s.map_eq hp hv).le, h.rad_comp hp hu hv]
  rad_comm hp hq u v v' w hu hu' diff := by
    rename_i p q
    rw [rad_eq, rad_eq, rad_eq, rad_eq,
      ← map_comp (by wt) (by wt) (s.reg u) (s.reg v) (s.reg w)
        (s.map_eq hp hu).le (s.map_eq (p := q) (u := v) (v := w) hq (by linarith)).le,
      ← map_comp (by wt) (by wt) (s.reg u) (s.reg v') (s.reg w)
        (s.map_eq hq hu').le (s.map_eq (p := p) (u := v') (v := w) hp (by linarith)).le,
      h.rad_comm hp hq hu hu' diff]
  isSharp hp u v hu := by
    rw [rad_eq, obj_eq, obj_eq]
    exact sharp_map hp hu

theorem pre : (X.pre x).IsFlow Q :=
  h.cut s (X.pre x) W.pre W.preMap
    (fun p u v => h.valid.rad_pre x p u v)
    (fun u => obj_pre X x u)
    (fun hf a b => W.preMap_on hf a b)
    W.preMap_id
    W.preMap_comp
    (fun hp hu => (h.isSharp hp hu).preMap (s.reg _) (s.map_eq hp hu))

end IsFlow

theorem FlowsIn.pre (h : X.FlowsIn Q B) (s : X.Stable Q x) :
    (X.pre x).FlowsIn Q B where
  toIsFlow := h.toIsFlow.pre s
  sharp hp _ _ hu := by
    rw [h.valid.rad_pre]
    exact (h.sharp hp hu).preMap (s.reg _) (s.map_eq hp hu)

end

section

omit [W.Here] in
theorem Valid.rad_post (h : X.Valid) (x : ℝ → W.G.Cut) (p : Nat.Primes) (u v : ℝ) :
    (X.post x).rad p u v = W.postMap (X.rad p u v) (x u) (x v) := by
  rw [postMap, (h.rad p u v).src, (h.rad p u v).tgt]
  rfl

namespace IsFlow

variable (h : X.IsFlow Q) (s : X.Stable Q x)
include h s

theorem post : (X.post x).IsFlow Q :=
  h.cut s (X.post x) W.post W.postMap
    (fun p u v => h.valid.rad_post x p u v)
    (fun u => obj_post X x u)
    (fun hf a b => W.postMap_on hf a b)
    W.postMap_id
    W.postMap_comp
    (fun hp hu => (h.isSharp hp hu).postMap (s.reg _) (s.map_eq hp hu))

end IsFlow

theorem FlowsIn.post (h : X.FlowsIn Q B) (s : X.Stable Q x) :
    (X.post x).FlowsIn Q B where
  toIsFlow := h.toIsFlow.post s
  sharp hp _ _ hu := by
    rw [h.valid.rad_post]
    exact (h.sharp hp hu).postMap (s.reg _) (s.map_eq hp hu)

end

omit [W.Here] in
theorem Stable.speed_pre (s : X.Stable Q x) : (X.pre x).speed = X.rate x := by
  rw [speed, obj_pre, obj_pre, (s.reg _).d_pre, (s.reg _).d_pre, rate]

namespace IsFlow
variable (h : X.IsFlow Q) (s : X.Stable Q x)
include h s

theorem hasRate_deg :
    HasRate (fun w ↦ W.deg (X.obj w) (x w)) (X.rate x) := by
  rw [← s.speed_pre]
  exact (h.pre s).hasRate.cong (fun w ↦ (s.reg w).d_pre)

theorem hasRate_qdeg :
    HasRate (fun w ↦ W.qdeg (X.obj w) (x w)) (X.qrate x) := by
  rw [qrate_eq]
  exact h.hasRate.sub (h.hasRate_deg s)

theorem len_eq (u v : ℝ) : len (x u) = len (x v) := by
  rw [← (s.reg u).r_pre, ← (s.reg v).r_pre]
  exact (h.pre s).r_eq u v

theorem comap_eq (hp : p ∈ Q) (le : u ≤ v) :
    (W.η.arr (X.rad p u v)).comap (x v) = x u := by
  rwₒ [← s.map_eq hp le, (h.isogeny hp le).generic.mono.comap_map]

omit s

theorem stable_bot : X.Stable Q (fun _ ↦ ⊥) where
  reg w := (h.bundle w).reg_bot
  map_eq _ _ _ _ := map_bot _

theorem stable_full : X.Stable Q (fun w ↦ (W.η.ob (X.obj w)).full) where
  reg w := (h.bundle w).reg_full
  map_eq hp u v le := by
    rwₒ [map_full, (h.isogeny hp le).generic.epi.im,
      (W.η.arr_on (h.valid.rad _ u v)).tgt]

theorem rate_bot : X.rate (fun _ ↦ ⊥) = 0 := by
  rw [rate, (h.bundle 1).deg_bot, (h.bundle 0).deg_bot, sub_self]

variable (t : X.Stable Q y)
include s t

theorem stable_le_iff (u : ℝ) : x ≤ y ↔ x u ≤ y u := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  refine ⟨fun le ↦ le u, fun hu v ↦ ?_⟩
  rcases le_total u v with le|le
  · rw [← s.map_eq hp le, ← t.map_eq hp le]
    exact map_mono _ hu
  · rw [← h.comap_eq s hp le, ← h.comap_eq t hp le]
    exact comap_mono _ hu

theorem stable_inf : X.Stable Q (fun w ↦ x w ⊓ y w) where
  reg w := (s.reg w).inf (t.reg w)
  map_eq hp u v le := by
    rwₒ [(h.isogeny hp le).generic.mono.map_inf, s.map_eq hp le, t.map_eq hp le]

-- Same arguments as stable_inf
set_option linter.unusedSectionVars false in
theorem stable_sup : X.Stable Q (fun w ↦ x w ⊔ y w) where
  reg w := (s.reg w).sup (t.reg w)
  map_eq hp u v le := by
    rwₒ [map_sup, s.map_eq hp le, t.map_eq hp le]

theorem rate_inf_add_sup :
    X.rate (fun w ↦ x w ⊓ y w) + X.rate (fun w ↦ x w ⊔ y w) =
      X.rate x + X.rate y :=
  ((h.hasRate_deg s).add (h.hasRate_deg t) |>.eq_of_le
    ((h.hasRate_deg (h.stable_inf s t)).add (h.hasRate_deg (h.stable_sup s t)))
    (fun w ↦ W.supermod (s.reg w) (t.reg w))).symm

end IsFlow

omit [W.Here] in
theorem rate_full (X : W.C.Radial) :
    X.rate (fun w ↦ (W.η.ob (X.obj w)).full) = X.speed := by
  rw [rate, deg_full, deg_full, speed]

namespace FlowsIn

private theorem le_of_linear {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ t → (a-b)*t ≤ c) : a ≤ b := by
  by_contra! hn
  obtain ⟨n,hn⟩ := Archimedean.arch (c+1) (sub_pos.mpr hn)
  rw [nsmul_eq_mul, mul_comm] at hn
  linarith only [hn, h n (Nat.cast_nonneg _)]

private theorem bounds (p : Nat.Primes) (r : ℝ) {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ t : ℝ, 0 ≤ t → r*t ∈ Set.Icc (B.lowDepth p t * l) (B.highDepth p t * l)) :
    r ∈ Set.Icc (B.nuLo * l) (B.nuHi * l) := by
  constructor
  · refine le_of_linear (c := B.h * logPrime p * B.nuLo * l) ?_
    intro t ht
    have h' : (t - B.h * logPrime p) * B.nuLo ≤ B.lowDepth p t :=
      mul_le_mul_of_nonneg_right (le_max_left ..) B.nuLo_pos.le
    linarith only [(h t ht).1, mul_le_mul_of_nonneg_right h' hl]
  · refine le_of_linear (c := B.h * logPrime p * B.nuHi * l) ?_
    intro t ht
    have := (h t ht).2
    rw [Box.highDepth] at this
    linarith only [this]

variable (h : X.FlowsIn Q B) (s : X.Stable Q x)
include h

theorem speed_mem (u : ℝ) :
    X.speed ∈ Set.Icc (B.nuLo * W.r (X.obj u)) (B.nuHi * W.r (X.obj u)) := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  refine bounds p _ (W.r_nonneg _) (fun t ht ↦ ?_)
  have := (h.sharp hp (le_add_of_nonneg_right (a := u) ht)).d_mem
  rwa [W.place_weight, one_mul, one_mul, h.hasRate u (u+t), add_sub_cancel_left] at this

include s

theorem rate_mem (u : ℝ) :
    X.rate x ∈ Set.Icc (B.nuLo * len (x u)) (B.nuHi * len (x u)) := by
  rw [← s.speed_pre, ← (s.reg u).r_pre]
  exact (h.pre s).speed_mem u

theorem rate_interval (k : X.Stable Q y) (le : x ≤ y) (u : ℝ) :
    X.rate y - X.rate x ∈ Set.Icc (B.nuLo * (len (y u) - len (x u)))
      (B.nuHi * (len (y u) - len (x u))) := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  refine bounds p _ (sub_nonneg.mpr (len_mono (le u))) (fun t ht ↦ ?_)
  have l := le_add_of_nonneg_right (a := u) ht
  have := (h.sharp hp l).deg_interval (s.reg u) (k.reg u) (le u)
    (s.map_eq hp l) (k.map_eq hp l)
  rwa [W.place_weight, one_mul, one_mul, h.hasRate_deg k u (u+t),
    h.hasRate_deg s u (u+t), add_sub_cancel_left, ← sub_mul] at this

end FlowsIn
end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
