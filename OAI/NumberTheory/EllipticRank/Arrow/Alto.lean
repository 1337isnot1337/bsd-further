/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Arrow.Chime

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Arrow
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Chime

abbrev mask (V : C.Obj) : Chime V :=
  { ua := fst (V:=V), ub := snd (V:=V), a := inl (V:=V), b := inr (V:=V) }

abbrev add (V : C.Obj) : Chime V :=
  { ua := fst (V:=V), ub := fst (V:=V), uc := fst (V:=V)
    a := inr (V:=V), b := inr (V:=V), c := -inr (V:=V) }

abbrev slide (V : C.Obj) (s t : AW V V) : Chime V :=
  { ua := fst (V:=V), ub := t.comp (fst (V:=V)), a := (inr (V:=V)).comp s, b := -inr (V:=V) }

abbrev square (V : C.Obj) : Chime V :=
  { ua := fst (V:=V), ub := fst (V:=V), ac := Knobs.id _, c := inr (V:=V), d := -inr (V:=V) }

variable [V.Whole] {a b c d : V ⟶ₕ V} {X Y : (Du V).Sub}

@[local simp] private theorem lift_fst :
    (Du V).byMap V (fst (V:=V)) = Hom.fst .. := rfl
@[local simp] private theorem lift_snd :
    (Du V).byMap V (snd (V:=V)) = Hom.snd .. := rfl
@[local simp] private theorem lift_inl :
    V.byMap (Du V) (inl (V:=V)) = Hom.inl .. := rfl
@[local simp] private theorem lift_inr :
    V.byMap (Du V) (inr (V:=V)) = Hom.inr .. := rfl

@[local simp] private theorem lift_neg {U : C.Obj} [U.Whole] (f : AW V U) :
    V.byMap U (-f) = -V.byMap U f := by
  apply Hom.ext; intro; apply El.raw_inj.mp; simp

theorem keeps (h : (mask V).Echo X Y a b c d) :
    (a.prod b).image X ≤ Y := by
  rw [Hom.image_le_iff]
  intro x hx
  convert h.mem x hx using 1
  ext <;> simp [answer, response]

/-- An answer of the form (0, f x - g x) in the graph of a forces f x = g x. -/
private theorem Echo.eq_of_answer {L : Chime V} (h : L.Echo a.graph a.graph a b c d)
    {f g : V ⟶ₕ V} (eval : ∀ x : V.El ⊤,
      L.answer a b c d (x.pair (a x)) = El.pair 0 (f x - g x)) :
    f = g := by
  apply Hom.ext
  intro x
  have hx := h.mem (x.pair (a x)) (by simp)
  rw [eval, Hom.pair_mem_graph, Hom.apply_zero] at hx
  exact sub_eq_zero.mp hx.symm

theorem adds (h : (add V).Echo a.graph a.graph a b c d) : c = a + b := by
  apply Eq.symm
  apply h.eq_of_answer
  intro x
  simp [add, answer, response, El.ext_iff, sub_eq_add_neg]

theorem slides {s t} (h : (slide V s t).Echo a.graph a.graph a b c d) :
    (V.byMap V s).comp a = b.comp (V.byMap V t) := by
  apply h.eq_of_answer
  intro x
  simp [slide, answer, response, byMap_comp _ V _ _ _, El.ext_iff, sub_eq_add_neg]

theorem squares (h : (square V).Echo a.graph a.graph a b c d) : c.comp a = d.comp b := by
  apply h.eq_of_answer
  intro x
  simp [square, answer, response, El.ext_iff, sub_eq_add_neg]

abbrev twice (V : C.Obj) (s : AW V V) : AW (Du (Du V)) (Du V) :=
  (snd (V:=Du V)) + (s.prod s).comp (fst (V:=Du V))

theorem keeps_plain (s : AW V V)
    (h : ((X.zone.prod X.zone).image (twice V s)).dim ≤ X.dim) :
    ((V.byMap V s).prod (V.byMap V s)).image X ≤ X := by
  let f := (Du (Du V)).byMap (Du V) (twice V s)
  let g := (V.byMap V s).prod (V.byMap V s)
  have hit {u} {x y : (Du V).El u} (hx : x ∈ₕ X) (hy : y ∈ₕ X) :
      y + g x ∈ₕ f.image (X.prod X) := by
    refine Hom.mem_image.mpr ⟨x.pair y, by simp [hx, hy], ?_⟩
    apply El.raw_inj.mp
    rw [raw_byMap]
    simp [g, twice, fst, snd]
  -- Setting x = 0 gives all of X. The dimension bound leaves no larger image.
  have full : X = f.image (X.prod X) := by
    apply Sub.eq_of_le_of_dim_ge
    · intro t y hy
      simpa using hit X.zero_mem hy
    · rw [Sub.dim_zone, zone_byMap_image]
      exact h
  rw [Hom.image_le_iff]
  intro x hx
  simpa only [zero_add, ← full] using hit hx X.zero_mem

theorem isGraph (h : X.zone.dim ≤ V.dim)
    (d : V.dim ≤ (X.zone.image (fst (V:=V))).dim) : X.IsGraph ⊤ := by
  rw [Sub.isGraph_iff,leAt_top,leAt_top]
  have dom : X.dom = ⊤ := by
    apply Sub.eq_of_le_of_dim_ge le_top
    rw [Sub.dim_top,Sub.dim_zone,Sub.zone_dom]
    exact d
  refine ⟨dom.ge, (vert_eq_of_dim_le dom bot_le ?_).le⟩
  rw [Sub.dim_bot, add_zero, Sub.dim_zone X]
  exact h

theorem active {e : G.R}
    (d : V.dim ≤ (a.graph.zone.image (snd (V:=V))).dim + e) :
    a.ker.dim ≤ e := by
  have r : a.range = (Hom.snd V V).image a.graph := by
    ext
    simp [hx_mem, El.exists_pair]
  apply le_of_add_le_add_right (a := a.range.dim)
  rw [a.dim_ker_add_range, add_comm e, r]
  rw [Sub.dim_zone ((Hom.snd V V).image _), ← lift_snd, zone_byMap_image]
  exact d

end Chime
end OAI.NumberTheory.EllipticRank.Arrow
