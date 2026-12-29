/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {α : Type*} {l : Filter α}

def Converges (l : Filter α) (u : α → Amp X) (A : Amp X) :=
  ∀ (f : X → ℂ), Continuous f → Tendsto (fun a => u a f) l (𝓝 (A f))

variable {u : α → Amp X} {A B : Amp X}

lemma Converges.unique [l.NeBot] (h : Converges l u A) (g : Converges l u B) : A = B :=
  ext fun f hf => tendsto_nhds_unique (h f hf) (g f hf)

lemma Converges.congr {v : α → Amp X} (h : Converges l u A) (e : u =ᶠ[l] v) :
    Converges l v A :=
  fun f hf => (h f hf).congr' (e.mono fun _ eq => by rw [eq])

lemma converges_push (A : Amp X) {p : α → X → Y} {q : X → Y}
    (hp : ∀ a, Continuous (p a)) (hq : Continuous q)
    (t : ∀ x, Tendsto (fun z => p z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (q x))) :
    Converges l (fun a => A.push (p a)) (A.push q) := by
  intro f hf
  simp only [push_apply _ (hp _) hf, push_apply _ hq hf]
  exact A.tendsto_eval (fun a => hf.comp (hp a)) (hf.comp hq)
    (fun x => (hf.tendsto _).comp (t x))

variable [Group X] [IsTopologicalGroup X]

lemma Converges.mul_right (h : Converges l u A) (D : Amp X) :
    Converges l (fun a => u a * D) (A * D) := by
  intro f hf
  simp only [mul_apply _ _ hf]
  exact h _ (by fun_prop)

lemma Converges.mul_left (h : Converges l u A) (D : Amp X) :
    Converges l (fun a => D * u a) (D * A) := by
  intro f hf
  simp only [mul_apply _ _ hf]
  simp_rw [D.swap _ (F := fun x y => f (x*y)) (by fun_prop)]
  exact h _ (by fun_prop)

lemma Converges.commute [l.NeBot] (h : Converges l u A) (e : ∀ᶠ a in l, Commute (u a) B) :
    Commute A B :=
  ((h.mul_right B).congr (v := fun a => B * u a) e).unique (h.mul_left B)

end OAI.NumberTheory.RankCircuits.LT.Amp
