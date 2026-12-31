/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.Caps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open OAI.NumberTheory.Transcendence.Schanuel.CAT AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

/-- Metric projection to tensors. -/
def projected (x : G (A ×ₑ B)) : G (A ×ₑ B) := (split x).1 ⊗ₑ (split x).2

/-- Image of tensor. -/
abbrev splitSet (G : Geo s) (A B : Reg s) : Set (G (A ×ₑ B)) :=
  Set.range (Function.uncurry tensor)

lemma tensor_mem (a : G A) (b : G B) : a ⊗ₑ b ∈ splitSet G A B := ⟨(a, b), rfl⟩

lemma geoconvex_splitSet : Geoconvex (splitSet G A B) := by
  rintro _ ⟨⟨x, y⟩, rfl⟩ _ ⟨⟨z, w⟩, rfl⟩ r
  change chord (x ⊗ₑ y) (z ⊗ₑ w) r ∈ _
  rw [chord_tensor]
  exact tensor_mem _ _

lemma projects_split (x : G (A ×ₑ B)) :
    Projects (splitSet G A B) x (projected x) := by
  have h := geoconvex_splitSet.projects
    closedEmbedding_tensor.isClosed_range.isComplete ⟨_, tensor_mem 0 0⟩ x
  obtain ⟨⟨a, b⟩, e⟩ := h.mem
  rw [← e] at h
  change Projects _ x (a ⊗ₑ b) at h
  have m : ∀ a b, dist x ((split x).1 ⊗ₑ (split x).2) ≤ dist x (a ⊗ₑ b) := by
    unfold split
    exact Classical.epsilon_spec (p := fun p : G A × G B =>
        ∀ c d, dist x (p.1 ⊗ₑ p.2) ≤ dist x (c ⊗ₑ d))
      ⟨(a, b), fun c d => h.dist_le (tensor_mem c d)⟩
  have : projected x = a ⊗ₑ b := h.unique (tensor_mem _ _) (m a b)
  rwa [this]

/-- Pythagorean inequality for metric projection. -/
lemma split_variance (x : G (A ×ₑ B)) (a : G A) (b : G B) :
    dist x (projected x) ^ 2 + dist (projected x) (a ⊗ₑ b) ^ 2 ≤
      dist x (a ⊗ₑ b) ^ 2 :=
  (projects_split x).sq_le (tensor_mem a b)

lemma projected_min (x : G (A ×ₑ B)) (a : G A) (b : G B) :
    dist x (projected x) ≤ dist x (a ⊗ₑ b) :=
  (projects_split x).dist_le (tensor_mem a b)

lemma split_eq {x : G (A ×ₑ B)} {a : G A} {b : G B}
    (h : ∀ c d, dist x (a ⊗ₑ b) ≤ dist x (c ⊗ₑ d)) :
    split x = (a, b) :=
  closedEmbedding_tensor.injective
    ((projects_split x).unique (tensor_mem a b) (h _ _)).symm

@[simp] lemma split_tensor (a : G A) (b : G B) :
    split (a ⊗ₑ b) = (a, b) :=
  split_eq (fun _ _ => by rw [dist_self]; exact dist_nonneg)

@[simp] lemma split_zero : split (0 : G (A ×ₑ B)) = (0, 0) := by
  rw [← tensor_zero, split_tensor]

lemma dist_projected (x y : G (A ×ₑ B)) :
    dist (projected x) (projected y) ≤ dist x y :=
  (projects_split x).contract (projects_split y)

lemma dist_sq_split (x y : G (A ×ₑ B)) :
    dist (split x).1 (split y).1 ^ 2 + dist (split x).2 (split y).2 ^ 2 ≤ dist x y ^ 2 := by
  rw [← dist_sq_tensor]
  exact pow_le_pow_left₀ dist_nonneg (dist_projected x y) _

lemma split_act_prod (g : Gate A C) (h : Gate B D) (x : G (A ×ₑ B)) :
    split ((g.prod h).act x) = (g.act (split x).1, h.act (split x).2) := by
  apply split_eq
  intro c d
  rw [← Gate.act_prod, Gate.dist_act, Gate.dist_act_eq, Gate.symm_prod, Gate.act_prod]
  exact projected_min ..

lemma split_swap (x : G (A ×ₑ B)) :
    split ((Gate.swap _ _).act x) = ((split x).2, (split x).1) := by
  apply split_eq
  intro c d
  rw [← Gate.act_swap (split x).1, Gate.dist_act, Gate.dist_act_eq,
    Gate.symm_swap, Gate.act_swap]
  exact projected_min ..

lemma size_projected_le (x : G (A ×ₑ B)) : size (projected x) ≤ size x := by
  simpa [size, projected] using dist_projected x 0

@[simp] lemma len_projected (x : G (A ×ₑ B)) : len (projected x) = len x := by
  apply len_eq_of_dist_anchor_le rfl
  intro t
  have h := dist_projected x (anch G A t ⊗ₑ anch G B t)
  rwa [projected.eq_def (_ ⊗ₑ _), split_tensor, tensor_anchor] at h

/-! ## Split projection with tests -/

export ProjLaw (spectator)

/-- If a change of coordinates makes a gate act only on the second factor,
its displacement there after projection is bounded by the original displacement. -/
lemma Gate.disp_split_snd (g : Gate B B) (k : Gate C C) (x : G C)
    (p : Gate C (A ×ₑ B)) (comm : k.trans p = p.trans ((Gate.refl A).prod g)) :
    g.disp (split (p.act x)).2 ≤ k.disp x := by
  rw [k.disp_congr x p _ comm _ rfl]
  have h := dist_projected (p.act x) (((Gate.refl A).prod g).act (p.act x))
  rw [projected, projected, split_act_prod, Gate.act_refl, dist_tensor_right] at h
  exact h

variable [ProjLaw G]

/-- Group the shear with its two registers, leaving the first register idle. -/
lemma disp_split_snd (x : G (A ×ₑ B)) (f : Value B C) (y : G C) :
    disp (split x).2 f y ≤ disp x (f ∘ₑ Value.snd _ _) y := by
  have h := (Gate.shear f).disp_split_snd (Gate.shear (f ∘ₑ Value.snd A B))
    (x ⊗ₑ y) (Gate.assoc A B C) rfl
  rw [spectator] at h
  exact h

lemma disp_split_target_snd (x : G C) (f : Value C B) (y : G (A ×ₑ B)) :
    disp x f (split y).2 ≤ disp x (Value.inr _ _ ∘ₑ f) y := by
  have h := (Gate.shear f).disp_split_snd (Gate.shear (Value.inr A B ∘ₑ f))
    (x ⊗ₑ y) (Gate.first C A B) (Gate.ext (by simp [Gate.first]))
  have e : Gate.first C A B = ((Gate.swap _ _).trans (Gate.assoc _ _ _)).trans
      ((Gate.refl _).prod (Gate.swap _ _)) := rfl
  rw [e, Gate.act_trans, split_act_prod, Gate.act_trans, Gate.act_swap, spectator,
    Gate.act_swap] at h
  exact h

lemma disp_split_fst (x : G (A ×ₑ B)) (f : Value A C) (y : G C) :
    disp (split x).1 f y ≤ disp x (f ∘ₑ Value.fst _ _) y := by
  have h := disp_split_snd ((Gate.swap A B).act x) f y
  rw [split_swap, disp_act] at h
  exact h

lemma disp_split_target_fst (x : G C) (f : Value C A) (y : G (A ×ₑ B)) :
    disp x f (split y).1 ≤ disp x (Value.inl _ _ ∘ₑ f) y := by
  let swap : RIso (A ×ₑ B) (B ×ₑ A) := fun _ => AddEquiv.prodComm
  have h := disp_split_target_snd x f ((Gate.swap A B).act y)
  rw [split_swap] at h
  rw [← disp_iso swap x (Value.inl A B ∘ₑ f) y]
  exact h

end OAI.NumberTheory.HeckeWeil.Ent
