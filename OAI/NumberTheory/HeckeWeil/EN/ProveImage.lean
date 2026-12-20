/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.RankFusion
public import OAI.NumberTheory.HeckeWeil.EN.FunctorOps
public import OAI.NumberTheory.HeckeWeil.EN.ImageAPI
public import OAI.NumberTheory.HeckeWeil.EN.ProvePromotion

/-!
# Assembly of ImageAPI
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale} {A B : Reg s}

lemma images (G : Geo s) (f : Value A B) [EA G] : ImageResults G f where
  emit_pull hf := ENProof.emit_pull hf
  le_push hf := ENProof.le_push hf
  pull_emit hf := ENProof.pull_emit hf
  emit_push hf := ENProof.emit_push hf
  pull_lower hf := ENProof.pull_lower hf
  push_upper hf := ENProof.push_upper hf
  pull_upper hf := ENProof.pull_upper hf
  pull_cap hf := ENProof.pull_cap hf
  push_cap hf := ENProof.push_cap hf
  pull_anchor hf := ENProof.pull_anchor hf
  push_anchor hf := ENProof.push_anchor hf
  pull_raise hf := ENProof.pull_raise hf
  push_lowering hf := ENProof.push_lowering hf
  pull_shift hf := ENProof.pull_shift hf
  pull_mono hf := ENProof.pull_mono hf
  pull_sup hf := ENProof.pull_sup hf
  push_inf hf := ENProof.push_inf hf
  pull_comp hf := ENProof.pull_comp hf
  pull_pair hf := ENProof.pull_pair hf
  pull_neg hf := ENProof.pull_neg hf
  pull_add hf := ENProof.pull_add hf
  pull_tiny hf := ENProof.pull_tiny hf
  gap_pull_push hf := ENProof.gap_pull_push hf
  gap_pull hf := ENProof.gap_pull hf
  len_pull_zero hf := ENProof.len_pull_zero hf
  val_twist hf := ENProof.val_twist hf
  twist_cap hf := ENProof.twist_cap hf
  ker_twist hf := ENProof.ker_twist hf
  port_twist hf := ENProof.port_twist hf
  sup_twist hf := ENProof.sup_twist hf

lemma miscImages (G : Geo s) [EA G] : ImageMiscResults G where
  pull_id := ENProof.pull_id
  pull_zero := ENProof.pull_zero

/-- ImageAPI, including PromotionAPI. -/
theorem imageAPI : ImageAPI where
  toPromotionAPI := promotionAPI
  image G _ _ f _ _ := images G f
  imageMisc G _ _ := miscImages G

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
