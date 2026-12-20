/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Arsenal

@[expose] public noncomputable section

namespace OAI.NumberTheory.RankCircuits.Config

variable {S : Scene} {K α β : Type} [Field K]

/-- Include an ordinary configuration by giving it no script tokens. -/
def bare : Config S K α →+ XCfg S K α where
  toFun x := ⟨x.records, x.sensors, 0⟩
  map_zero' := rfl
  map_add' _ _ := by ext1 <;> simp

lemma Valid.bare {x : Config S K α} (hx : x.Valid) : (Config.bare x).Valid :=
  ⟨hx.sep, hx.good, by simp [Config.bare]⟩

lemma Mix.bare {x y z : Config S K α} {t : ℝ} (h : Mix t x y z) :
    XCfg.Mix t (Config.bare x) (Config.bare y) (Config.bare z) := by
  induction h with
  | refl => exact .refl _
  | add _ _ a b => simpa only [map_add] using a.add b
  | record f h => exact .record f h
  | mask => exact XCfg.Mix.mask

lemma bare_record (p : S.Site) (f : α → β) :
    bare (record (K := K) p f) = XCfg.record p f := rfl

lemma bare_sensor (z : Sensor K α) :
    bare (sensor (S := S) z) = XCfg.sensor z := rfl

lemma bare_pull (f : β → α) (x : Config S K α) :
    bare (pull f x) = XCfg.pull f (bare x) := rfl

/-- Restrict a single extended price system to ordinary configurations. -/
def restrict [NumberField K] (C : XCfg.Costs S K) : Costs S K where
  cost v x := C.cost v (bare x)
  nonneg v _ hx := C.nonneg v hx.bare
  prod v _ _ hx hy := by
    simpa only [prod, XCfg.prod, map_add, bare_pull] using C.prod v hx.bare hy.bare
  pull v _ hx e := C.pull v hx.bare e
  mono v _ y hx hy := C.mono v (y := bare y) hx.bare ⟨hy, by simp [bare]⟩
  free v _ hx _ _ _ h := C.free v hx.bare h
  shift v _ hx d := C.shift v hx.bare d
  convex v _ _ _ hx hy _ ht hz := C.convex v hx.bare hy.bare ht hz.bare
  move v x _ _ _ h _ f hx := C.move v (x := bare x) h (f := f) hx.bare
  diag v α _ _ a _ hs := by simpa only [map_sum, bare_record] using C.diag v α a hs
  pair v α _ _ _ _ _ h := C.pair v α h
  copy hv _ hx a _ _ hs hr _ _ h := by
    simpa only [map_add, map_sum, bare_record] using C.copy hv hx.bare a hs hr h
  held_sensor hv _ hx _ hz h := C.held_sensor hv hx.bare hz h
  mask_zero hv _ hx b f c := C.mask_zero hv hx.bare b f c
  scale hx _ ht := C.scale hx.bare ht
  arch_held hx _ hz h _ _ hb bound := C.arch_held hx.bare hz h hb bound
  fees := ⟨C.fees.fee, C.fees.nonneg⟩
  fin_le hx v := C.fin_le hx.bare v
  arch_le hx σ := by simpa [XCfg.Fees.total, Fees.total, bare] using C.arch_le hx.bare σ
  pf hx s := C.pf hx.bare s
  cert hd c _ hε := by
    simpa only [cluster, XCfg.cluster, map_add, map_sum, bare_record, mask, XCfg.mask, bare_sensor]
      using C.cert hd c hε

end OAI.NumberTheory.RankCircuits.Config
