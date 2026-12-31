/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Canon
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.CRT

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

variable
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

/-- Lattice on xy from relaxing gluing; recover y by restriction. -/
def double (x y : P.T) := P.lat x ⊓ P.lat y

lemma lat_double (x y : P.T) : P.lat (x*y) ≤ P.double x y :=
  le_inf (P.lat_mono (dvd_mul_right ..)) (P.lat_mono (dvd_mul_left ..))

variable {P} {x y : P.T} {a b : P.F} {L M : P.Lattice}
namespace Fork

variable (h : P.Fork x y)
include h

lemma goes (ha : a ∈ P.lat x) : P.focusOn x y * a ∈ P.double x y :=
  ⟨(P.on_lat x).of_eq (by simp [h.focus]) ha,
    (P.on_lat y).of_zero (by simp [h.focus])⟩

/-- Projection to one component of the relaxed lattice
descends modulo the unrelaxed one; its kernel is the box cut. -/
lemma lands : P.focusOn x y * a ∈ P.lat (x*y) ↔ a ∈ P.cut x y := by
  rw [mem_lat,mem_cut]
  constructor
  · rintro ⟨t,e⟩
    have ey := P.atX_mono (dvd_mul_left y x) e.symm
    rw [map_mul,h.focus.2,zero_mul,P.atX_ι_zero h.right] at ey
    obtain ⟨t,rfl⟩ := ey
    exact ⟨t, by simpa only [map_mul,h.focus.1,one_mul]
      using P.atX_mono (dvd_mul_right x y) e⟩
  · rintro ⟨t,e⟩
    exact ⟨y*t,h.combine (by rw [map_mul,h.focus.1,one_mul,e])
      (by simp [h.focus,P.atX_self])⟩

lemma onto (ha : a ∈ P.double x y) :
    ∃ z ∈ P.lat x, a - P.focusOn x y * z ∈ P.lat (x*y) := by
  obtain ⟨t,e⟩ := P.mem_lat.mp ha.2
  refine ⟨a - P.ι t, sub_mem ha.1 (P.ι_lat _ _), P.mem_lat.mpr ⟨t, h.combine ?_ ?_⟩⟩
  · simp [h.focus]
  · rw [map_sub,map_mul,h.focus.2,zero_mul,sub_zero,e]

lemma rix_double :
    rix (P.lat (x*y)) (P.double x y) = mult x y := by
  rw [← P.rix_cut h.left]
  symm
  exact rix_via ((P.focusOn x y) • LinearMap.id)
    (fun _ _ => h.lands.symm) (fun _ => h.goes) (fun _ => h.onto)

lemma lat_sup : P.lat y ⊔ P.lat x = ⊤ := by
  have cop : P.I y ⊔ P.I x = ⊤ := by
    rw [I, I, ← Submodule.restrictScalars_sup,
      ((Ideal.isCoprime_span_singleton_iff _ _).mpr h.cop.symm).sup_eq,
      Submodule.restrictScalars_top]
  exact top_unique (cop.ge.trans (sup_le_sup (P.on_lat y) (P.on_lat x)))

lemma rix_relax (k : P.lat y ≤ L) :
    rix (P.lat (x*y)) (P.lat x ⊓ L) = mult x y * rix (P.lat y) L := by
  -- By modularity, adding lat y to lat x ∩ L recovers L.
  have span : P.lat y ⊔ (P.lat x ⊓ L) = L := by
    rw [← sup_inf_assoc_of_le _ k, h.lat_sup, top_inf_eq]
  rw [← h.rix_double, ← rix_mul (P.lat_double x y) (inf_le_inf le_rfl k)]
  congr 1
  calc
    _ = rix (P.lat y) (P.lat x ⊓ L) := rix_congr fun _ ha => and_iff_right ha.1
    _ = rix (P.lat y) L := by rw [← rix_sup, span]

end Fork

end OAI.NumberTheory.RankCircuits.WPrism
