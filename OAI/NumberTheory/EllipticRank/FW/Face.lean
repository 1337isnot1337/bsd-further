/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.FW.Joint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Scene
variable {p : ★(Stage)}

@[internal] def Fresh (s : Scene p) := ★(s.n fog = 0)
@[internal] def count (s : Scene p) : ℝˢ := ★(s.count)

theorem count_fog (s : Scene p) : (s.fill F).count = s.count := by
  standardize
  simp [Shape.count]

theorem Fresh.fill {s : Scene p} (h : s.Fresh) {i} (ne : i ≠ F) : (s.fill i).Fresh := by
  standardize with h ne; rwa [Board.push_off _ _ _ _ (Ne.symm ne)]

end Scene

theorem red_nf : R ≠ F := by standardize; decide
theorem blue_nf : B ≠ F := by standardize; decide
theorem mark_nf : M ≠ F := by standardize; decide

namespace Cube
variable {p : ★(Stage)} (a : Cube p V)

theorem fresh_clear (s : Scene p) (h : s.Fresh) :
    |(a.store s).dim - a.unit| ≤ a.δ := a.clear s h

theorem fog_bill (s : Scene p) (h : s.Fresh) :
    a.signal * G.res s.count - 2 * a.δ ≤ (a.drop s F).dim ∧
    (a.drop s F).dim ≤ a.signal * G.res s.count + 3 * a.δ := by
  have t : |(a.store (s.fill F)).dim - (a.unit - a.signal * G.res (s.fill F).count)| ≤ a.δ :=
    a.mist _ (by standardize; simp [Stage.full])
  rw [s.count_fog] at t
  constructor <;> linarith only [abs_le.mp (a.fresh_clear s h),abs_le.mp t,
    (a.drop_bill s F).1,(a.drop_bill s F).2]

/-- Completing a non-fog color at empty fog is almost injective. -/
theorem ride_lower {s : Scene p} (h : s.Fresh) {i} (nf : i ≠ F)
    {U : V.Sub} (le : U ≤ a.store s) :
    U.dim - 3 * a.δ ≤ ((a.ride s i).image U).dim := by
  have t : (U ⊓ (a.ride s i).ker).dim ≤ (a.drop s i).dim :=
    Sub.dim_mono (inf_le_inf le le_rfl)
  linarith only [t,(a.drop_bill s i).2,
    (abs_le.mp (a.fresh_clear s h)).2,
    (abs_le.mp (a.fresh_clear (s.fill i) (h.fill nf))).1,
    (a.ride s i).dim_inf_ker_add_image U]

/-- The fog kernel pushed forward by completion along `i`.
At empty fog and `i ≠ F` this retains (up to small error) the
`signal * count` dimension. Compare two such arms at the final
vertex of a square in distinct non-fog colors. -/
def arm (s : Scene p) (i : Color) : V.Sub := (a.ride s i).image (a.drop s F)

theorem arm_bill {s : Scene p} (h : s.Fresh) {i} (nf : i ≠ F) :
    a.signal * G.res s.count - 5 * a.δ ≤ (a.arm s i).dim ∧
    (a.arm s i).dim ≤ a.signal * G.res s.count + 3 * a.δ := by
  unfold arm
  constructor
  · linarith only [(a.fog_bill s h).1,
      a.ride_lower h nf (show a.drop s F ≤ a.store s from inf_le_left)]
  · exact (Hom.dim_image_le ..).trans (a.fog_bill s h).2

def double (s : Scene p) (i j) := (a.ride (s.fill i) j).comp (a.ride s i)

theorem double_comm (s i j) (ne : i ≠ j) :
    a.double s i j = a.double s j i := a.ride_comm _ _ _ ne

theorem double_lower {s : Scene p} (h : s.Fresh) {i j} (hi : i ≠ F) (hj : j ≠ F)
    {U : V.Sub} (le : U ≤ a.store s) :
    U.dim - 6 * a.δ ≤ ((a.double s i j).image U).dim := by
  have le' : (a.ride s i).image U ≤ a.store (s.fill i) :=
    (Hom.image_mono _ le).trans (a.ride_in s i)
  rw [double,Hom.image_comp]
  linarith only [a.ride_lower h hi le,a.ride_lower (h.fill hi) hj le']

/-- Any face forces common incidence. -/
theorem common_lower {s : Scene p} (h : s.Fresh) {i j} (hi : i ≠ F) (hj : j ≠ F)
    (ne : i ≠ j) :
    a.signal * G.res s.count - 8 * a.δ ≤
      (a.arm (s.fill i) j ⊓ a.arm (s.fill j) i).dim := by
  have incl {k} (l) (hk : k ≠ F) :
      (a.double s k l).image (a.drop s F) ≤ a.arm (s.fill k) l := by
    rw [double,Hom.image_comp]
    exact Hom.image_mono _ (a.ride_drop s k F hk)
  refine le_trans ?_ (Sub.dim_mono (le_inf (incl j hi)
    (by rw [a.double_comm _ _ _ ne]; exact incl i hj)))
  linarith only [(a.fog_bill s h).1,
    a.double_lower h hi hj (show a.drop s F ≤ a.store s from inf_le_left)]

/-- For intersection upper bound: pull the would-be arm source (fog kernel
at intermediate vertex) back to starting vertex. This retains nearly all
arm dimension since cokernel small. See `common_paid`: comparing dimension
of sums reduces arm intersection cost to pull intersection cost. -/
def pull (s : Scene p) (i : Color) :=
  a.store s ⊓ (a.ride s i).preimage (a.drop (s.fill i) F)

theorem double_pull (s i j) :
    (a.double s i j).image (a.pull s i) ≤ a.arm (s.fill i) j := by
  rw [double,Hom.image_comp]
  exact Hom.image_mono _ (Hom.image_le.mpr inf_le_right)

/-- A preimage inside the starting space counts the kernel and the part of
`U` reached by the completion. -/
theorem dim_restricted_preimage (s i) (U : V.Sub) :
    (a.store s ⊓ (a.ride s i).preimage U).dim =
      (a.drop s i).dim + ((a.ride s i).image (a.store s) ⊓ U).dim := by
  rw [drop, ← (a.ride s i).dim_inf_ker_add_image, inf_assoc,
    inf_eq_right.mpr ((a.ride s i).ker_le_preimage U), Hom.image_inf_preimage]

theorem pull_dim (s i j) : (a.arm (s.fill i) j).dim - a.δ ≤ (a.pull s i).dim := by
  let X := (a.ride s i).image (a.store s)
  let K := a.drop (s.fill i) F
  have missed : K.leak X ≤ a.δ := by
    refine (Sub.leak_mono_left (show K ≤ a.store (s.fill i) from inf_le_left) X).trans ?_
    rw [Sub.leak, inf_eq_right.mpr (a.ride_in s i)]
    exact a.ride_short s i
  rw [pull, a.dim_restricted_preimage, inf_comm X, arm]
  unfold Sub.leak at missed
  linarith only [missed, (a.ride (s.fill i) j).dim_image_le K, Sub.dim_nonneg (a.drop s i)]

theorem common_paid {s : Scene p} (h : s.Fresh) {i j} (hi : i ≠ F) (hj : j ≠ F)
    (ne : i ≠ j) :
    (a.arm (s.fill i) j ⊓ a.arm (s.fill j) i).dim ≤
      (a.pull s i ⊓ a.pull s j).dim + 8 * a.δ := by
  have le : a.pull s i ⊔ a.pull s j ≤ a.store s := sup_le inf_le_left inf_le_left

  have sup_in : (a.double s i j).image (a.pull s i ⊔ a.pull s j) ≤
      a.arm (s.fill i) j ⊔ a.arm (s.fill j) i := by
    rw [Hom.image_sup]
    exact sup_le_sup (a.double_pull ..)
      (by rw [a.double_comm _ _ _ ne]; exact a.double_pull ..)
  linarith only [a.pull_dim s i j,a.pull_dim s j i,a.double_lower h hi hj le,
    Sub.dim_mono sup_in,Sub.dim_inf_add_sup (a.pull s i) (a.pull s j),
    Sub.dim_inf_add_sup (a.arm (s.fill i) j) (a.arm (s.fill j) i)]

/-- Commuting the square identifies the pull with the preimage under fog
of the kernel of the subsequent color completion. -/
theorem pull_via_fog (s i) (nf : i ≠ F) :
    a.pull s i = a.store s ⊓ (a.ride s F).preimage (a.ride (s.fill F) i).ker := by
  rw [pull, drop, Hom.preimage_inf, ← inf_assoc,
    inf_eq_left.mpr (Hom.image_le.mp (a.ride_in s i))]
  unfold Hom.ker
  rw [← Hom.preimage_comp, a.ride_comm s i F nf, Hom.preimage_comp]

/-- The two pulls intersect in the preimage of the joint kernel.
Rank-nullity adds the initial fog kernel to the part of the joint kernel
reached by fog completion. -/
theorem common_upper {s : Scene p} (h : s.Fresh) (state : ★(s.n red = 0 ∧ s.n blue = 0)) :
    (a.arm (s.fill R) B ⊓ a.arm (s.fill B) R).dim ≤
      a.signal * G.res s.count + 12 * a.δ := by
  refine (a.common_paid h red_nf blue_nf red_blue).trans ?_
  let K := (a.ride (s.fill F) B).ker ⊓ (a.ride (s.fill F) R).ker
  have reached : ((a.ride s F).image (a.store s) ⊓ K).dim ≤ a.δ := by
    refine (Sub.dim_mono (inf_le_inf (a.ride_in s F) (le_refl K))).trans ?_
    unfold K
    rw [← inf_assoc]
    refine a.joint (s.fill F) ?_
    standardize with state
    simp [state.1, state.2, Stage.full]
  rw [inf_comm (a.pull s R), a.pull_via_fog s B blue_nf, a.pull_via_fog s R red_nf,
    inf_inf_inf_comm, inf_idem, ← Hom.preimage_inf, a.dim_restricted_preimage]
  linarith only [reached, (a.fog_bill s h).2]

end Cube
end OAI.NumberTheory.EllipticRank.FW
