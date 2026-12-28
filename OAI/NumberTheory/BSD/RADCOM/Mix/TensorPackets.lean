/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Marker
public import OAI.NumberTheory.BSD.RADCOM.Mix.Many
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenCut

/-!
# Tensor products of packets

For pairwise apart frames with admissible widths, a dual packet
supported on one factor tensors with the full cuts on the others.
We apply this to rays and to pure marker frames.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet

variable {ι : Type*} {a : ℕ} {T : Tower} {W : Coh}

section Cylinder
variable [DecidableEq ι]
  {s : Finset ι} {f : ι → Frame a} {q : ι → HMat ℕ} {i : ι}

variable {M : Mix T W a} [W.Zonal] [M.Laws] [BackAPI]

lemma PacketLaws.dualPacket_sum (hp : M.PacketLaws)
    (h : ∀ j ∈ s, (f j).OK (q j))
    (hd : (s : Set ι).Pairwise fun j k => (f j).Apart (f k))
    (hi : i ∈ s) {v} (hv : (f i).Row v) (P r) :
    M.dualPacket (s.sup f) (∑ j ∈ s, q j) v P r =
      s.ten (fun j => if i = j then M.dualPacket (f j) (q j) v P r
        else (M.H (f j) (q j)).full) := by
  -- Split off i. The remaining factors carry only full cuts.
  have rest : ∀ j ∈ s.erase i, (f j).OK (q j) :=
    fun j hj => h j (Finset.mem_of_mem_erase hj)
  have pair := hd.mono (Finset.erase_subset i s)
  have apart := Frame.apart_finset_sup (h i hi).valid
    (fun j hj => hd hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm) pair
  let U := fun j => if i = j then M.dualPacket (f j) (q j) v P r else (M.H (f j) (q j)).full
  have bound (j) : U j ≤ (M.H (f j) (q j)).full := by
    unfold U
    split
    · exact M.dualPacket_le ..
    · exact le_rfl
  -- Apartness lets us put i first in the ordered tensor product.
  have commute : (s : Set ι).Pairwise (fun j k => Commute (U j) (U k)) := by
    intro j hj k hk hne
    exact (W.apart_H (M.apart (hd hj hk hne) (h j hj) (h k hk))).commute_cut
      (bound j) (bound k)
  rw [← Finset.insert_erase hi, Finset.sup_insert, Finset.sum_insert (Finset.notMem_erase i s),
    hp.dualPacket_add_left apart (h i hi) (.sum rest pair) hv,
    Finset.ten_insert (Finset.notMem_erase i s), if_pos rfl]
  · rw [H, M.obj_sum rest pair, Finset.map_ten' W.H W.H_one W.H_mul, Ob.full_ten]
    apply congrArg (_ * ·)
    exact Finset.ten_congr' fun j hj => (if_neg (Finset.ne_of_mem_erase hj).symm).symm
  · rw [Finset.insert_erase hi]
    exact commute

end Cylinder

variable [Fintype ι]
variable {p : ι → Post a} {w : ℚ}

/-- Pure marker frame on post markers. -/
def marks (p : ι → Post a) : Frame a := ⟨(frames p).mark, ∅⟩

@[simp] lemma mark_marks (p : ι → Post a) : (marks p).mark = (frames p).mark := rfl

@[simp] lemma slots_marks (p : ι → Post a) : (marks p).slots = ∅ := rfl

section
variable {M : Mix T W a} [W.Zonal] [M.Laws]
variable [DecidableEq ι]

lemma PacketLaws.bpacket_rays [BackAPI] (ha : M.PacketLaws) (hp : Spread p)
    (c : ι → ℚ) (hw : 0 < w) (i : ι) (P r) :
    M.bpacket (frames p) (rays p c w) (p i).z P r =
      Finset.univ.ten (fun j =>
        let t := w • (p j).ray (c j)
        if i = j then M.bpacket (p j).fr t (p j).z P r
        else (M.H (p j).fr t).full) := by
  rw [bpacket, frames, rays, ha.dualPacket_sum (fun j _ => ((p j).ok_ray _ hw).ok)
    (fun _ _ _ _ h => hp h) (Finset.mem_univ i) (p i).row]
  apply Finset.ten_congr'
  intro j _
  dsimp
  by_cases h : i = j
  · rw [h]
  · simp [h]

end

lemma valid_marks (p : ι → Post a) : (marks p).Valid :=
  (frames_valid p).mono ⟨Finset.Subset.refl _, (by simp)⟩

def Post.pure (p : Post a) : Frame a := ⟨{p.z}, ∅⟩

section
variable (t : Post a)

@[simp] lemma Post.mark_pure : t.pure.mark = {t.z} := rfl
@[simp] lemma Post.slots_pure : t.pure.slots = ∅ := rfl
@[simp] lemma Post.axes_pure : t.pure.axes = {t.z} := by simp [pure]

lemma Post.pure_le : t.pure ≤ t.fr := Frame.le_iff.mpr (by simp)

@[simp] lemma Post.valid_pure : t.pure.Valid := t.valid.mono t.pure_le

lemma Post.ok_pure (hw : 0 < w) : t.pure.OK (w • t.sq) :=
  ⟨t.valid_pure, by rw [t.axes_pure]; exact t.width_sq.rat_smul _,
   t.pd_sq.rat_smul hw⟩

lemma Post.row_pure : t.pure.Row (QMat.unitRow t.z) :=
  t.valid_pure.row_unitRow (by simp)
end

lemma marks_eq_sup (p : ι → Post a) : marks p = Finset.univ.sup (fun i => (p i).pure) := by
  apply Frame.ext
  · simp [Frame.mark_finset_sup, frames]
  · ext; simp [Frame.slots_finset_sup]

lemma Spread.pure_apart (hp : Spread p) :
    Set.Pairwise (Finset.univ : Finset ι) (fun i j => (p i).pure.Apart (p j).pure) :=
  fun _ _ _ _ h => (hp h).mono (p _).pure_le (p _).pure_le


variable [T.CoreBridge] [W.Coords] (M : Mix T W a) [M.Core] [MarkerAPI]

lemma obj_pure (t : Post a) (hw : 0 < w) :
    M.obj t.pure (w • t.sq) = W.unary t.z w := by
  rw [t.sq_eq]
  exact M.obj_axis t.color_z hw

lemma obj_marks (hp : Spread p) (hw : 0 < w) :
    M.obj (marks p) (w • HMat.diagId (frames p).mark) =
      Finset.univ.ten (fun j => W.unary (p j).z w) := by
  rw [← hp.sq_sum, Finset.smul_sum, marks_eq_sup,
    M.obj_sum (fun j _ => (p j).ok_pure hw) hp.pure_apart]
  exact Finset.ten_congr' (fun j _ => M.obj_pure (p j) hw)

variable [T.Laws] [M.Energy] [M.Transfer] [PacketAPI]

omit [PacketAPI] in
lemma bpacket_pure (t : Post a) (hw : 0 < w) (P r) :
    M.bpacket t.pure (w • t.sq) t.z P r =
      (W.η.ob (W.unary t.z w)).perp (W.jet T.E t.z w P r) := by
  rw [t.sq_eq]
  exact M.bpacket_axis t.color_z hw _ _

variable [DecidableEq ι]

lemma bpacket_marks [BackAPI] (hp : Spread p) (hw : 0 < w) (i : ι) (P r) :
    M.bpacket (marks p) (w • HMat.diagId (frames p).mark) (p i).z P r =
      Finset.univ.ten (fun j =>
        if i = j then (W.η.ob (W.unary (p j).z w)).perp (W.jet T.E (p j).z w P r)
        else (W.H (W.unary (p j).z w)).full) := by
  rw [← hp.sq_sum, Finset.smul_sum, marks_eq_sup, bpacket,
    M.packets.dualPacket_sum (fun j _ => (p j).ok_pure hw) hp.pure_apart
      (Finset.mem_univ i) (p i).row_pure]
  apply Finset.ten_congr'
  intro j _
  split
  · subst j
    exact M.bpacket_pure (p i) hw _ _
  · rw [H, M.obj_pure _ hw]

end OAI.NumberTheory.BSD.RADCOM.Mix
