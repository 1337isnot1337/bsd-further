/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Almanac
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Sand
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Lists
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.IceLimits

/-!
# Geometry after extraction

The aggregate price of the contact wires forces each tip pair distance
to be exact. Joint convexity propagates this equality outwards
along the rays. Take the homogeneous limit only after gluing the pages.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open Filter Topology WithLp
open OAI.NumberTheory.EllipticRank.Star (Tripod Hub)
open OAI.NumberTheory.EllipticRank.Star
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.Tensor

variable {S K : Type} [Field K] [MetricSpace S] [Zero S]

namespace Sand

variable (q : Sand S K)

def dot (i : Ray) (x : S) (a : ℝ) : Pages S := (i, toLp _ (x, a))

lemma horiz (i : Ray) (x y : S) (a : ℝ) :
    q.ice.dist (dot i x a) (dot i y a) = dist x y := by
  rw [dot,dot,q.flat, ← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq]
  simp

lemma vert (i : Ray) (x : S) (a b : ℝ) :
    q.ice.dist (dot i x a) (dot i x b) = |a-b| := by
  rw [dot,dot,q.flat, ← Real.dist_eq, ← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq]
  simp

lemma via (w x y z : Pages S) :
    q.ice.dist w z ≤ q.ice.dist w x + q.ice.dist x y + q.ice.dist y z :=
  (q.ice.dist_triangle w y z).trans (add_le_add (q.ice.dist_triangle w x y) le_rfl)

lemma across (i j : Ray) (x : S) (a b : ℝ) :
    q.ice.dist (dot i x a) (dot j x b) ≤ |a| + |b| := by
  have e : q.ice.dist (dot i x 0) (dot j x 0) = 0 := q.stitch ..
  simpa [vert,e] using q.via (dot i x a) (dot i x 0) (dot j x 0) (dot j x b)

lemma contact {i j : Ray} (ne : i ≠ j) :
    q.ice.dist (tip i) (tip j) = 2 := by
  have le : ∀ e ∈ (Finset.univ : Finset Edge),
      q.ice.dist (tip e.1.1) (tip e.1.2) ≤ 2 :=
    fun _ _ => (q.across ..).trans (by norm_num)
  refine (Finset.sum_eq_sum_iff_of_le le).mp
    (le_antisymm (Finset.sum_le_sum le) ?_) ⟨(i,j),ne⟩ (Finset.mem_univ _)
  simpa [Nat.card_eq_fintype_card] using q.tips

variable [SMul ℝ S] (h : Charts S)
include h

lemma tips_one {i j : Ray} (ne : i ≠ j) (x : S) :
    q.ice.dist (dot i x 1) (dot j x 1) = 2 := by
  obtain ⟨_, _, _, _, f, hf, hz, _, ⟨v, rfl⟩, -⟩ := h x x
  refine (q.ice.parallel_dist
    (fun v => dot i (f v) 1) (fun v => dot j (f v) 1) 1
    (fun _ _ => by rw [q.horiz, hf.dist_eq, mul_one])
    (fun _ _ => by rw [q.horiz, hf.dist_eq, mul_one]) _
    (fun _ => q.across ..) v 0).trans ?_
  rw [hz]
  exact q.contact ne

lemma opposite {i j : Ray} (ne : i ≠ j) (x : S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q.ice.dist (dot i x a) (dot j x b) = a + b := by
  refine le_antisymm ((q.across ..).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb])) ?_
  -- Interpolating from the common origin to height R gives 2 ≤ D(R) / R.
  let R := max 1 (max a b)
  have h1 : 1 ≤ R := le_max_left _ _
  have hr : 0 < R := zero_lt_one.trans_le h1
  obtain ⟨u, w⟩ := max_le_iff.mp (show max a b ≤ R from le_max_right _ _)
  have ht : R⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(inv_pos.mpr hr).le, inv_le_one_of_one_le₀ h1⟩
  have B (k : Ray) : q.ice.Between R⁻¹ (dot k x 0) (dot k x R) (dot k x 1) := by
    simpa only [zero_add, smul_eq_mul, inv_mul_cancel₀ hr.ne'] using
      q.ice.between_add (dot k x) 1
        (fun _ _ => by rw [q.vert, Real.dist_eq, mul_one]) 0 R ht
  have e : q.ice.dist (dot i x 0) (dot j x 0) = 0 := q.stitch ..
  have d := q.ice.joint_dist ht (B i) (B j)
  rw [q.tips_one h ne, e, mul_zero, zero_add, le_inv_mul_iff₀ hr] at d
  have g := q.via (dot i x R) (dot i x a) (dot j x b) (dot j x R)
  rw [q.vert, q.vert, abs_of_nonneg (sub_nonneg.mpr u),
    abs_of_nonpos (sub_nonpos.mpr w)] at g
  linarith only [d, g]

def place (x : S) (r : Tripod) : Pages S := dot r.dir x r.radius

lemma fiber (x : S) (r s : Tripod) :
    q.ice.dist (place x r) (place x s) = dist r s := by
  rw [place, place, Hub.dist_eq]
  split
  · rename_i e; rw [e,q.vert]
  · rename_i ne; exact q.opposite h ne x r.radius_nonneg s.radius_nonneg

omit h [SMul ℝ S] in
lemma square_of_eq (x y : S) {r s : Tripod} (e : r.dir = s.dir) :
    q.ice.dist (place x r) (place y s) ^ 2 = dist x y ^ 2 + dist r s ^ 2 := by
  rw [place,place,e,dot,dot,q.flat,Duet.dist_sq,Hub.dist_eq,ite_eq_left e]
  rfl

lemma square (x y : S) (r s : Tripod) :
    q.ice.dist (place x r) (place y s) ^ 2 = dist x y ^ 2 + dist r s ^ 2 := by
  obtain ⟨i,j,ne,⟨a,rfl⟩,b,rfl⟩ := Hub.pair_line r s
  have d := (Hub.isometry_line ne).dist_eq
  let f (x : S) (a t : ℝ) := place x (Hub.line i j (a+t))
  have df (x a) (u v) : q.ice.dist (f x a u) (f x a v) = dist u v * 1 := by
    unfold f; rw [q.fiber h,d,dist_add_left,mul_one]
  have le (t) : q.ice.dist (f x a t) (f y b t) ≤ dist a b + dist x y := by
    refine (q.ice.dist_triangle _ (f x b t) _).trans ?_
    unfold f; rw [q.fiber h,d,dist_add_right,place,place,q.horiz]
  obtain ⟨t,ha,hb⟩ : ∃ t, 0 < a+t ∧ 0 < b+t := by
    obtain ⟨t,ht⟩ := exists_gt (max (-a) (-b))
    exact ⟨t,by simpa [neg_lt_iff_pos_add'] using ht⟩
  have eq := q.ice.parallel_dist _ _ 1 (df x a) (df y b) _ le 0 t
  simp only [f, add_zero] at eq
  rw [eq,q.square_of_eq,d,d,dist_add_right]
  rw [Hub.line_nonneg i j ha.le, Hub.line_nonneg i j hb.le,
    Hub.dir_ray i ha, Hub.dir_ray i hb]

def placard (z : Duet S Tripod) := place z.fst z.snd

def sheet : Ice (Duet S Tripod) K := q.ice.pull placard

lemma geom (x y : Duet S Tripod) : q.sheet.dist x y = dist x y := by
  rw [← sq_eq_sq₀ (q.sheet.dist_nonneg ..) dist_nonneg,
    sheet, QPrice.pull_dist, Duet.dist_sq]
  exact q.square h ..

omit h [SMul ℝ S] in
lemma roster : Lists (dist 0) q.sheet := by
  refine Lists.pull q.lists (fun _ => dist_nonneg) placard fun x => le_of_eq ?_
  rw [rad,dist_comm,dist_comm 0,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq, Duet.dist_sq x]
  change dist x.fst 0 ^ 2 + dist x.snd.radius 0 ^ 2 =
    dist x.fst 0 ^ 2 + dist x.snd 0 ^ 2
  simp [Hub.dist_zero]

end Sand

variable [SMul ℝ S]

/-- A price inducing the chart metric and satisfying the list bounds suffices.
Rescale the temperature and caps with the chart before passing to the homogeneous limit. -/
public theorem Lists.ready {p : Ice S K} (lists : Lists (dist 0) p)
    (h : Charts S) (hd : ∀ x y, p.dist x y = dist x y) : Ready S K := by
  obtain ⟨F, hF⟩ := p.homogenize h hd
  refine ⟨F, ?_⟩
  intro X _ s hs L hL T ht it
  refine balance_limit (f := 𝓝[>] (0 : ℝ))
    (d := fun r U => p.real (L.map (r • ·)) U / r - p.real (L.map (r • ·)) T / r)
    (w := fun _ => postage (dist 0) s)
    (fun U _ => (hF L U).sub (hF L T)) (fun _ _ => tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hp := Lists.pull lists (r' := fun x : S => r * dist 0 x)
    (fun _ => dist_nonneg) (r • ·) (fun x => by
      simpa only [h.smul_zero hr.le] using (h.dist hr.le 0 x).le) s hs L hL T ht it
  intro τ hτ σ vs hvs cap offers
  have cost : postage (fun x => r * dist 0 x) s (r * τ) =
      r * postage (dist 0) s τ := by
    rw [postage, postage, ← Finset.mul_sum, mul_add, mul_left_comm r]
  rw [← mul_nonneg_iff_of_pos_left hr, Finset.mul_sum]
  refine hp (r * τ) (mul_nonneg hr.le hτ) σ vs hvs
    (fun v => r * cap v) ?_
  intro v hv
  obtain ⟨l, hl⟩ := offers v hv
  refine ⟨l, fun i hi => ?_⟩
  simpa only [QPrice.pull_real, cost, mul_add, mul_sub, mul_div_cancel₀ _ hr.ne',
    mul_assoc] using mul_lt_mul_of_pos_left (hl i hi) hr

public theorem grow (build : AlmanacThm) : Grow := by
  intro K _ _ _ S _ _ _ h ready
  obtain ⟨a⟩ := build K S h ready
  obtain ⟨q⟩ := a.sand
  exact Lists.ready q.roster (h.prod Charts.tripod) (q.geom h)

end OAI.NumberTheory.BSD.RADCOM.TPM
