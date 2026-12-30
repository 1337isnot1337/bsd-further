/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Statement
import all OAI.NumberTheory.BSD.RADCOM.C04.Search.Indices
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Density
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Return

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open Filter OAI.NumberTheory.HeckeWeil.AR

/-! ### The greedy principle -/

/--
x is drawn from some menu before u, and at most ε more costly
than any choice at u.
-/
def Offer {X : Type*} (menu : ℕ → Set X) (cost : X → ℝ) (ε : ℝ) (u : ℕ) (x : X) : Prop :=
  (∃ v < u, x ∈ menu v) ∧ ∀ y ∈ menu u, cost x ≤ cost y + ε

lemma pick_offer {ι : Type*} {X : ι → Type*} [∀ n, Nonempty (X n)]
    {U : Ultrafilter ι} {menu : ∀ n, ℕ → Set (X n)} {cost : ∀ n, X n → ℝ}
    (exists_zero : ∀ᶠ n in U, (menu n 0).Nonempty)
    {M ε : ℝ} (bound : ∀ n x, cost n x ∈ Set.Icc 0 M) (pos : 0 < ε) :
    ∃ x : ∀ n, X n, ∀ᶠ u in atTop, ∀ᶠ n in U, Offer (menu n) (cost n) ε u (x n) := by
  classical
  let cuts : Set ℝ := {a | ∃ v : ℕ, ∀ᶠ n in U, ∃ x ∈ menu n v, cost n x ≤ a}
  have exists_cut : cuts.Nonempty := by
    refine ⟨M, 0, ?_⟩
    filter_upwards [exists_zero] with n ⟨x,hx⟩ using ⟨x,hx,(bound n x).2⟩
  have bounded : BddBelow cuts := by
    use 0
    rintro a ⟨v,h⟩
    obtain ⟨n,x,_,b⟩ := h.exists
    exact (bound n x).1.trans b
  obtain ⟨a,⟨v,h⟩,lt⟩ := exists_lt_of_csInf_lt exists_cut (lt_add_of_pos_right _ pos)
  let x (n) : X n := Classical.epsilon (fun y => y ∈ menu n v ∧ cost n y ≤ a)
  use x
  filter_upwards [eventually_gt_atTop v] with u hu
  have bad : ∀ᶠ n in U, ¬ ∃ y ∈ menu n u, cost n y ≤ a - ε :=
    Ultrafilter.eventually_not.mpr fun low =>
      (sub_lt_iff_lt_add.mpr lt).not_ge (csInf_le bounded ⟨u,low⟩)
  filter_upwards [h, bad] with n good no
  have hx : x n ∈ menu n v ∧ cost n (x n) ≤ a := Classical.epsilon_spec good
  refine ⟨⟨v,hu,hx.1⟩, fun y hy => hx.2.trans ?_⟩
  exact sub_le_iff_le_add.mp (lt_of_not_ge fun e => no ⟨y,hy,e⟩).le

/-! ### Greedy specification -/

variable {g n k l : ℕ}

def menu (n k : ℕ) (i : Axis g) (u : ℕ) : Set (Shape n i) :=
  {s | ∃ (z : Bin n) (t : ℕ), t ≤ k ∧ s = (Ruler.mk (k := k) u).pre z t}

lemma menu_zero (k : ℕ) (i : Axis g) :
    ∀ᶠ n in hyperfilter ℕ, (menu n k i 0).Nonempty := by
  filter_upwards [(eventually_gt_atTop 0).filter_mono Nat.hyperfilter_le_atTop]
    with n hn using ⟨_,⟨0,hn⟩,0,k.zero_le,rfl⟩

/-- Rate clipping for layouts of uncertain validity. -/
def clip (k : ℕ) (r : ℝ) : ℝ := max 0 (min r (bandwidth k))

lemma clip_bound (h : Fine g k) (r : ℝ) : clip k r ∈ Set.Icc 0 (bandwidth k) :=
  ⟨le_max_left .., max_le (zero_le_one.trans h.bandwidth) (min_le_right ..)⟩

lemma clip_eq {r : ℝ} (h : r ∈ Set.Icc 0 (bandwidth k)) : clip k r = r := by
  rw [clip, min_eq_left h.2, max_eq_right h.1]

namespace Layout

variable {L : Type 1} [RankLat L] (p : Layout g n k L) (c : L → ℝ)

def Planted (l : ℕ) : Prop :=
  ∀ i : Axis g, i.val < l → ∀ b : Fin k, ∀ x,
    Offer (menu n k i) (clip k ∘ p.rate c i x b) (η k) (p.j i) (p.plan i b x)

variable {p c}

lemma Planted.rich (a : p.Planted c (g+1)) (env : EnvJ n k p.j) (atlas : p.A.Ok)
    (one : total L = 1) (rent : Rent c (bandwidth k)) : p.Rich c := by
  have v : p.Valid := by
    refine ⟨env, atlas, one, fun i b x => ?_⟩
    obtain ⟨u,lt,z,t,le,eq⟩ := (a i i.isLt b x).1
    rw [eq]
    exact (env.ready i).suitable lt z le
  refine ⟨v, rent, ?_⟩
  intro i x b z t le
  have h := (a i i.isLt b x).2 ((p.rule i).pre z t) ⟨z,t,le,rfl⟩
  dsimp only [Function.comp_apply] at h
  rwa [clip_eq (v.rate_spec i x rent _ (v.suitable ..).ok).1,
    clip_eq (v.rate_spec i x rent _ ((env.ready i).pre_ok z le)).1] at h

end Layout

/-! ### Constructing plans -/

namespace Plant

variable {L : ℕ → Type 1} [∀ n, RankLat (L n)] (k : ℕ) (A : ∀ n, Atlas g n (L n)) (c : ∀ n, L n → ℝ)

/-- Plan through l axes. -/
def Can (l : ℕ) (j : Scale g) : Prop :=
  ∃ P : ∀ n, Plan g n k,
    ∀ᶠ n in hyperfilter ℕ,
      (Layout.mk (A n) j (P n)).Planted (c n) l

lemma zero (j) : Can k A c 0 j :=
  ⟨fun _ _ _ _ => .empty, Eventually.of_forall fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩

variable {k A c} (fine : Fine g k)
include fine

/-- Choose each block from the preceding blocks, before the new scale is known.
Later blocks have no effect on the rate, so the placeholders used during
recursion can all be replaced by the completed row in one step. -/
lemma next {i : Axis g} {j : Scale g} (can : Can k A c i.val j) :
    ∀ᶠ u in hyperfilter ℕ, Can k A c (i.val+1) (Function.update j i u) := by
  obtain ⟨P,h⟩ := can
  let BlockChoice := ∀ n, Hist k i.val → Shape n i
  let fill (z : Fin k → BlockChoice) (n) := Function.update (P n) i (fun b => z b n)
  let cost (b : Fin k) (z : Fin k → BlockChoice) x n :=
    clip k ∘ (Layout.mk (A n) j (fill z n)).rate (c n) i x b
  have : ∀ n, Nonempty (Shape n i) := fun _ => ⟨.empty⟩
  choose pick off using fun b z x =>
    pick_offer (cost := cost b z x) (menu_zero k i) (fun _ _ => clip_bound fine _) fine.ηpos
  let earlier (b : Fin k) (r : ∀ d, d < b → BlockChoice) (d : Fin k) : BlockChoice :=
    if hd : d < b then r d hd else fun _ _ => .empty
  let step (b : Fin k) (r : ∀ d, d < b → BlockChoice) : BlockChoice :=
    fun n x => pick b (earlier b r) x n
  let z := WellFounded.fix (C := fun _ : Fin k => BlockChoice) wellFounded_lt step
  let pre (b : Fin k) := earlier b (fun d _ => z d)
  have chosen (b : Fin k) (n x) : z b n x = pick b (pre b) x n := by
    exact congrFun (congrFun (WellFounded.fix_eq wellFounded_lt step b) n) x
  -- There are only finitely many blocks and histories, so one scale works for all.
  have offers := eventually_all.mpr fun b => eventually_all.mpr (off b (pre b))
  filter_upwards [offers.filter_mono Nat.hyperfilter_le_atTop] with u hu
  refine ⟨fill z, ?_⟩
  filter_upwards [h, eventually_all.mpr (fun b => eventually_all.mpr (hu b))] with n hn hn'
  let q := Layout.mk (A n) (Function.update j i u) (fill z n)
  have before (Q : Plan g n k) (hp : ∀ a : Axis g, a < i → Q a = P n a) :
      (Layout.mk (A n) j Q).Before q i.val :=
    ⟨rfl, fun a ha => (Function.update_of_ne (show a < i from ha).ne ..).symm,
      fun a ha => (hp a ha).trans (Function.update_of_ne (show a < i from ha).ne ..).symm⟩
  intro a ha b x
  change Offer _ (clip k ∘ q.rate (c n) a x b) _ (q.j a) (q.plan a b x)
  rcases (show a ≤ i from Nat.le_of_lt_succ ha).lt_or_eq with lt|eq
  · have e := before (P n) (fun _ _ => rfl)
    rw [← (e.mono lt.le).rate _ _ _ (fun _ _ => congrFun (e.plan a lt) _),
      ← e.scale a lt, ← e.plan a lt]
    exact hn a lt b x
  · subst a
    have same (d : Fin k) (hd : d.val < b.val) : fill (pre b) n i d = q.plan i d := by
      simp [q, fill, pre, earlier, show d < b from hd]
    have e := before (fill (pre b) n) (fun a ha => Function.update_of_ne ha.ne ..)
    rw [← e.rate _ _ _ same]
    simpa only [q, fill, Function.update_self, chosen, cost] using hn' b x

variable (A c)

lemma along (le : l ≤ g+1) :
    ∀ᶠ j in (axisUF (g+1) l le).toFilter, Can k A c l j := by
  induction l with
  | zero => exact Eventually.of_forall (zero k A c)
  | succ l ih =>
    rw [axisUF]
    exact (ih (Nat.le_of_succ_le le)).mono fun _ h => next fine (i := ⟨l,le⟩) h

lemma eventually_planted :
    ∀ᶠ y in searches g, ∃ P : Plan g y.2 k,
      (Layout.mk (A y.2) y.1 P).Planted (c y.2) (g+1) := by
  apply eventually_findUF.mpr
  filter_upwards [along A c fine le_rfl] with j ⟨P,h⟩
  exact h.mono fun n a => ⟨P n,a⟩

end Plant

/-! ### Putting it together -/

lemma Stage.funded [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] {L R : Type 1} [RankLat L] [RankLat R]
    {j : Scale g} (S : Stage L R n k j) {P : Plan g n k}
    (a : (Layout.mk S.A j P).Planted S.rent (g+1)) : S.Funded :=
  let p := Layout.mk S.A j P
  have h : p.Rich S.rent := a.rich S.env S.input.atlas S.one (S.pays.mono_width S.width)
  have law : ShapeLaw p.A p.j S.f := ⟨S.input.cap, fun _ _ _ {_} hs => S.input.level _ _ _ hs.1⟩
  ⟨p.book, h.book_ok law, h.high_yield⟩

theorem yield_done [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] : HighYield := by
  intro g k fine L R _ _ A c
  filter_upwards [Plant.eventually_planted A c fine] with y ⟨P,h⟩ S atlas rent
  exact S.funded (P := P) (by rw [atlas, rent]; exact h)

/-- Search bound: the integrated gap estimate. -/
public theorem search [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] : Statement :=
  statement_of_yield yield_done

end OAI.NumberTheory.BSD.RADCOM.Find.Search
