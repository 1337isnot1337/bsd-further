/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Desk
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cat

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I J K L : Type}

namespace Split

variable {f : I ↪ K} {g : J ↪ K}

theorem inl_inr (I J : Type) : Split (.inl : I ↪ I ⊕ J) (.inr : J ↪ I ⊕ J) := by
  constructor
  · intro i j; simp
  · rintro (i | j)
    · exact .inl ⟨i, rfl⟩
    · exact .inr ⟨j, rfl⟩

theorem symm (h : Split f g) : Split g f :=
  ⟨fun j i => (h.disj i j).symm, fun k => (h.cover k).symm⟩

@[elab_as_elim]
theorem eliminate
    (h : Split f g)
    {motive : K → Prop}
    (k : K) (left : ∀ i, motive (f i)) (right : ∀ j, motive (g j))
    : motive k := by
  rcases h.cover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact left _
  · exact right _

def equiv (h : Split f g) : I ⊕ J ≃ K :=
  Equiv.ofBijective (stitch f g h.disj) ⟨
    (stitch f g h.disj).injective,
    fun k => h.eliminate k (fun i => ⟨.inl i, rfl⟩) (fun j => ⟨.inr j, rfl⟩)
  ⟩

/-- Glue injections. -/
def glue (h : Split f g) (u : I ↪ L) (v : J ↪ L) (sep : Sep u v) : K ↪ L :=
  h.equiv.symm.toEmbedding.trans (stitch u v sep)

@[simp]
theorem glue_left (h : Split f g) (u : I ↪ L) (v : J ↪ L) (sep : Sep u v) (i)
    : h.glue u v sep (f i) = u i := by
  change stitch u v sep (h.equiv.symm (h.equiv (.inl i))) = _
  rw [Equiv.symm_apply_apply, stitch_inl]

@[simp]
theorem glue_right (h : Split f g) (u : I ↪ L) (v : J ↪ L) (sep : Sep u v) (j)
    : h.glue u v sep (g j) = v j := by
  change stitch u v sep (h.equiv.symm (h.equiv (.inr j))) = _
  rw [Equiv.symm_apply_apply, stitch_inr]

theorem row_ext [Finite I] [Finite J] {i : I ↪ K} {j : J ↪ K} (s : Split i j)
    {L : Type} {M N : QMat K L}
    (hl : QMat.select i * M = QMat.select i * N) (hr : QMat.select j * M = QMat.select j * N)
    : M = N := by
  apply QMat.ext
  intro k l
  induction k using s.eliminate with
  | left a => simpa only [QMat.select_mul_apply] using congrArg (fun m : QMat I L => m a l) hl
  | right a => simpa only [QMat.select_mul_apply] using congrArg (fun m : QMat J L => m a l) hr

theorem col_ext [Finite I] [Finite J] {i : I ↪ K} {j : J ↪ K} (s : Split i j)
    {L : Type} {M N : QMat L K} (hl : M * (QMat.select i).adj = N * (QMat.select i).adj)
    (hr : M * (QMat.select j).adj = N * (QMat.select j).adj)
    : M = N := by
  apply QMat.adj_eq_iff.mp
  apply s.row_ext
  · simpa only [QMat.adj_mul, QMat.adj_adj] using congrArg QMat.adj hl
  · simpa only [QMat.adj_mul, QMat.adj_adj] using congrArg QMat.adj hr

theorem orthogonal (h : Split f g) [Finite I] [Finite J]
    : QMat.select f * (QMat.select g).adj = 0 := by
  classical
  ext i j : 1
  rw [QMat.mul_adj_select_apply, QMat.select_apply, ite_eq_right (h.disj i j)]
  rfl

theorem resolution (h : Split f g) [Finite I] [Finite J] [Finite K]
    : (QMat.select f).adj * QMat.select f + (QMat.select g).adj * QMat.select g = 1 := by
  apply h.row_ext
  · simp [QMat.mul_add, ← QMat.mul_assoc, QMat.select_mul_adj f.injective, h.orthogonal]
  · simp [QMat.mul_add, ← QMat.mul_assoc, QMat.select_mul_adj g.injective, h.symm.orthogonal]

theorem cov_decomp (h : Split f g) [Finite I] [Finite J] [Finite K] (A : QMat L K)
    : A.cov = (A * (QMat.select f).adj).cov + (A * (QMat.select g).adj).cov := by
  apply HMat.ext
  simp only [HMat.mat_add, HMat.mat_cov, QMat.adj_mul, QMat.adj_adj]
  calc
    _ = A * (1 : QMat K K) * A.adj := by rw [QMat.mul_one]
    _ = _ := by simp only [← h.resolution, QMat.mul_add, QMat.add_mul, QMat.mul_assoc]

end Split

namespace PinEmb

variable {I' I₁ I₂ : Type} [Finite I] {P : Pins I} {P' : Pins I'}

/-- Verify column compatibility on one part of a pin list. -/
theorem compat_part
    {R : Pins I₁} [Finite I₁]
    (r : PinEmb R P) (r' : PinEmb R P')
    {g : I ↪ I'} {k : P.J ↪ P'.J} (ha : r.anc.trans g = r'.anc) (hp : r.pin.trans k = r'.pin)
    (i j)
    : (P'.mat * (QMat.select k).adj) i (r.pin j) = ((QMat.select g).adj * P.mat) i (r.pin j) := by
  rw [← QMat.mul_adj_select_apply, ← QMat.mul_adj_select_apply, QMat.mul_assoc, QMat.mul_assoc,
    r.compat, ← QMat.mul_assoc _ _ R.mat, ← QMat.adj_mul, ← QMat.adj_mul, QMat.select_mul,
    QMat.select_mul]
  change (P'.mat * (QMat.select (r.pin.trans k)).adj) i j
    = ((QMat.select (r.anc.trans g)).adj * R.mat) i j
  rw [ha, hp, r'.compat]

variable [Finite I₁] [Finite I₂] {L : Pins I₁} {R : Pins I₂}

/--
Combine two pin embeddings following a partition of pins (not
necessarily of anchors).
-/
def glue
    (l : PinEmb L P) (r : PinEmb R P) (h : Split l.pin r.pin)
    (l' : PinEmb L P') (r' : PinEmb R P') (hs : Sep l'.pin r'.pin)
    (g : I ↪ I') (hl : l.anc.trans g = l'.anc) (hr : r.anc.trans g = r'.anc)
    : PinEmb P P' where
  anc := g
  pin := h.glue _ _ hs
  compat :=
    QMat.ext fun i j => by
      induction j using h.eliminate with
      | left => exact compat_part l l' hl (by ext j; exact h.glue_left _ _ hs j) _ _
      | right => exact compat_part r r' hr (by ext j; exact h.glue_right _ _ hs j) _ _

end PinEmb

variable [Finite I] {P R Q : Pins I}

/-- Splitting for concatenation. -/
def Pins.split (P R : Pins I) : PinSplit P R (P.cat R) where
  left := P.inl R
  right := P.inr R
  left_anc := rfl
  right_anc := rfl
  pin := Split.inl_inr _ _

namespace PinSplit

def flip (t : PinSplit P R Q) : PinSplit R P Q :=
  ⟨t.right, t.left, t.right_anc, t.left_anc, t.pin.symm⟩

theorem left_adj (t : PinSplit P R Q) : Q.mat * (QMat.select t.left.pin).adj = P.mat := by
  rw [t.left.compat, t.left_anc, select_emb_refl, QMat.adj_one, QMat.one_mul]

theorem right_adj (t : PinSplit P R Q) : Q.mat * (QMat.select t.right.pin).adj = R.mat :=
  t.flip.left_adj

theorem cov (t : PinSplit P R Q) : Q.mat.cov = P.mat.cov + R.mat.cov := by
  rw [t.pin.cov_decomp Q.mat, t.left_adj, t.right_adj]

@[simp]
theorem mat_left (t : PinSplit P R Q) (i j) : Q.mat i (t.left.pin j) = P.mat i j := by
  rw [← QMat.mul_adj_select_apply, t.left_adj]

@[simp]
theorem mat_right (t : PinSplit P R Q) (i j) : Q.mat i (t.right.pin j) = R.mat i j :=
  t.flip.mat_left i j

variable (t : PinSplit P R Q)
variable
  {Q' : Pins J} (u : PinEmb P Q') (v : PinEmb R Q') (ha : u.anc = v.anc) (hp : Sep u.pin v.pin)

/-- Combine two embeddings along a pin split. -/
def glue
    (t : PinSplit P R Q)
    (u : PinEmb P Q') (v : PinEmb R Q') (ha : u.anc = v.anc) (hp : Sep u.pin v.pin)
    : PinEmb Q Q' :=
  PinEmb.glue t.left t.right t.pin u v hp u.anc
    (by rw [t.left_anc]; rfl) (by rw [t.right_anc, ha]; rfl)

@[simp]
theorem glue_anc : (t.glue u v ha hp).anc = u.anc := rfl

@[simp]
theorem left_glue : t.left.trans (t.glue u v ha hp) = u := by
  apply PinEmb.ext
  · simp
  · ext j
    exact t.pin.glue_left _ _ hp j

end PinSplit

variable [Finite J] {P' R' Q' : Pins J}

/-- Installing the same pins after extending the initial pin list. -/
structure PinSplit.Square
    (t : PinSplit P R Q) (t' : PinSplit P' R' Q') (left : PinEmb P P') (full : PinEmb Q Q') where
  right : PinEmb R R'
  left_full : t.left.trans full = left.trans t'.left
  right_full : t.right.trans full = right.trans t'.right
  surj : Function.Surjective right.pin

namespace PinSplit.Square

variable {t : PinSplit P R Q} {t' : PinSplit P' R' Q'} {e : PinEmb P P'} {f : PinEmb Q Q'}

theorem full_pin_right (p : t.Square t' e f) (j)
    : f.pin (t.right.pin j) = t'.right.pin (p.right.pin j) :=
  congrArg (fun k => k.pin j) p.right_full

def restrict
    (p : t.Square t' e f)
    {α' : R'.J ↪ ℕ} {c' : Ctx P'} {d' : Ctx Q'} (j : t'.Pair α' c' d')
    {α : R.J ↪ ℕ} (ht : α = p.right.pin.trans α')
    : t.Pair α (c'.restrict e) (d'.restrict f) where
  toEmb := j.toEmb
  anc_surj := j.anc_surj
  comm := by
    change (e.trans c'.incl).trans j.toPinEmb = t.left.trans (f.trans d'.incl)
    rw [PinEmb.trans_assoc, j.comm, ← PinEmb.trans_assoc, ← p.left_full]
    rfl
  split := by
    change Split j.pin (t.right.pin.trans (f.pin.trans d'.incl.pin))
    constructor
    · intro i k
      change _ ≠ d'.incl.pin (f.pin (t.right.pin k))
      rw [p.full_pin_right]
      exact j.split.disj _ _
    · intro l
      rcases j.split.cover l with h | ⟨k, rfl⟩
      · exact .inl h
      obtain ⟨k, rfl⟩ := p.surj k
      refine .inr ⟨k, congrArg d'.incl.pin (p.full_pin_right k)⟩
  colors := by
    rw [ht, j.colors]
    ext k
    exact congrArg (fun z => d'.paint (d'.incl.pin z)) (p.full_pin_right k).symm

end PinSplit.Square

end OAI.NumberTheory.BSD.RADCOM.C10
