/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Statement
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ScoreProof
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.EnergyProof
import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Hilbert
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ProductSystem
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet

/-!
# Mixed charge comparison

Evaluating cell charges on the label realizes exactly Hilbert
space payments: flagged degrees give pairings with the weight;
flag pairings themselves are weight pairings. The energy side
after charging uses the scored energy identity.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Cost

open MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Sheet Energy
open scoped RealInnerProductSpace

noncomputable section

variable {α : Type} [MeasurableSpace α]
variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
variable {L : Label X.End α}

private abbrev lat (X : C.Ob) := Set.Iic X.full

private abbrev onX {V : Type*} (X : C.Ob) (d : Deg C.Cut V) : Deg (lat X) V := d.comap Subtype.val

private def evt (L : Label X.End α) (s : Set α) : lat X := ⟨L.cut s, L.cut_le_full s⟩

private def flag (L : Label X.End α) (u : Cell α) : F (lat X) := shift (indic (evt L u.s)) u.c

private theorem pair_flag (L : Label X.End α) (u v : Cell α)
    : pair (flag L u) (flag L v) = ⟪u.weight L.law,v.weight L.law⟫ := by
  have m {s} (ms : MeasurableSet s) : len (L.cut s) = L.law.real s :=
    (L.len_cut s).trans (L.len_proj ms)
  have t : total (lat X) = L.law.real Set.univ := by rw [← m MeasurableSet.univ, L.cut_univ]; rfl
  rw [flag, flag, pair_shift_left, pair_shift_right, pair_indic, len_indic, len_shift, len_indic,
    rate_F, t]
  change len (L.cut u.s ⊓ L.cut v.s) + v.c * len (L.cut u.s) + u.c * (len (L.cut v.s) + _ * v.c) = _
  rw [← L.cut_inter u.ms v.ms, m (u.ms.inter v.ms), m u.ms, m v.ms]
  simp only [Cell.weight, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, unit_inner_unit, Set.inter_univ, Set.univ_inter]
  ring

variable {ι : Type} [Fintype ι]

private def charged (L : Label X.End α) (D : Deg C.Cut ℝ) (u : ι → Cell α) (a : ι → ℝ)
    : Deg C.Cut ℝ :=
  D.plus fun U => (∑ i, a i * len (U ⊓ L.cut (u i).s)) + (∑ i, a i * (u i).c) * len U

private theorem charged_on (L : Label X.End α) (D : Deg C.Cut ℝ) (u : ι → Cell α) (a : ι → ℝ)
    : onX X (charged L D u a) = (onX X D).charges (fun i => flag L (u i)) a := by
  refine Deg.ext (fun _ => .rfl) fun U => ?_
  change D.deg U + ((∑ i, a i * len (U.val ⊓ L.cut (u i).s)) + (∑ i, a i * (u i).c) * len U.val)
    = D.deg U + ∑ i, pair (flag L (u i)) (indic U) * a i
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [flag, pair_shift_left, pair_indic, len_indic, inf_comm (evt ..)]
  change _ = (len (U.val ⊓ L.cut (u i).s) + (u i).c * len U.val) * _
  ring

private theorem charged_energy
    [C.Ab] [Nonempty α]
    {D : Deg C.Cut ℝ} (hd : (onX X D).EBase) (host : ∀ {U}, D.Reg U → U ≤ X.full)
    {f : α → ℝ} (hs : L.Scored D f)
    {g : Room L.law} (hg : g =ᵐ[L.law] f)
    (u : ι → Cell α)
    (a : ι → ℝ) (ha : 0 ≤ a)
    : ((onX X D).charges (fun i => flag L (u i)) a).energy
      = (sqHalf (g + put L.law u a) : EReal) := by
  let G := g + put L.law u a
  have hd' := hd.charges (fun i => flag L (u i)) ha
  rw [← charged_on] at hd' ⊢
  have hl : D.Law := (Deg.law_comap_Iic_iff @host).mp hd.toLaw
  have hl' : (charged L D u a).Law :=
    (Deg.law_comap_Iic_iff (d := charged L D u a) @host).mp hd'.toLaw
  let F (x : α) := f x + (∑ i, (u i).s.indicator (fun _ => a i) x) + ∑ i, a i * (u i).c
  have sc : L.Scored (charged L D u a) F := hs.charges hl (fun i => (u i).ms) ha _
  have hG : G =ᵐ[L.law] F := by
    refine (Lp.coeFn_add _ _).trans ((hg.add (put_rep _ u a)).trans ?_)
    exact Filter.Eventually.of_forall fun _ => (add_assoc _ _ _).symm
  refine (sc.energy_of_memLp hl' ((Lp.memLp G).ae_eq hG)).trans (congrArg _ ?_)
  rw [sqHalf, L2.inner_def, ← integral_div]
  apply integral_congr_ae
  filter_upwards [hG] with x hx
  change F x ^ 2 / 2 = ⟪G x,G x⟫ / 2
  rw [hx, Real.inner_apply, sq]

variable {B : Blocks} {v : Dims B} {d : Deg C.Cut (Form v)}

private theorem flag_fee
    (hd : (onX X d).EBase) (hr : ∀ E, d.Reg (L.cut E))
    (A : Form v) (f : α → ℝ) (hf : MemLp f 2 L.law)
    (h : ∀ {E}, MeasurableSet E → (d.test A).deg (L.cut E) = ∫ x in E, f x ∂L.law)
    (u : Cell α)
    : A.dot ((onX X d).fd (flag L u)) = ⟪u.weight L.law, hf.toLp f⟫ := by
  have r : (onX X d).Reg (evt L u.s) := hr _
  have e {E} (me : MeasurableSet E) : ⟪unit L.law me,hf.toLp f⟫ = A.dot (d.deg (L.cut E)) := by
    rw [unit_inner]
    refine Eq.trans ?_ (h me).symm
    apply setIntegral_congr_ae me
    filter_upwards [hf.coeFn_toLp] with x hx
    exact fun _ => hx
  rw [flag, hd.fd_shift (hd.adm_indic r), hd.fd_indic, map_add, map_smul, Cell.weight,
    inner_add_left, real_inner_smul_left, e, e, L.cut_univ]
  rfl

private theorem cost_eq
    {l r b : α → ℝ} (sl : MemLp l 2 L.law) (sr : MemLp r 2 L.law) (sb : MemLp b 2 L.law) (k : ℝ)
    : (∫ x, l x * r x - k * b x ^ 2 ∂L.law)
      = ⟪sl.toLp l,sr.toLp r⟫ - k * ⟪sb.toLp b,sb.toLp b⟫ := by
  have eq {f g : α → ℝ} (hf : MemLp f 2 L.law) (hg : MemLp g 2 L.law)
      : ⟪hf.toLp f,hg.toLp g⟫ = ∫ x, f x * g x ∂L.law := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hx, hy]
  simp_rw [eq,sq]
  rw [integral_sub, integral_const_mul]
  · exact sl.integrable_mul sr
  · exact (sb.integrable_mul sb).const_mul _

/-- Recover the total quadratic cost in one application of the mixed
inequality, varying the cells independently at each factor. -/
public theorem bound [C.Ab] [Nonempty α] {I : Type} [Fintype I]
    {d : I → Deg C.Cut (Form v)} {p q : Probe v} {l r b : I → α → ℝ}
    (s : ∀ i, CostCert L (d i) p q (l i) (r i) (b i))
    {e : ℝ} (cb : CrossBound (fun i => (d i).comap (Subtype.val : Set.Iic X.full → C.Cut)) p q e)
    : e ≤ ∑ i, ∫ x, l i x * r i x - p.k q * b i x ^ 2 ∂L.law := by
  let l' (i) := (s i).sl.toLp (l i)
  let r' (i) := (s i).sr.toLp (r i)
  let b' (i) := (s i).sb.toLp (b i)
  simp_rw [fun i => cost_eq (s i).sl (s i).sr (s i).sb]
  apply recover l' r' b'
  intro j _ u a c z h
  let d' i := onX X (d i)
  let f (i : I) (t : j) := flag L (u i t)
  have hr (i E) : (d i).Reg (L.cut E) := (s i).scored.reg E
  have reg (i t) : (d' i).FinReg (f i t) :=
    SimpleOn.shift ((s i).base.finReg_indic (show (d' i).Reg (evt L _) from hr i _)) _
  have bill_eq (i) :
      (d' i).adjust 0 (f i) (p.sq, a) (q.sq, c) (p.xy q, z) (p.k q) =
        bill (l' i) (r' i) (put L.law (u i) a) (put L.law (u i) c) -
          p.k q * bill (b' i) (b' i) (put L.law (u i) z) (put L.law (u i) z) := by
    let m t := (d' i).fd (f i t)
    let g t t' := pair (f i t) (f i t')
    have gp t t' : g t t' = ⟪(u i t).weight L.law,(u i t').weight L.law⟫ := pair_flag ..
    have mix t : (p.xy q).dot (m t) = ⟪(u i t).weight L.law,b' i⟫ :=
      flag_fee (s i).base (hr i) _ _ (s i).sb (s i).cross _
    exact congrArg₂ (· - ·)
      (payment_eq _ _ (l' i) (r' i) m g (u i)
        (fun t => flag_fee (s i).base (hr i) _ _ (s i).sl (s i).left (u i t))
        (fun t => flag_fee (s i).base (hr i) _ _ (s i).sr (s i).right (u i t)) gp a c)
      (congrArg (p.k q * ·) (payment_eq _ _ (b' i) (b' i) m g (u i) mix mix gp z z))
  have side_eq (i) :
      ((d' i).side (f i) ((p.sq, a) + (q.sq, c))).energy =
        (sqHalf (l' i + r' i + (put L.law (u i) a + put L.law (u i) c)) : EReal) := by
    have hd : (onX X ((d i).test (p.sq + q.sq))).EBase :=
      (s i).base.test (add_nonneg p.sq_nonneg q.sq_nonneg)
    have hg : (l' i + r' i : Room L.law) =ᵐ[L.law] (l i + r i) :=
      (Lp.coeFn_add _ _).trans ((s i).sl.coeFn_toLp.add (s i).sr.coeFn_toLp)
    rw [← put_add]
    exact charged_energy hd (s i).host (s i).scored hg (u i) _ (add_nonneg h.left h.right)
  have h0 := cb reg h
  change ((e + ∑ i, (d' i).adjust 0 (f i) (p.sq, a) (q.sq, c) (p.xy q, z) (p.k q) : ℝ) : EReal) ≤
    ∑ i, ((d' i).side (f i) ((p.sq, a) + (q.sq, c))).energy at h0
  simp_rw [bill_eq, side_eq, ← Deg.ereal_coe_sum, EReal.coe_le_coe_iff] at h0
  exact h0

end
end OAI.NumberTheory.BSD.RADCOM.C11.Cost
