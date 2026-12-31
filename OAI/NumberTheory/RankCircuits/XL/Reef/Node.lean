/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Ash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

variable {P Q : Pt (gulf W)}

namespace Hinge

/-- Points with equal depth agree up to sign and smooth points. -/
lemma separate (s : Hinge (shoal W)) (hc : (shoal W).c₄ ≠ 0)
    (hp : Ash P) (hq : Ash Q) (he : ‖P.dy‖ = ‖Q.dy‖) :
    P+Q ∈ coast W ∨ P-Q ∈ coast W := by
  by_contra! hf
  have hf₁ : Ash (P+Q) := hf.1
  have hf₂ : Ash (-P+Q) := by
    rw [show -P+Q = -(P-Q) by abel]; exact Ash.neg hf.2
  obtain ⟨m,c⟩ := Pt.exists_chord hp.ne hq.ne hf₁.ne
  obtain ⟨m',c'⟩ := Pt.exists_chord hp.neg.ne hq.ne hf₂.ne
  have hx : P.x - Q.x ≠ 0 := sub_ne_zero.mpr
    (fun e => hf₂.ne (by rw [c.eq_of_x e, neg_add_cancel]))
  have ht := c'.through
  rw [Pt.x_neg] at ht
  have u : P.dy = (m-m')*(P.x-Q.x) := by
    rw [Pt.dy_eq_sub hp.ne]; linear_combination ht - c.through
  have v : Q.dy = -((m+m'+(gulf W).a₁)*(P.x-Q.x)) := by
    rw [Pt.y_neg hp.ne] at ht
    rw [Pt.dy]; linear_combination ht + c.through
  rw [u,v,norm_neg,norm_mul,norm_mul] at he
  have ee := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) he
  obtain ⟨a,ha,hm⟩ := s.ash_chord hp hq hf₁ c
  obtain ⟨a',ha',hm'⟩ := s.ash_chord hp.neg hq hf₂ c'
  have test {x y} (h : (spray q).Res x y) : y = 0 ↔ ‖x‖ < 1 :=
    (show y = 0 ↔ (spray q).Res x 0 from
      ⟨fun e => e ▸ h,fun h' => h.unique h'⟩).trans spray_zero
  have e : a-a' = 0 ↔ a+a'+(isle W).a₁ = 0 := by
    rw [test (hm.sub hm'), test ((hm.add hm').add (sea W).a₁),ee]
  have ea : a-a' = 0 := by
    rcases ha.alt ha' with e' | e'
    · exact sub_eq_zero.mpr e'
    · rw [e,e']; ring
  have ec : (isle W).c₄ = 0 :=
    (s.offshore.double_iff ha).mp (by linear_combination ea + e.mp ea)
  apply hc
  exact (map_eq_zero (surf q (kL q))).mp (by rwa [← map_c₄])

end Hinge

private lemma deep_disc (E : WeierstrassCurve (QL q)) {n : ℕ}
    (h1 : Low 0 E.a₁) (h2 : Low 0 E.a₂) (h3 : Low n E.a₃) (h4 : Low n E.a₄)
    (h6 : E.a₆ = 0) : Low n E.Δ := by
  have hb : Low 0 E.b₂ := (h1.pow 2).add ((low_num 4).mul h2)
  have hc : Low n E.b₄ := ((low_num 2).right h4).add (h1.right h3)
  have hd : Low n E.b₆ := by
    rw [b₆,h6,mul_zero,add_zero,sq]
    exact h3.right h3
  have he : Low n E.b₈ := by
    rw [b₈,h6,mul_zero,mul_zero,add_zero,zero_sub,sq E.a₃,sq E.a₄]
    exact (((h1.mul h3).right h4).neg.add (h2.right (h3.right h3))).sub (h4.right h4)
  rw [Δ]
  have hc3 := (hc.pow 3).down (m := n) (by omega)
  have hd2 := (hd.pow 2).down (m := n) (by omega)
  exact ((((hb.pow 2).neg.right he).sub ((low_num 8).right hc3)).sub
    ((low_num 27).right hd2)).add ((((low_num 9).mul hb).mul hc).right hd)

namespace Buoy

variable (b : Buoy W V) (s : Hinge (shoal W))
include b s

private lemma deep {n} (ht : P ∈ sprayTor p W) (hp : Ash P) (hd : Low n P.dy) :
    Low n (gulf W).Δ := by
  have ht' := b.ash_twice ht hp
  obtain ⟨m,c⟩ := Pt.exists_chord hp.ne hp.ne ht'.ne
  obtain ⟨_,_,hm⟩ := s.ash_chord hp hp ht' c
  rw [← move_Δ _ P.x P.y, c.move_tangent]
  have h₂ := (sea W).a₂.bdd.add (((spray q).bdd_ofNat 3).mul (s.ash hp).x.bdd)
  exact deep_disc _ (low_bdd.mpr (sea W).a₁.bdd) (low_bdd.mpr h₂) hd
    ((low_bdd.mpr hm.bdd).right hd) rfl

private lemma finite_depth [(gulf W).IsElliptic] :
    (Set.image (fun P => ‖P.dy‖) {P | P ∈ cove p W ∧ Ash P}).Finite := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (norm_pos_iff.mpr (gulf W).isUnit_Δ.ne_zero) (norm_p_lt_one q)
  apply (Still.finite_band (q := q) (pow_pos (norm_p_pos q) n)).subset
  rintro _ ⟨P, ⟨ht,hp⟩, rfl⟩
  exact ⟨P.dy,⟨ht.2.dy,
    le_of_not_ge (fun hd => hn.not_ge (b.deep s ht.1 hp hd)),
    (s.ash_dy hp).1⟩,rfl⟩

variable (hc : (shoal W).c₄ ≠ 0)
include hc

open Filter in
lemma moored_of_fixed [(gulf W).IsElliptic] {v} (hv : FixedLane q V v) : b.Moored v := by
  intro k
  by_contra hk
  -- If level k is outside the smooth subgroup, so is every later level.
  have outside (j : ℕ) : Ash (b.node (k + j) v) := by
    intro h
    apply hk
    rw [b.compat_pow k j]
    exact (coast W).nsmul_mem h _
  -- One depth recurs arbitrarily far along the sequence.
  let depths := (fun P => ‖P.dy‖) '' {P | P ∈ cove p W ∧ Ash P}
  have returns : ∃ᶠ j in atTop, ∃ d ∈ depths, ‖(b.node (k + j) v).dy‖ = d :=
    Frequently.of_forall fun j => ⟨_, ⟨_, ⟨b.node_cove hv _, outside j⟩, rfl⟩, rfl⟩
  obtain ⟨_, ⟨P, ⟨ht, hp⟩, rfl⟩, freq⟩ := (b.finite_depth s).frequently_exists.mp returns
  obtain ⟨n, hn⟩ := ht.1
  -- At a return with j ≥ n, multiplication by p^j kills both P and -P.
  obtain ⟨j, hj, he⟩ := freq.forall_exists_of_atTop n
  have kill : (p.val ^ j : ℕ) • P = 0 := by
    obtain ⟨r, hr⟩ := pow_dvd_pow p.val hj
    rw [hr, mul_comm, mul_smul, hn, smul_zero]
  apply hk
  rw [b.compat_pow k j]
  rcases s.separate hc (outside j) hp he with h | h
  · simpa only [smul_add, kill, add_zero] using (coast W).nsmul_mem h (p.val ^ j)
  · simpa only [smul_sub, kill, sub_zero] using (coast W).nsmul_mem h (p.val ^ j)

omit b in
private lemma coast_square (P : Pt (gulf W)) :
    ride (frob q) (ride (frob q) P) - P ∈ coast W := by
  by_cases h : P ∈ coast W
  · exact (coast W).sub_mem (coast_frob (coast_frob h)) h
  rcases s.separate hc (s.ash_act h (frob q)) h (by rw [ride_dy,norm_gloc]) with e | e
  · have t := (coast W).sub_mem (coast_frob e) e
    rwa [map_add,add_comm (ride (frob q) P),add_sub_add_right_eq_sub] at t
  · have t := (coast W).add_mem (coast_frob e) e
    rwa [map_sub,sub_add_sub_cancel] at t

lemma multiplicative [(gulf W).IsElliptic] :
    ¬ V.Ur q ∧ V.HasInv q ∧
    V.trFr q = (q.val + 1 : ℤ_[p]) * pitch (shoal W) := by
  have hs : (pitch (shoal W) : ℤ_[p]) * pitch (shoal W) = 1 := by
    rw [← Int.cast_mul,pitch_sq,Int.cast_one]
  constructor
  · intro hur
    exact b.probe.not_scalar hs (fun v => b.eigen s hc
      (b.moored_of_fixed s hc (all_fixed_iff.mpr hur v)))
  obtain ⟨v,hv⟩ := b.probe.not_involution
  let w := fro q V *ᵥ (fro q V *ᵥ v) - v
  have hw : b.Moored w := by
    intro k
    unfold w fro
    rw [map_sub,← b.action,← b.action]
    exact coast_square s hc _
  have hn : w ≠ 0 := sub_ne_zero.mpr hv
  exact ⟨⟨w,hn,b.fixed hw⟩,b.probe.mult_trace hs hn (b.eigen s hc hw)⟩

end Buoy
end OAI.NumberTheory.RankCircuits.XL.Reef
