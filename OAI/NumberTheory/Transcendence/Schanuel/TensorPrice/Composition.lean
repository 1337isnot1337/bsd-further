/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality

/-!
# TensorPrice: amortized splicing and transactions

This file proves the splicing lemma and develops properties of transactions
used in the separation argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {A B : Alpha K S} {r : ℝ} {m : ℕ} {x : Obj K S}

def Rate (A : Alpha K S) (m : ℕ) (x : Obj K S) (r : ℝ) : Prop :=
  ∀ c : ℝ,
    0 < c
      → ∀ ε : ℝ,
        0 < ε
          → ∃ D : Alpha K S,
            D.Finite ∧ D ⊆ A
              ∧ ∀ᶠ n in atTop,
                  DualBound (Words D (m*n)) (c * (m*n : ℕ)) ((r+ε) * (m*n : ℕ)) (x^n)

/--
Replace all words in B: charge r per copy, plus slack, with
precision budget permitted to increase on short words.
-/
def Elastic (A B : Alpha K S) (r : ℝ) : Prop :=
  ∀ c : ℝ,
    0 < c
      → ∀ ε : ℝ,
        0 < ε
          → ∃ D : Alpha K S,
            D.Finite ∧ D ⊆ A
              ∧ ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∀ x ∈ Words B n,
                  DualBound (Words D n) (c*N) (r*n + ε*N) x

/-- A rate on multiples gives a uniform estimate for every power fitting
in a budget N. Pay the remainder and short words from the same exact ticket. -/
private lemma power_budget (hc : Complete A) (hm : 0 < m) (hr : 0 ≤ r)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
        ∀ᶠ n in atTop, DualBound (Words D (m*(J*n))) (c * (m*(J*n) : ℕ))
          ((r+ε) * (m*(J*n) : ℕ)) (x^(J*n)))
    (c : ℝ) (hc' : 0 < c) (ε : ℝ) (he : 0 < ε) :
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧ ∀ᶠ N : ℕ in atTop, ∀ k, m*k ≤ N →
      DualBound (Words D (m*k)) (c*N) (r*(m*k : ℕ) + ε*N) (x^k) := by
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,v⟩ := u.powers
  obtain ⟨a,ha,la⟩ := x.exists_light
  obtain ⟨M,hM⟩ := exists_nat_gt (p/(ε/2))
  rw [div_lt_iff₀ (half_pos he),mul_comm _ (ε/2)] at hM
  have hpos : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; linarith)
  obtain ⟨J,hJ,D,fd,sd,t⟩ := h ((c+a)*M) (by positivity) (ε/2) (half_pos he)
  obtain ⟨b,_,lb⟩ := words_light fd
  obtain ⟨n₀,t'⟩ := eventually_atTop.1 t
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (M*J),eventually_ge_atTop (M*(J*n₀))] with N hN h₀
  intro k hk
  obtain ⟨n,i,rfl,hi⟩ : ∃ n i, k = J*n+i ∧ i < J :=
    ⟨k/J,k%J,(Nat.div_add_mod _ _).symm,Nat.mod_lt _ hJ⟩
  have paid (l : ℕ) (hl : M*l ≤ N) : p*l ≤ ε/2*N := by
    calc
      _ ≤ ε/2 * M * l := mul_le_mul_of_nonneg_right hM.le (by positivity)
      _ = ε/2 * (M*l : ℕ) := by rw [Nat.cast_mul,mul_assoc]
      _ ≤ _ := by gcongr
  -- The remainder costs at most half the slack. If the block is short,
  -- the other half buys it outright. Otherwise its rate applies.
  have rem := paid i ((Nat.mul_le_mul_left _ hi.le).trans hN)
  rcases le_total (M*(J*n)) N with small|big
  · refine (v _ _).mono (words_mono Set.subset_union_right) le_rfl ?_
    rw [Nat.cast_add,mul_add]
    linarith only [paid _ small,rem,mul_nonneg hr (Nat.cast_nonneg (α := ℝ) (m*(J*n+i)))]
  have hn := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left (h₀.trans big) hpos) hJ
  have prec : c*N + a*i ≤ (c+a)*M * (m*(J*n) : ℕ) := by
    have hiN : i ≤ N := (Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ hm).trans hk)
    have ub := big.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hm))
    rw [mul_assoc,← Nat.cast_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ub) hc'.le)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hiN.trans ub)) ha)
  rw [pow_add]
  refine (((t' n hn).mono Set.Subset.rfl prec le_rfl).mul (v i _)
    (la.pow i) (lb _)).mono ?_ le_rfl ?_
  · rw [Nat.mul_add]
    rintro _ ⟨_,g,_,z,rfl⟩
    exact word_mul (words_mono Set.subset_union_left g) (words_mono Set.subset_union_right z)
  · have le := Nat.mul_le_mul_left m (Nat.le_add_right (J*n) i)
    rw [add_mul]
    linarith only [rem,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) hr,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le.trans hk)) (half_pos he).le]

lemma elastic_of (hc : Complete A) (hr : 0 ≤ r)
    (hf : B.Finite) (h : ∀ m x, (m,x) ∈ B → 0 < m → Rate A m x r) :
    Elastic A B r := by
  induction B,hf using Set.Finite.induction_on with
  | empty =>
    intro c _ ε he
    refine ⟨∅,Set.finite_empty,Set.empty_subset _,Eventually.of_forall ?_⟩
    rintro N n _ x ⟨I,_,l,w,_,hw,rfl,rfl⟩
    have : IsEmpty I := ⟨hw⟩
    simp only [Finset.univ_eq_empty,Finset.sum_empty,Finset.prod_empty,
      Nat.cast_zero,mul_zero,zero_add]
    exact (DualBound.refl word_one _).mono Set.Subset.rfl le_rfl (by positivity)
  | @insert p B _ hf ih =>
    obtain ⟨m,x⟩ := p
    specialize ih (fun m y hy => h m y (Set.mem_insert_of_mem _ hy))
    intro c hpos ε he
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · obtain ⟨D,f,s,t⟩ := ih c hpos ε he
      refine ⟨D,f,s,t.mono fun N u n hn y hy => u n hn y ?_⟩
      refine word_induction hy word_one ?_ (fun _ _ _ _ => word_mul)
      rintro k z hk (e|hz)
      · exact (hk.ne' (Prod.mk.inj e).1).elim
      · exact word_single hz hk
    obtain ⟨a,ha,light⟩ := words_light hf
    have rate := h m x (Set.mem_insert _ _) hm
    obtain ⟨D,fd,sd,t⟩ := power_budget (x := x) hc hm hr
      (fun c hc ε he => ⟨1,one_pos,by simpa only [one_mul] using rate c hc ε he⟩)
      (c+a) (by positivity) (ε/2) (half_pos he)
    obtain ⟨b,hb,l⟩ := words_light fd
    obtain ⟨E,fe,se,u⟩ := ih (c+b) (by positivity) (ε/2) (half_pos he)
    refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
    filter_upwards [t,u] with N t u
    intro n hn y hy
    obtain ⟨i,j,rfl,z,hz,rfl⟩ := word_insert hy
    have hi : m*i ≤ N := by omega
    have hj : j ≤ N := by omega
    specialize t i hi
    specialize u j hj z hz
    rw [add_mul] at t u
    refine (t.mul u ((light _ _ hz).mono (by gcongr))
      (fun _ h => (l _ _ h).mono (by gcongr))).mono ?_ le_rfl ?_
    · rintro _ ⟨_,p,_,q,rfl⟩
      exact word_mul (words_mono Set.subset_union_left p) (words_mono Set.subset_union_right q)
    · rw [Nat.cast_add]
      apply le_of_eq; ring

lemma rate_multiples (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
        ∀ᶠ n in atTop,
          DualBound (Words D (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  intro c hpos ε he
  obtain ⟨D,fd,sd,t⟩ := power_budget (x := x) hc hm (le_refl 0)
    (by simpa only [zero_add] using h) c hpos ε he
  obtain ⟨N,u⟩ := eventually_atTop.mp t
  refine ⟨D,fd,sd,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [zero_add,zero_mul] using u (m*n) (hn.trans (Nat.le_mul_of_pos_left _ hm)) n le_rfl

lemma rate_splice (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ B : Alpha K S, B.Finite ∧
        (∀ n y, (n,y) ∈ B → 0 < n → Rate A n y ε) ∧
        ∀ᶠ n in atTop,
          DualBound (Words B (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c hpos ε he
  obtain ⟨J,hJ,B,fb,g,t⟩ := h c hpos (ε/3) (by positivity)
  obtain ⟨D,fd,sd,u⟩ := elastic_of hc (by positivity : 0 ≤ ε/3) fb g
    c hpos (ε/3) (by positivity)
  obtain ⟨N,u'⟩ := eventually_atTop.mp u
  refine ⟨J,hJ,D,fd,sd,?_⟩
  filter_upwards [t,eventually_ge_atTop N] with n tn hn
  have hl : N ≤ m*(J*n) :=
    (hn.trans (Nat.le_mul_of_pos_left _ hJ)).trans (Nat.le_mul_of_pos_left _ hm)
  exact (tn.trans (u' _ hl _ le_rfl)).mono Set.Subset.rfl le_rfl (by apply le_of_eq; ring)

lemma Rate.mono {s : ℝ} (h : Rate A m x r) (f : A ⊆ B) (g : r ≤ s) :
    Rate B m x s := by
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨D,fd,sd.trans f,t.mono fun _ tn => tn.mono Set.Subset.rfl le_rfl (by gcongr)⟩

lemma Single.rate (h : Single A m x (r*m)) : Rate A m x r := by
  intro c _ ε he
  obtain ⟨D,fd,sd,t⟩ := h.powers
  refine ⟨D,fd,sd,Eventually.of_forall fun n =>
    (t _ _).mono Set.Subset.rfl le_rfl ?_⟩
  rw [mul_assoc,Nat.cast_mul]
  gcongr
  linarith

lemma rate_zero (A : Alpha K S) (m : ℕ) : Rate A m 0 0 :=
  (Single.zero _ _ _).rate

lemma rate_of_exact (hc : Complete A) (hm : 0 < m)
    (h : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 0 < J ∧
      Single A (m*J) (x^J) (ε * (m*J : ℕ))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c _ ε he
  obtain ⟨J,hJ,g⟩ := h ε he
  obtain ⟨D,fd,sd,t⟩ := g.powers
  refine ⟨J,hJ,D,fd,sd,Eventually.of_forall fun n => ?_⟩
  rw [← Nat.mul_assoc, pow_mul]
  exact (t _ _).mono Set.Subset.rfl le_rfl (by rw [mul_assoc, ← Nat.cast_mul])

lemma Rate.substitute (h : Rate B m x 0) (hc : Complete A) (hm : 0 < m)
    (g : ∀ n y, (n,y) ∈ B → 0 < n → Rate A n y 0) :
    Rate A m x 0 := by
  apply rate_splice hc hm
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨1,one_pos,D,fd,
    fun n y hy hn => (g n y (sd hy) hn).mono Set.Subset.rfl he.le,
    by simpa only [one_mul,zero_add] using t⟩

variable {U V W : Set (Obj K S)}

lemma buy_iff : AsymptoticSpan x V ↔ Rate (Packets V) 1 x 0 := by
  constructor
  · intro h c _ ε he
    simpa only [one_mul,zero_add] using h c ε he
  · intro h c ε he
    obtain ⟨D,fd,sd,t⟩ := h (max 1 c) (lt_of_lt_of_le one_pos (le_max_left ..)) ε he
    simp only [one_mul,zero_add] at t
    refine ⟨D,fd,sd,t.mono fun _ tn => tn.mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) le_rfl⟩

lemma AsymptoticSpan.zero (V : Set (Obj K S)) : AsymptoticSpan 0 V := buy_iff.mpr (rate_zero _ _)

lemma AsymptoticSpan.mono (h : AsymptoticSpan x U) (g : U ⊆ V) : AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).mono (Packets.mono g) le_rfl)

lemma AsymptoticSpan.res (h : ∃ y ∈ V, y.Res x) : AsymptoticSpan x V := by
  rw [buy_iff]
  apply Single.rate
  rw [zero_mul]
  apply Single.atom _ one_pos
  exact show ∃ y ∈ V ^ 1, y.Res x by simpa

/-- Scale lengths in an alphabet. -/
def pad (k : ℕ) (A : Alpha K S) : Alpha K S := (fun p => (k * p.1, p.2)) '' A

lemma words_pad {k : ℕ} (hk : 0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  rintro x ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  exact ⟨I,inferInstance,fun i => k*l i,w,fun i => Nat.mul_pos hk (hl i),
    fun i => ⟨_,hw i,rfl⟩,(Finset.mul_sum ..).symm,rfl⟩

/-- Count each use of the supply as a block of length `m`. Pad the finite
alphabet obtained at precision coefficient `c * m` and slack `ε * m`. -/
private lemma AsymptoticSpan.blocks (h : AsymptoticSpan x U) (hm : 0 < m) :
    Rate (pad m (Packets U)) m x 0 := by
  intro c _ ε he
  obtain ⟨D, fd, sub, t⟩ := h (c * m) (ε * m) (by positivity)
  refine ⟨pad m D, fd.image _, Set.image_mono sub, ?_⟩
  filter_upwards [t] with n hn
  rw [zero_add, Nat.cast_mul, ← mul_assoc, ← mul_assoc ε]
  exact hn.mono (words_pad hm) le_rfl le_rfl

lemma AsymptoticSpan.padded (h : AsymptoticSpan x (V ^ m)) (hm : 0 < m) :
    Rate (Packets V) m x 0 := by
  refine (h.blocks hm).mono ?_ le_rfl
  rintro _ ⟨⟨n, y⟩, ⟨z, hz, r⟩, rfl⟩
  refine ⟨z, ?_, r⟩
  change z ∈ V ^ (m * n)
  rw [pow_mul]
  exact hz

lemma AsymptoticSpan.substitute (h : AsymptoticSpan x U) (hl : Live V)
    (g : ∀ m y, (m,y) ∈ Packets U → 0 < m → AsymptoticSpan y (V ^ m)) :
    AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).substitute hl.complete one_pos
    fun _ _ hy hm => (g _ _ hy hm).padded hm)

lemma splice (x : Obj K S) (V : Set (Obj K S)) (hl : Live V)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  apply rate_splice hl.complete one_pos
  intro c hc ε he
  obtain ⟨J,hJ,D,f,g,t⟩ := h c hc ε he
  exact ⟨J,hJ,D,f,fun _ _ hy hm =>
    ((g _ _ hy hm).padded hm).mono Set.Subset.rfl he.le, by simpa only [one_mul]⟩

/-! ### Transactions -/

lemma Live.mono (h : Live U) (g : U ⊆ V) : Live V :=
  let ⟨_,a,b⟩ := h; ⟨_,g a,b⟩

lemma Live.singleton (h : x ≠ 0) : Live ({x} : Set (Obj K S)) := ⟨_,rfl,h⟩

lemma Live.mul (h : Live U) (g : Live V) : Live (U*V) :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := g; ⟨_,Set.mul_mem_mul a c,mul_ne_zero b d⟩

lemma Live.pow (h : Live U) (n : ℕ) : Live (U^n) :=
  let ⟨_,a,b⟩ := h; ⟨_,Set.pow_mem_pow a,pow_ne_zero n b⟩

def Dominated (U V : Set (Obj K S)) : Prop := ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x

lemma Dominated.map (h : Dominated U V) (f : S → S') :
    Dominated (Obj.map f '' U) (Obj.map f '' V) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,⟨_,hy,rfl⟩,g.map _⟩

lemma Dominated.of_sub (h : U ⊆ V) : Dominated U V :=
  fun _ a => ⟨_,h a,.refl _⟩

lemma Dominated.pow (h : Dominated U V) (n : ℕ) : Dominated (U^n) (V^n) := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp hx
  choose g hg res using fun i => h (hf i)
  exact ⟨_, Set.mem_pow_iff_prod.mpr ⟨g, hg, rfl⟩, Obj.Res.prod (fun i _ => res i)⟩

lemma Dominated.tx (h : Dominated U V) : AsymptoticOrder U V := by
  intro _ _ _ f m x hx s z g
  obtain ⟨y,hy,r⟩ := (h.map f).pow m hx
  exact AsymptoticSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _) hy,
    ((Obj.Res.refl _).mul r).trans g⟩

lemma AsymptoticOrder.of_sub (h : U ⊆ V) : AsymptoticOrder U V := (Dominated.of_sub h).tx

lemma AsymptoticOrder.smaller {U' : Set (Obj K S)} (h : AsymptoticOrder U V) (g : U' ⊆ U) : AsymptoticOrder U' V :=
  fun _ _ _ f n x hx => h _ f n x (Set.pow_subset_pow_left (Set.image_mono g) hx)

lemma AsymptoticOrder.pow (h : AsymptoticOrder U V) (n : ℕ) : AsymptoticOrder (U^n) (V^n) := by
  intro _ _ _ f m
  rw [Set.image_pow,Set.image_pow,← pow_mul,← pow_mul]
  exact h _ f _

lemma AsymptoticOrder.run (h : AsymptoticOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U)
    {s z : Obj K S} (g : (s*x).Res z) : AsymptoticSpan z ({s} * V) := by
  specialize h S id 1 x
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  rw [e, Set.image_id, pow_one] at h
  simpa using h hx _ _ g

lemma AsymptoticOrder.trans (h : AsymptoticOrder U V) (g : AsymptoticOrder V W) (l : Live W) : AsymptoticOrder U W := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  refine (h _ f m _ hx _ _ r).substitute
    ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul ((l.map f).pow m)) ?_
  rintro n y ⟨u,hu,q⟩ _
  change u ∈ ({s} * _) ^ n at hu
  rw [mul_pow, Set.singleton_pow] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  exact (((g.map f).pow m).pow n).run ht q

lemma AsymptoticOrder.mul_left (h : AsymptoticOrder U V) (W : Set (Obj K S)) : AsymptoticOrder (W*U) (W*V) := by
  intro T _ _ f m
  rw [Set.image_mul,Set.image_mul,mul_pow,mul_pow]
  rintro _ ⟨x,hx,y,hy,rfl⟩ s z r
  rw [← mul_assoc] at r
  refine (h _ f m _ hy _ _ r).mono ?_
  rw [← mul_assoc]
  exact Set.mul_subset_mul
    (Set.singleton_subset_iff.mpr (Set.mul_mem_mul (Set.mem_singleton _) hx)) Set.Subset.rfl

lemma AsymptoticOrder.mul_right (h : AsymptoticOrder U V) (W : Set (Obj K S)) : AsymptoticOrder (U*W) (V*W) := by
  rw [mul_comm U,mul_comm V]; exact h.mul_left W

lemma AsymptoticOrder.mul {Z : Set (Obj K S)} (h : AsymptoticOrder U V) (g : AsymptoticOrder W Z) (l : Live (V*Z)) :
    AsymptoticOrder (U*W) (V*Z) :=
  (h.mul_right W).trans (g.mul_left V) l

lemma mem_union_pow (h : x ∈ (U ∪ V)^m) :
    ∃ i j, i+j=m ∧ x ∈ U^i * V^j := by
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp h
  -- Assign every factor in U to the first product, including factors in both sets.
  let p (i : Fin m) := f i ∈ U
  have count := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  rw [Finset.card_univ, Fintype.card_fin] at count
  refine ⟨_, _, count, _, ?_, _, ?_, Finset.prod_filter_mul_prod_filter_not _ p f⟩
  · rw [← Finset.prod_const]
    exact Set.finsetProd_mem_finsetProd _ _ _ fun _ hi => (Finset.mem_filter.mp hi).2
  · rw [← Finset.prod_const]
    exact Set.finsetProd_mem_finsetProd _ _ _ fun i hi =>
      Or.resolve_left (hf i) (Finset.mem_filter.mp hi).2

lemma AsymptoticOrder.union (h : AsymptoticOrder U W) (g : AsymptoticOrder V W) (l : Live W) : AsymptoticOrder (U ∪ V) W := by
  intro T _ _ f m x hx s z r
  rw [Set.image_union] at hx
  obtain ⟨i,j,rfl,H⟩ := mem_union_pow hx
  rw [pow_add]
  exact (((h.map f).pow i).mul ((g.map f).pow j)
    (((l.map f).pow i).mul ((l.map f).pow j))).run H r

/-! ### Exact sum-of-restrictions tickets -/

/-- Express x as sum of restrictions, with controlled bit count. -/
def Supplied (x : Obj K S) (V : Set (Obj K S)) (p : ℝ) : Prop :=
  ∃ (r : Raw K S),
    r.obj = x
      ∧ ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J),
        bits J ≤ p
          ∧ ∃ t : J → r.X → K,
            (∀ i, r.val i = ∑ j, t j i) ∧ ∀ j, ∃ y ∈ V, y.Res (Raw.of r.lay (t j)).obj

/-- A raw tensor is a sum of restrictions of the unit, one per coordinate. -/
lemma Raw.pure_sum (r : Raw K S) [Fintype r.X] :
    ∃ u : r.X → r.X → K, r.val = ∑ i, u i ∧
      ∀ i, (1 : Obj K S).Res (Raw.of r.lay (u i)).obj := by
  refine ⟨_, pi_eq_sum_univ r.val, fun i => Obj.Res.pure one_ne_zero ?_⟩
  exact (r.lay.pure_const (r.val i)).mul
    (Layout.pure_eq (r.lay.local_const _ i) r.lay.local_id)

namespace Supplied

variable {p q : ℝ} {y : Obj K S}

lemma of_mem (h : x ∈ U) : Supplied x U 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨r,rfl,Unit,inferInstance,inferInstance,(bits_subsingleton _).le,
    fun _ => r.val,by simp,fun _ => ⟨_,h,.refl _⟩⟩

lemma mul (h : Supplied x U p) (g : Supplied y V q) : Supplied (x*y) (U*V) (p+q) := by
  obtain ⟨r,rfl,I,_,_,a,t,e,f⟩ := h
  obtain ⟨s,rfl,J,_,_,b,w,d,g⟩ := g
  refine ⟨r.prod s,rfl,I×J,inferInstance,inferInstance,?_,
    fun ij => tmul (t ij.1) (w ij.2),?_,?_⟩
  · rw [bits_prod]; exact add_le_add a b
  · rintro ⟨i,j⟩
    change r.val i * s.val j = _
    rw [e,d,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  · rintro ⟨i,j⟩
    obtain ⟨_,h,r⟩ := f i
    obtain ⟨_,k,s⟩ := g j
    exact ⟨_,Set.mul_mem_mul h k,r.mul s⟩

lemma pow (h : Supplied x U p) (m : ℕ) : Supplied (x^m) (U^m) (p*m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,mul_zero]
    exact of_mem rfl
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

lemma map (h : Supplied x U p) (f : S → S') : Supplied (Obj.map f x) (Obj.map f '' U) p :=
  let ⟨r,e,I,i,n,b,t,d,g⟩ := h
  ⟨r.map f,congrArg (Obj.map f) e,I,i,n,b,t,d,fun j =>
    let ⟨_,m,z⟩ := g j; ⟨_,⟨_,m,rfl⟩,z.map f⟩⟩

lemma res (h : Supplied x U p) (z : x.Res y) : Supplied y U p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [Obj.res_obj, Layout.res_iff] at z
  obtain ⟨a,ha,e⟩ := z
  refine ⟨s,rfl,I,inferInstance,inferInstance,b,
    fun j i => ∑ k, t j k * a (k,i),?_,?_⟩
  · intro i
    simp only [e,d,Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro j
    obtain ⟨_,h,z⟩ := g j
    exact ⟨_,h,z.trans (Obj.res_obj.mpr (Layout.res_kernel _ ha))⟩

lemma single (h : Supplied x (V^m) p) (hm : 0 < m) :
    Single (Packets V) m x p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  refine Single.mono
    (Single.of_sum r.lay r.val t (fun _ => 1) (by simpa using d)
      (fun j => Single.atom (A := Packets V) (g j) hm))
    Set.Subset.rfl ?_
  simpa using b

lemma overhead (x : Obj K S) : ∃ R : ℝ, 0 ≤ R ∧ Supplied x 1 R := by
  by_cases z : x = 0
  · subst x
    exact ⟨0,le_rfl,(of_mem (show (1 : Obj K S) ∈ (1 : Set _) from rfl)).res (.zero _)⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := let ⟨i,_⟩ := Raw.exists_ne z; ⟨i⟩
  obtain ⟨u, e, hu⟩ := r.pure_sum
  refine ⟨bits r.X, bits_nonneg _, r, rfl, r.X, inferInstance, inferInstance, le_rfl,
    u, ?_, fun i => ⟨1, rfl, hu i⟩⟩
  intro i
  exact (congrFun e i).trans (Finset.sum_apply ..)

end Supplied

lemma tx_of_exact {x : Obj K S} (l : Live V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ Supplied (x^n) (V^n) (ε*n)) :
    AsymptoticOrder {x} V := by
  intro T _ _ f m
  rw [Set.image_singleton,Set.singleton_pow]
  rintro _ rfl s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  rw [buy_iff]
  apply rate_of_exact ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)).complete one_pos
  intro ε he
  obtain ⟨n,hn,a⟩ := h (ε/(m+1)) (by positivity)
  have b := (a.map f).pow m
  rw [Set.image_pow,map_pow,pow_right_comm _ n m,pow_right_comm _ n m] at b
  have c := (Supplied.of_mem (Set.pow_mem_pow (n := n)
    (show s ∈ ({s} : Set _) from rfl))).mul b
  rw [← mul_pow, ← mul_pow,zero_add] at c
  refine ⟨n,hn,?_⟩
  rw [one_mul]
  refine ((c.res (r.pow n)).single hn).mono Set.Subset.rfl ?_
  rw [mul_right_comm]
  have : ε / (m+1) * m ≤ ε := by
    field_simp
    linarith
  gcongr

/-! ### Clearing a catalyst -/

/-- Purchase test with α overhead per slot for dropping a catalyst,
implemented by a bounded supply count. -/
lemma AsymptoticOrder.of_iterates {g : Obj K S} (l : Live V)
    (h : ∀ d : ℕ, 0 < d → ∃ j : ℕ, 0 < j ∧
      AsymptoticOrder (U ^ (d*j)) (V ^ (d*j) * ({g} : Set (Obj K S))^j)) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  let W : Set (Obj K T) := {s} * (Obj.map f '' V)^m
  let g' := Obj.map f g
  have lw : Live W := (Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)
  obtain ⟨R,_,hr⟩ := Supplied.overhead g'
  change AsymptoticSpan z W
  rw [buy_iff]
  apply rate_splice lw.complete one_pos
  intro c hc ε he
  obtain ⟨d,hd,bd⟩ : ∃ d : ℕ, 0 < d ∧ R*m ≤ ε*d := by
    obtain ⟨d,g⟩ := exists_nat_gt (max 0 (R*m/ε))
    rw [max_lt_iff,div_lt_iff₀ he,mul_comm _ ε] at g
    exact ⟨d,by exact_mod_cast g.1,g.2.le⟩
  obtain ⟨j,hj,t⟩ := h d hd
  let k := d*j
  have hk : 0 < k := Nat.mul_pos hd hj
  have a : AsymptoticSpan (z^k) (W^k * ({g'} : Set _)^(j*m)) := by
    specialize t T f m
    rw [Set.image_pow,Set.image_mul,Set.image_pow,Set.image_pow,Set.image_singleton,
      mul_pow,pow_right_comm _ _ m,pow_right_comm (Obj.map f '' V) _ m] at t
    unfold W g'
    rw [mul_pow,Set.singleton_pow,pow_mul _ j, mul_assoc]
    exact t _ (Set.pow_mem_pow hx) _ _ (by rw [← mul_pow]; exact r.pow _)
  -- A packet from i blocks uses i copies of the same catalyst supply.
  obtain ⟨D, fd, sub, tests⟩ := a.blocks hk c hc ε he
  refine ⟨k, hk, D, fd, ?_, ?_⟩
  · intro n y hy hn
    obtain ⟨⟨i, v⟩, ⟨u, hu, ru⟩, e⟩ := sub hy
    change (k * i, v) = (n, y) at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    change u ∈ (_ * _) ^ i at hu
    rw [mul_pow, ← pow_mul, ← pow_mul, Set.singleton_pow] at hu
    obtain ⟨x, hx, _, rfl, rfl⟩ := hu
    have b := ((Supplied.of_mem hx).mul (hr.pow (j*m*i))).res ru
    rw [one_pow, mul_one, zero_add] at b
    refine Single.rate ((b.single hn).mono Set.Subset.rfl ?_)
    unfold k
    push_cast
    calc
      _ = (R*m) * j * i := by ring
      _ ≤ (ε*d) * j * i := by gcongr
      _ = _ := by ring
  · simpa only [one_mul, zero_add, pow_mul z k] using tests

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
