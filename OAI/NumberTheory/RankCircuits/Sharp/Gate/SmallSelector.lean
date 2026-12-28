/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Recipe
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Scatter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Knife

open Real

variable {K : Type} [Field K] {G : Game K} [G.Live]
         {d : Knife} {x y : G.Signal} {p : ℝ}

/-- The smallest positive radius reaching strictly past the compactness cutoff. -/
private def n (d : Knife) (p : ℝ) := ⌊8192*(p+3)/d.eta⌋₊ + 1

private lemma count (hp : 32 ≤ p) (hd : exp (-p) ≤ d.eta) :
    2*(n d p:ℝ) ≤ exp (3*p) := by
  have h : 4*(8192*(p+3)/d.eta) ≤ exp (3*p) := by lcash [d.pos]
  have small : 4 ≤ exp (3*p) := by lcash
  have rounded := Nat.floor_le (show 0 ≤ 8192*(p+3)/d.eta by cash [d.pos])
  cash only [h, small, rounded] unfold [n]

private lemma card (hp : 32 ≤ p) (hd : exp (-p) ≤ d.eta) :
    (board (n d p)).card ≤ exp (3*p) := by
  rw [board,Int.card_Ico]
  cash [count hp hd,Int.toNat_of_nonneg (show 0 ≤ (n d p:ℤ)- -(n d p:ℤ) by omega)]

private lemma reach (hp : 32 ≤ p) (d : Knife) :
    d.g (-(n d p:ℤ)) < exp (-32*(p+3)) ∧ exp (32*(32*(p+3))) < d.g (n d p) := by
  have h := (div_lt_iff₀ d.pos).mp (Nat.lt_floor_add_one (8192*(p+3)/d.eta))
  constructor <;> apply exp_lt_exp.mpr <;> cash unfold [n]

private lemma makeRange (hp : 32 ≤ p) (hd : exp (-p) ≤ d.eta)
    (hx : Integer (32*(p+3)) x) (l : Line) :
    G.Get (32*(p+3)-1) (fun U =>
      ∃ f : ℤ → G.Signal, (∀ k, Integer (65*(32*(p+3))) (f k)) ∧
        ∀ w ∈ U, w.Slope l (exp (-32*(p+3))) x →
          d.Range (n d p) l (w.e x) (fun k => w.e (f k))) := by
  have hn : 0 < n d p := by unfold n; positivity
  have hg : 1 ≤ 32*(p+3) := by cash
  refine ((G.bin hg hx l d.g d.g_mono.monotone (-(n d p:ℤ)) (n d p) (by omega)
    (by lcash [count hp hd])).both (Game.Live.compact (G := G) hg hx (-l))
      (by cash) (by cash)).map ?_
  rintro U ⟨⟨f,sum,off,size,box⟩,up⟩
  refine ⟨f,size,fun w hw low =>
    ⟨fun _ => w.pos _,fun _ => w.root _,?_,?_,?_⟩⟩
  · exact box w hw _ _ (reach hp d).1 (by rw [neg_neg]; exact (reach hp d).2)
      low (up w hw)
  · exact fun k hk => by rw [off k hk,map_zero]
  · rw [← map_sum]; exact congrArg _ sum

/-- Selector, as a game task. -/
theorem small (hp : 32 ≤ p) (hd : exp (-p) ≤ d.eta)
    (hx : Integer p x) (hy : Integer p y) :
    G.Get p (fun U =>
      ∃ z : G.Signal, Integer (150000*p) z ∧
        ∀ w ∈ U, d.Cuts (w.e x) (w.e y) (w.e z)) := by
  have h2 : 1 ≤ p+3 := by cash
  refine (G.scatter h2 (hx.mono (by cash)) (Line.base spindle)).bind (by cash) ?_
  rintro Ux ⟨X,sx,wx,cx⟩
  refine (Game.Get.pair (fun u =>
    G.scatter h2 (hy.mono (by cash)) (north u).other)).bind (by cash) ?_
  intro Uy h
  choose Y sy wy cy using h
  refine (Game.Get.pair (fun u => Game.Get.pair (fun v =>
    makeRange hp hd (wx u) (line u v)))).bind (by cash) ?_
  intro Uf h
  choose f wf cf using h
  refine (Game.Get.pair (fun u => Game.Get.pair (fun v =>
    makeRange hp hd (wy u v) (-line u v)))).bind (by cash) ?_
  intro Ug h
  choose g wg cg using h
  have call (u v : Bool) (k : ℤ × ℤ) :=
    G.take_int (by cash) ((wf u v k.1).mul (wg u v k.2)) (line u v) (d.threshold k.1 k.2)
  let s := board (n d p) ×ˢ board (n d p)
  have hc : s.card ≤ exp (6*p) := by
    unfold s
    rw [Finset.card_product,Nat.cast_mul]
    lcash only [card hp hd]
  refine (Game.Get.pair (fun u => Game.Get.pair (fun v =>
    Game.Get.batchOn (s := s) (fun k _ => call u v k) (2*p) (by lcash only [hp,hc])))).use
      (by cash) ?_
  intro U h ug uf uy ux
  choose! z wz cz using h
  refine ⟨∑ u, ∑ v, ∑ k ∈ s, z u v k, ?_,?_⟩
  · exact (Integer.sum_bool (fun u => Integer.sum_bool (fun v =>
      Integer.sum (wz u v) (149999*p) (by lcash only [hp,hc])))).mono (by cash only [hp])
  intro w hw
  let w' : d.Prep (n d p) (w.e x) (w.e y) :=
    { X := fun u => w.e (X u)
      Y := fun u v => w.e (Y u v)
      F := fun u v k => w.e (f u v k)
      G := fun u v k => w.e (g u v k)
      xs := ⟨fun u => (cx w (ux hw) u).1, by rw [← map_sum,sx]⟩
      ys := fun u => ⟨fun v => (cy u w (uy hw) v).1, by rw [← map_sum,sy]⟩
      xb := fun u v => cf u v w (uf hw)
        ((cx w (ux hw) u).2.fork ((north u).fork_meet v))
      yb := fun u v => cg u v w (ug hw)
        ((cy u w (uy hw) v).2.fork ((north u).fork_away v)) }
  simp only [s,Finset.sum_product,map_sum]
  refine w'.cuts (w.pos x) (w.pos y) (fun u v k j => w.e (z u v (k,j))) ?_
  intro u v k hk j hj
  simpa only [Watch.Take,map_mul] using cz u v (k,j) (Finset.mem_product.mpr ⟨hk,hj⟩) w hw

end Knife
end OAI.NumberTheory.RankCircuits.Sharp
