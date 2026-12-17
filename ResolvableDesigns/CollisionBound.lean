module

public import ResolvableDesigns.DroppedTotal

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}
  {T R : Face n k} {i j : Fin q} {B : Family n k}
variable {η : ℝ}

theorem rate_ban (hk : 1 ≤ k) (hp : 0 < M) (b : (B.card:ℝ) ≤ η*(M:ℝ)^k) :
    B.card * rate k M ≤ η * factor k * M := by
  have p : (0:ℝ) < M := Nat.cast_pos.mpr hp
  refine (mul_le_mul_of_nonneg_right b (rate_pos k hp).le).trans_eq ?_
  have u : (M:ℝ)^k = (M:ℝ)^(k-1)*M := by rw [← pow_succ,Nat.sub_add_cancel hk]
  rw [u,rate]
  field_simp

theorem Ready.collisions_bound (h : Ready k V.card S) (hk : 2 ≤ k)
    (s : ∀ i, S i ⊆ V) (b : (B.card:ℝ) ≤ η*(V.card:ℝ)^k) :
    mean h.sample (fun c => (copies (dropped V B c):ℝ)) ≤
      q*(η * factor k * V.card + q*(k:ℝ)^2*factor k^2) := by
  have g := h.drop_total s B
  rw [rate_collision hk h.pos] at g
  exact g.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (rate_ban h.order h.pos b) _) (Nat.cast_nonneg _))

theorem mean_le {X : Type} (d : Draw X) {f g : X → ℝ} {a b : ℝ}
    (h : ∀ u, f (d.value u) ≤ a + b*g (d.value u)) :
    mean d f ≤ a + b * mean d g := by
  have e := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (d.pos i).le
  simp only [mul_add, mul_left_comm (d.w _) b,sum_add_distrib,← sum_mul,← mul_sum,d.mass,
    one_mul] at e
  exact e

theorem markov {X : Type} (d : Draw X) (f : X → ℝ) (h : ∀ u, 0 ≤ f (d.value u))
    {a : ℝ} (ha : 0 < a) (u : 4 * mean d f ≤ a) :
    d.prob (fun y => a < f y) ≤ 1/4 := by
  have t : a * d.prob (fun y => a < f y) ≤ mean d f := by
    rw [Draw.prob,mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (d.pos i).le (h i)))
    intro i m
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp m).2.le (d.pos i).le
  apply le_of_mul_le_mul_left _ ha
  linarith only [u,t]

end
end Designs.Resolvable.Omissions
