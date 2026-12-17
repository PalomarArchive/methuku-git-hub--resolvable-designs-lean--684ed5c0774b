module

public import ResolvableDesigns.VisitTail
public import ResolvableDesigns.ReserveLaw

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling
variable {n k t j : ℕ} {p u ε ν : ℝ} {d : Draw (Family n k)}

theorem large_degree (hj : j ≤ k) (s : d.Spread p) (hp : 0 ≤ p)
    (g : 4*p*n^(k-j) ≤ u) (X : Face n j) :
    d.prob (fun G => u < (degree G X.val:ℝ)) ≤ exp (-(u/4)) := by
  have v : ((completions k X.val).card : ℝ) ≤ (n:ℝ)^(k-j) := by
    have e := completions_le (k := k) X.val (X.property.le.trans hj)
    rw [X.property] at e
    exact_mod_cast e
  have a := large_hits s hp (completions k X.val)
    ((mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ 4*p)).trans g)
  have e (G : Family n k) : completions k X.val ∩ G = G.filter (fun T => X.val ⊆ T.val) := by
    ext T
    simp [completions,and_comm]
  simp_rw [e] at a
  exact a

theorem all_degrees (hj : j ≤ k) (s : d.Spread p) (hp : 0 ≤ p)
    (g : 4*p*n^(k-j) ≤ u) (size : 4*(n:ℝ)^j ≤ exp (u/4)) :
    1/2 ≤ d.prob (fun G => (delta j G:ℝ) ≤ u) := by
  refine simult d (univ : Family n j) _ (fun X G => u < (degree G X.val:ℝ))
    ?_ ?_ ?_ (u := u/4)
  · intro G h
    by_contra ne
    have ok (X : Face n j) : (degree G X.val:ℝ) ≤ u :=
      le_of_not_gt fun z => ne ⟨X,mem_univ _,z⟩
    have low : 0 ≤ u := le_trans (by positivity) g
    have e : delta j G ≤ ⌊u⌋₊ := Finset.sup_le fun X _ => Nat.le_floor (ok X)
    exact h ((Nat.cast_le.mpr e).trans (Nat.floor_le low))
  · exact fun X _ => (large_degree hj s hp g X).trans (le_mul_of_one_le_left
      (exp_pos _).le one_le_two)
  · rw [card_univ,face_count,N]
    exact (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.choose_le_pow n j : ((n.choose j):ℝ) ≤ (n:ℝ)^j)
      (by norm_num : (0:ℝ) ≤ 4)).trans size

def bounded (t : ℕ) (ν : ℝ) (goal : Family n k → Prop) (G : Family n k) :=
  (delta (t-1) G:ℝ) ≤ ν*n ∧ goal G

theorem retain_degrees (ht : 1 ≤ t) (hk : t ≤ k) (hn : 0 < n)
    (he : 0 ≤ ε) (hv : 4*ε ≤ ν)
    (s : d.Spread (ε / (n:ℝ)^(k-t))) (size : 4*(n:ℝ)^(t-1) ≤ exp (ν/4*n))
    (goal : Family n k → Prop) (ok : ∀ i, goal (d.value i)) :
    ∃ e : Draw (Family n k), e.Spread (2*(ε / (n:ℝ)^(k-t))) ∧
      ∀ i, (delta (t-1) (e.value i):ℝ) ≤ ν*n ∧ goal (e.value i) := by
  refine Nibble.retain d (bounded t ν goal) (by positivity) s ?_
  have g : 4*(ε/(n:ℝ)^(k-t))*(n:ℝ)^(k-(t-1)) ≤ ν*n := by
    rw [show k-(t-1) = k-t+1 by omega,pow_succ,← mul_assoc,mul_assoc (4:ℝ),
      div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right hv (by positivity)
  have q := all_degrees (by omega : t-1 ≤ k) s (by positivity) g
    (by rwa [div_mul_eq_mul_div] at size)
  refine q.trans ?_
  unfold Draw.prob
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (d.pos i).le)
  intro i h
  rw [mem_filter]
  exact ⟨mem_univ _,(mem_filter.mp h).2,ok i⟩

end
end Designs.Resolvable.Batches
