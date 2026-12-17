module

public import ResolvableDesigns.ProductMoment

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Function
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] {d : ι → Draw α}
  {i : ι} {s : Finset ι} {x y : ι → α} {F : (ι → α) → ℝ} {b t u : ℝ}

theorem mean_add (p : Draw α) (f g : α → ℝ) :
    mean p (fun x => f x + g x) = mean p f + mean p g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem prob_cover (p : Draw α) {I : Type} (A : Finset I)
    (P : α → Prop) [DecidablePred P] (Q : I → α → Prop) [∀ i, DecidablePred (Q i)]
    (a : ∀ x, P x → ∃ i ∈ A, Q i x) :
    p.prob P ≤ ∑ i ∈ A, p.prob (Q i) :=
  Batches.cover _ _ (fun i _ => (p.pos i).le) A (fun i => P (p.value i))
    (fun j i => Q j (p.value i)) (fun _ _ h => a _ h)

theorem centered (d : ι → Draw α) (a : On s F) (e : Change F b) (small : |t| * b ≤ 1)
    (u : ℝ) :
    mean (product d) (fun x => exp (t*(F x - mean (product d) F)-u)) ≤
      exp (s.card*(t*b)^2-u) := by
  let v := -(t*mean (product d) F)-u
  have eq (x : ι → α) :
      exp (t*(F x - mean (product d) F)-u) = exp (t*F x)*exp v := by
    rw [← exp_add]
    unfold v
    ring_nf
  simp_rw [eq]
  rw [mean_mul]
  apply (mul_le_mul_of_nonneg_right (product_moment d a e small) (exp_pos _).le).trans_eq
  rw [← exp_add]
  unfold v
  ring_nf

theorem tails (d : ι → Draw α) (a : On s F) (e : Change F b) (ht : 0 ≤ t)
    (small : t*b ≤ 1) (u : ℝ) :
    (product d).prob (fun x => u ≤ |F x - mean (product d) F|) ≤
      2 * exp (s.card*(t*b)^2-t*u) := by
  let M := mean (product d) F
  let p (z : ℝ) (x : ι → α) := exp (z*(F x-M) - t*u)
  have h (x : ι → α) : (if u ≤ |F x - M| then 1 else 0) ≤ p t x + p (-t) x := by
    unfold p
    split
    next l =>
      rcases le_abs.mp l with h|h
      · exact le_add_of_le_of_nonneg (one_le_exp (sub_nonneg.mpr
          (mul_le_mul_of_nonneg_left h ht))) (exp_pos _).le
      · refine le_add_of_nonneg_of_le (exp_pos _).le (one_le_exp ?_)
        linarith only [mul_le_mul_of_nonneg_left h ht]
    next => exact add_nonneg (exp_pos _).le (exp_pos _).le
  rw [← indicator_mean]
  refine (mean_mono _ h).trans ?_
  rw [mean_add,two_mul]
  have f := centered d a e (t := -t) (by rwa [abs_neg,abs_of_nonneg ht]) (t*u)
  rw [neg_mul t b,neg_sq] at f
  exact add_le_add (centered d a e (by rwa [abs_of_nonneg ht]) _) f

end
end Designs.Resolvable.Sampling
