module

public import ResolvableDesigns.SpreadMoment

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {X : Type} [DecidableEq X] {d : Draw (Finset X)} {p t : ℝ} {B : Finset X}
variable {m : ℕ}

theorem spread_tail (h : d.Spread p) (hp : 0 ≤ p) (u : p * B.card ≤ (m:ℝ)/192) :
    d.prob (fun G => m < 48*(B ∩ G).card) ≤ exp (-(m:ℝ)/192) := by
  have low (a : ℕ) (v : m < 48*a) : exp ((m:ℝ)/96) ≤ (2:ℝ)^a := by
    have l : (1:ℝ)/2 ≤ log 2 := by
      have t := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at t
      linarith
    have z : (m:ℝ) < 48*a := by exact_mod_cast v
    rw [← le_log_iff_exp_le (by positivity),log_pow]
    linarith only [z,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg a : (0:ℝ) ≤ _)]
  have l : exp ((m:ℝ)/96)*d.prob (fun G => m < 48*(B ∩ G).card) ≤
      Omissions.mean d (fun G => (2:ℝ)^(B ∩ G).card) := by
    rw [Draw.prob,mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (d.pos i).le (by positivity)))
    intro i hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (low _ (mem_filter.mp hi).2) (d.pos i).le
  apply le_of_mul_le_mul_left _ (exp_pos ((m:ℝ)/96))
  rw [← exp_add]
  exact (l.trans (spread_moment h hp B)).trans (exp_le_exp.mpr (by linarith))

def passes {I : Type} (m : ℕ) (avoid : I → Finset X) (G : Finset X) :=
  ∀ i, 48*(avoid i ∩ G).card ≤ m

theorem all_pass {I : Type} [Fintype I] (h : d.Spread p) (hp : 0 ≤ p)
    (avoid : I → Finset X) (u : ∀ i, p*(avoid i).card ≤ (m:ℝ)/192)
    (v : 2*Fintype.card I ≤ exp ((m:ℝ)/192)) :
    1/2 ≤ d.prob (passes m avoid) := by
  let E := fun i (x : d.Ω) => m < 48*(avoid i ∩ d.value x).card
  have t := Batches.cover univ d.w (fun i _ => (d.pos i).le) univ
    (fun x => ¬passes m avoid (d.value x)) E (by
      intro x _ e
      obtain ⟨i,b⟩ := not_forall.mp e
      exact ⟨i,mem_univ _,lt_of_not_ge b⟩)
  have a := t.trans (sum_le_sum (s := univ) fun i _ => spread_tail h hp (u i))
  rw [sum_const,card_univ,nsmul_eq_mul,neg_div,exp_neg,← div_eq_mul_inv] at a
  have l : (Fintype.card I:ℝ)/exp ((m:ℝ)/192) ≤ 1/2 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith
  have z := sum_filter_add_sum_filter_not univ (fun x => passes m avoid (d.value x)) d.w
  rw [d.mass] at z
  unfold Draw.prob
  linarith only [a,l,z]

end
end Designs.Resolvable.Exchange
