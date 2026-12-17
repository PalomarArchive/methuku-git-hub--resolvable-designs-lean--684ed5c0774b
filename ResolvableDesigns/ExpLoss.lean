module

public import ResolvableDesigns.SingleMove
import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

open Real
variable {α : Type} {s t u x y d e a b : ℝ}

theorem one_exp (sgn : |s| = 1) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hu : x ≤ u) (small : t*u ≤ 1) :
    exp (-(s*t)*x) ≤ 1+ (-(s*t)+t^2*u)*x := by
  have e : |-(s*t)*x| = t*x := by
    rw [abs_mul,abs_neg,abs_mul,sgn,abs_of_nonneg ht,abs_of_nonneg hx,one_mul]
  have l := abs_exp_sub_one_sub_id_le (e.le.trans ((mul_le_mul_of_nonneg_left hu ht).trans small))
  have g : (-(s*t)*x)^2 ≤ t^2*u*x := by
    rw [← sq_abs,e,mul_pow,sq x,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) hx
  linarith [(abs_le.mp l).2]

/-- Nonnegative bounded losses need only an estimate of their mean.
The factor u pays for the second moment. -/
theorem mean_exp (p : Draw α) (L : p.Ω → ℝ) (sgn : |s| = 1) (ht : 0 ≤ t)
    (bnd : ∀ i, 0 ≤ L i ∧ L i ≤ u) (small : t*u ≤ 1) :
    ∑ i, p.w i * exp (-(s*t)*L i) ≤
      exp ((-(s*t)+t^2*u)*(∑ i, p.w i * L i)) := by
  refine le_trans ?_ (add_one_le_exp _)
  have g := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (one_exp sgn ht (bnd i).1 (bnd i).2 small) (p.pos i).le
  refine g.trans_eq ?_
  simp only [mul_add,mul_one,sum_add_distrib,p.mass]
  rw [add_comm,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def barrier (t s x a : ℝ) := exp (t*(s*x-a))

theorem barrier_step (p : Draw α) (L : p.Ω → ℝ) (sgn : |s| = 1) (ht : 0 ≤ t)
    (bnd : ∀ i, 0 ≤ L i ∧ L i ≤ u) (small : t*u ≤ 1)
    (slack : |d - ∑ i, p.w i * L i| + t*u*(∑ i, p.w i * L i) ≤ b-a) (x : ℝ) :
    ∑ i, p.w i * barrier t s (x+d-L i) b ≤ barrier t s x a := by
  let c := t*(s*(x+d)-b)
  have eq (i : p.Ω) : p.w i * barrier t s (x+d-L i) b =
      exp c * (p.w i * exp (-(s*t)*L i)) := by
    rw [mul_left_comm (exp c),← exp_add]
    unfold barrier c
    ring_nf
  rw [sum_congr rfl (fun i _ => eq i),← mul_sum]
  apply (mul_le_mul_of_nonneg_left (mean_exp p L sgn ht bnd small) (exp_pos c).le).trans
  rw [← exp_add,barrier,exp_le_exp]
  let z := ∑ i, p.w i * L i
  have e : s*(d-z) ≤ |d-z| := by
    exact (le_abs_self _).trans_eq (by rw [abs_mul,sgn,one_mul])
  have g : s*(d-z)+t*u*z ≤ b-a := (add_le_add_left e _).trans slack
  unfold c
  dsimp [z] at g
  linarith [mul_le_mul_of_nonneg_left g ht]

end
end Designs.Resolvable.Nibble
