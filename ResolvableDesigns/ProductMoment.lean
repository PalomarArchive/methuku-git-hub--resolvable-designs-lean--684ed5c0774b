module

public import ResolvableDesigns.BoundedChanges
import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Function
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] {d : ι → Draw α}
  {i : ι} {s : Finset ι} {x y : ι → α} {F : (ι → α) → ℝ} {b t u : ℝ}

theorem drift_exp (p : Draw α) (f : α → ℝ) (small : |t| * b ≤ 1)
    (v : ∀ x, |f x - mean p f| ≤ b) :
    mean p (fun x => exp (t*f x)) ≤ exp (t*mean p f + (t*b)^2) := by
  let c := mean p f
  have l (x : α) : exp (t*f x) ≤ (t*(f x - c) + (1 + (t*b)^2)) * exp (t*c) := by
    have h : |t*(f x - c)| ≤ |t| * b := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (v x) (abs_nonneg _)
    have g := (abs_le.mp (abs_exp_sub_one_sub_id_le (h.trans small))).2
    have z : (t*(f x - c))^2 ≤ (t*b)^2 := by
      have e := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs,mul_pow |t|,sq_abs,← mul_pow] at e
    rw [show t*f x = t*(f x-c)+t*c by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [g,z]) (exp_pos _).le
  apply (mean_mono p l).trans
  rw [mean_mul,exp_add,mul_comm (exp _)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  refine le_trans ?_ (add_one_le_exp _)
  simp only [mean,mul_add,sum_add_distrib,← sum_mul,Draw.mass,one_mul]
  simp_rw [mul_left_comm (p.w _) t,← mul_sum,mul_sub,sum_sub_distrib,← sum_mul,p.mass,one_mul]
  unfold c mean
  linarith

theorem product_moment (d : ι → Draw α) (use : On s F) (lip : Change F b)
    (small : |t| * b ≤ 1) :
    mean (product d) (fun x => exp (t*F x)) ≤
      exp (t*mean (product d) F + s.card*(t*b)^2) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    have e : F = fun _ => mean (product d) F := by
      funext x
      exact (mean_const (product d) (F x)).symm.trans
        (congrArg (mean (product d)) (funext fun y => use x y (by simp)))
    rw [card_empty,Nat.cast_zero,zero_mul,add_zero]
    exact (congrArg (mean (product d)) (show (fun x => exp (t*F x)) = fun _ =>
      exp (t*mean (product d) F) from funext fun x => congrArg (fun y => exp (t*y))
        (congrFun e x))).trans (mean_const _ _) |>.le
  | @insert i s h ih =>
    have u := ih (use.smoothed d) (lip.smoothed d i)
    rw [mean_smooth] at u
    have w (x : ι → α) :
        smooth d i (fun y => exp (t*F y)) x ≤ exp (t*smooth d i F x) * exp ((t*b)^2) := by
      rw [← exp_add]
      exact drift_exp (d i) (fun z => F (update x i z)) small (lip.bound i d x)
    rw [← mean_smooth d i (fun x => exp (t*F x))]
    refine (mean_mono (product d) w).trans ?_
    rw [mean_mul]
    apply (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans_eq
    rw [← exp_add,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]

end
end Designs.Resolvable.Sampling
