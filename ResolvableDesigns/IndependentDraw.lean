module

public import ResolvableDesigns.DropMean
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Function
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] {d : ι → Draw α}
  {i : ι} {s : Finset ι} {x y : ι → α} {F : (ι → α) → ℝ} {b t u : ℝ}

def product (d : ι → Draw α) : Draw (ι → α) where
  Ω := ∀ i, (d i).Ω
  value x i := (d i).value (x i)
  w x := ∏ i, (d i).w (x i)
  pos x := prod_pos (fun i _ => (d i).pos _)
  mass := by
    rw [← Fintype.prod_sum (fun i => (d i).w)]
    simp [Draw.mass]

theorem product_mean (d : ι → Draw α) (f : ι → α → ℝ) :
    mean (product d) (fun x => ∏ i, f i (x i)) = ∏ i, mean (d i) (f i) := by
  simp only [mean]
  rw [Fintype.prod_sum (fun i a => (d i).w a * f i ((d i).value a))]
  exact sum_congr rfl fun x _ => (prod_mul_distrib (s := univ)
    (f := fun i => (d i).w (x i)) (g := fun i => f i ((d i).value (x i)))).symm

theorem indicator_mean (d : Draw α) (P : α → Prop) [DecidablePred P] :
    mean d (fun x => if P x then 1 else 0) = d.prob P := by
  simp only [mean,Draw.prob,sum_filter,mul_ite,mul_one,mul_zero]

theorem product_test (d : ι → Draw α) (s : Finset ι) (P : ι → α → Prop)
    [∀ i, DecidablePred (P i)] :
    (product d).prob (fun x => ∀ i ∈ s, P i (x i)) = ∏ i ∈ s, (d i).prob (P i) := by
  let f : ι → α → ℝ := fun i a => if i ∈ s then if P i a then 1 else 0 else 1
  have e (x : ι → α) :
      (∏ i, f i (x i)) = if ∀ i ∈ s, P i (x i) then 1 else 0 := by
    split
    next h =>
      refine prod_eq_one ?_
      intro i _
      by_cases v : i ∈ s
      · simp [f,v,h i v]
      · simp [f,v]
    next h =>
      push Not at h
      obtain ⟨i,m,a⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [f,m,a])
  have eq := product_mean d f
  simp_rw [e] at eq
  rw [indicator_mean] at eq
  refine eq.trans ?_
  rw [← prod_subset (subset_univ s) (f := fun i => mean (d i) (f i)) (by
    intro i _ m
    simp [f,m,mean,Draw.mass])]
  exact prod_congr rfl fun i m => by simpa only [f,ite_eq_left m] using indicator_mean (d i) (P i)

theorem mean_mono (p : Draw β) {f g : β → ℝ} (a : ∀ x, f x ≤ g x) :
    mean p f ≤ mean p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a _) (p.pos i).le

theorem mean_const (p : Draw β) (v : ℝ) : mean p (fun _ => v) = v :=
  by rw [mean,← sum_mul,p.mass,one_mul]

theorem mean_mul (p : Draw β) (f : β → ℝ) (v : ℝ) :
    mean p (fun x => f x * v) = mean p f * v := by
  simp only [mean,sum_mul,mul_assoc]

end
end Designs.Resolvable.Sampling
