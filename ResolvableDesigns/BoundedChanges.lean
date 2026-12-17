module

public import ResolvableDesigns.RefreshCoordinate

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Function
variable {ι α β : Type} [DecidableEq ι] {d : ι → Draw α}
  {i : ι} {s : Finset ι} {x y : ι → α} {F : (ι → α) → ℝ} {b t u : ℝ}

def On (s : Finset ι) (F : (ι → α) → ℝ) :=
  ∀ x y : ι → α, (∀ j ∈ s, x j = y j) → F x = F y

def Change (F : (ι → α) → ℝ) (b : ℝ) :=
  ∀ (i : ι) (x y : ι → α), (∀ j, j ≠ i → x j = y j) → F x ≤ F y + b

theorem On.smoothed (a : On (insert i s) F) (d : ι → Draw α) :
    On s (smooth d i F) := by
  intro x y eq
  unfold Sampling.smooth
  congr 1
  funext z
  apply a
  intro j v
  by_cases h : j = i
  · subst j
    simp
  · rw [update_of_ne h,update_of_ne h,eq j ((mem_insert.mp v).resolve_left h)]

theorem Change.smoothed (a : Change F b) (d : ι → Draw α) (i : ι) :
    Change (smooth d i F) b := by
  intro j x y eq
  unfold Sampling.smooth
  have e (z : α) : F (update x i z) ≤ F (update y i z) + b := by
    apply a j
    intro k ne
    by_cases h : k = i
    · subst k; simp
    · rw [update_of_ne h,update_of_ne h,eq k ne]
  refine (mean_mono (d i) e).trans_eq ?_
  simp only [mean,mul_add,sum_add_distrib,← sum_mul,Draw.mass,one_mul]

theorem mean_close (p : Draw α) (f : α → ℝ) (h : ∀ a b', f a ≤ f b' + b) (x : α) :
    |f x - mean p f| ≤ b := by
  have a : f x ≤ mean p f + b := by
    have r := mean_mono p (fun y => h x y)
    rw [mean_const] at r
    simpa only [mean,mul_add,sum_add_distrib,← sum_mul,Draw.mass,one_mul] using r
  have u : mean p f ≤ f x + b :=
    (mean_mono p (fun y => h y x)).trans_eq (mean_const p _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Change.bound (a : Change F b) (i : ι) (d : ι → Draw α) (x : ι → α) (z : α) :
    |F (update x i z) - smooth d i F x| ≤ b := by
  refine mean_close (d i) (fun w => F (update x i w)) ?_ z
  intro u v
  apply a i
  intro j ne
  rw [update_of_ne ne,update_of_ne ne]

end
end Designs.Resolvable.Sampling
