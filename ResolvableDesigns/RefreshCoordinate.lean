module

public import ResolvableDesigns.IndependentDraw

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Function
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] {d : ι → Draw α}
  {i : ι} {s : Finset ι} {x y : ι → α} {F : (ι → α) → ℝ} {b t u : ℝ}

def smooth (d : ι → Draw α) (i : ι) (F : (ι → α) → ℝ) (x : ι → α) :=
  mean (d i) (fun z => F (update x i z))

abbrev Samples (d : ι → Draw α) := ∀ i, (d i).Ω

def flipAt (d : ι → Draw α) (i : ι) :
    Samples d × (d i).Ω ≃ Samples d × (d i).Ω where
  toFun z := (update z.1 i z.2,z.1 i)
  invFun z := (update z.1 i z.2,z.1 i)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

theorem mass_flip (d : ι → Draw α) (i : ι) (x : Samples d) (b : (d i).Ω) :
    (product d).w x * (d i).w b = (product d).w (update x i b) * (d i).w (x i) := by
  change (∏ j, (d j).w (x j)) * _ = (∏ j, (d j).w (update x i b j)) * _
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j =>
    (d j).w (update x i b j)) (mem_univ i),update_self,mul_right_comm]
  congr 2
  exact prod_congr rfl fun j m => by rw [update_of_ne (ne_of_mem_erase m)]

theorem value_flip (d : ι → Draw α) (i : ι) (x : Samples d) (b : (d i).Ω) :
    (product d).value (update x i b) = update ((product d).value x) i ((d i).value b) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [product]
  · simp [product,h]

theorem mean_smooth (d : ι → Draw α) (i : ι) (F : (ι → α) → ℝ) :
    mean (product d) (smooth d i F) = mean (product d) F := by
  let p := product d
  let g (z : Samples d × (d i).Ω) := p.w z.1 * (d i).w z.2 * F (p.value z.1)
  have eq := Equiv.sum_comp (flipAt d i) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · unfold mean
    apply sum_congr rfl
    intro x _
    change Samples d at x
    rw [smooth,mean,mul_sum]
    apply sum_congr rfl
    intro b _
    change _ = (product d).w (update x i b) * (d i).w (x i) *
      F ((product d).value (update x i b))
    rw [value_flip d i x b,← mass_flip d i x b,mul_assoc]
  · simp only [g,← sum_mul,← mul_sum,Draw.mass,mul_one]
    rfl

end
end Designs.Resolvable.Sampling
