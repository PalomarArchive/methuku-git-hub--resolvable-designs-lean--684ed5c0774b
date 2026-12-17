module

public import ResolvableDesigns.CellInverse

@[expose] public section
namespace Designs.Resolvable.Fractional
open Finset Designs.Resolvable.Patch
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k}
  {δ m c : ℝ} {z : Matrix n r}

/-- We work at scale r. The target mass of a cell and the sum at
a block are both r. -/
def initial (B : Board n r) : Weights n k r :=
  fun T _ => (r : ℝ)/(palette B T).card

def residual (A : Family n k) (B : Board n r) : Matrix n r :=
  fun i x => (if x ∈ B i then (r : ℝ) else 0) - mass A B (initial B) i x

theorem Dense.initial_sum (a : Dense D A B h δ) (t : T ∈ A) :
    ∑ i ∈ palette B T, initial B T i = r := by
  unfold initial
  rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (a.palette_pos t).ne']

theorem Dense.initial_bound (a : Dense D A B h δ) (t : T ∈ A) (i : Fin r) :
    1 ≤ initial B T i ∧ initial B T i ≤ 1+2*δ := by
  rw [initial,le_div_iff₀ (a.palette_pos t),div_le_iff₀ (a.palette_pos t),one_mul]
  refine ⟨palette_le _ _,?_⟩
  have v := mul_le_mul_of_nonneg_left (a.palette_large t) a.small
  linarith [a.lists T t]

theorem Dense.residual_zero (a : Dense D A B h δ) : residual A B ∈ zeroRows B := by
  refine ⟨fun i x off => ?_,fun x => ?_⟩
  · rw [residual,ite_eq_right off,mass_off _ _ off,sub_zero]
  · simp only [residual,sum_sub_distrib]
    rw [total_mass _ (fun _ ht => a.initial_sum ht) x,← sum_filter,sum_const,
      nsmul_eq_mul,a.balanced,row,sub_self]

theorem Dense.residual_bound (a : Dense D A B h δ) :
    Bounded (residual A B) (r*(2*δ)) := by
  intro i x
  have p := a.small
  by_cases t : x ∈ B i
  · rw [residual,ite_eq_left t,abs_le]
    have s := a.cells i x t
    change (1-δ)*r ≤ ((live A B i x).card : ℝ) at s
    have l := sum_le_sum fun T (m : T ∈ live A B i x) =>
      (a.initial_bound (live_mem m).1 i).1
    have u := sum_le_sum fun T (m : T ∈ live A B i x) =>
      (a.initial_bound (live_mem m).1 i).2
    rw [sum_const,nsmul_eq_mul,mul_one] at l
    rw [sum_const,nsmul_eq_mul] at u
    have e := u.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (a.live_le i x)) (by positivity))
    unfold mass
    constructor <;> linarith [mul_nonneg a.pos.le p]
  · rw [a.residual_zero.1 i x t,abs_zero]
    positivity

end
end Designs.Resolvable.Fractional
