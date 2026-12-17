module

public import ResolvableDesigns.CellDeficit

@[expose] public section
namespace Designs.Resolvable.Fractional
open Finset Designs.Resolvable.Patch
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k}
  {δ m c : ℝ} {z : Matrix n r}

/-- A fractional matching on the allowed block-colour pairs. -/
structure UnitWeights (A : Family n k) (B : Board n r) (p : Weights n k r) : Prop where
  range : ∀ T ∈ A, ∀ i ∈ palette B T, 0 < p T i ∧ p T i ≤ 2/r
  blocks : ∀ T ∈ A, ∑ i ∈ palette B T, p T i = 1
  cells : ∀ i, ∀ x ∈ B i, mass A B p i x = 1

def corrected (B : Board n r) (z : Matrix n r) : Weights n k r :=
  fun T i => (initial B T i + change B z T i)/r

theorem Dense.corrected_range (a : Dense D A B h δ) (zero : z ∈ zeroRows B)
    (size : Bounded z (8*(2*δ))) (t : T ∈ A) (i : Fin r) :
    |corrected B z T i * r - 1| ≤ 34*k*δ := by
  have p := a.small
  have g := a.change_bound size zero (by positivity) t i
  obtain ⟨u,v⟩ := a.initial_bound t i
  have h := le_mul_of_one_le_left p a.k_ge
  rw [corrected,div_mul_cancel₀ _ a.pos.ne',abs_le]
  obtain ⟨e,f⟩ := abs_le.mp g
  constructor <;> linarith

theorem Dense.weights (a : Dense D A B h δ) :
    ∃ p : Weights n k r, UnitWeights A B p ∧
      ∀ T ∈ A, ∀ i, |p T i * r - 1| ≤ 34*k*δ := by
  obtain ⟨z,zero,size,eq⟩ := a.solve a.residual_zero
    (mul_nonneg (by norm_num) a.small) a.residual_bound
  have bound := fun T (m : T ∈ A) i => a.corrected_range zero size m i
  refine ⟨corrected B z,⟨?_,?_,?_⟩,bound⟩
  · intro T ht i _
    obtain ⟨l,u⟩ := abs_le.mp (bound T ht i)
    rw [le_div_iff₀ a.pos]
    exact ⟨pos_of_mul_pos_left (by linarith [a.tiny] :
      0 < corrected B z T i * r) a.pos.le,by linarith [a.tiny]⟩
  · intro T ht
    simp only [corrected,div_eq_mul_inv,← sum_mul,sum_add_distrib]
    rw [a.initial_sum ht,a.change_sum z ht,add_zero,mul_inv_cancel₀ a.pos.ne']
  · intro i x mem
    have e := congrFun (congrFun eq i) x
    rw [residual,ite_eq_left mem] at e
    simp only [mass,corrected,div_eq_mul_inv,← sum_mul,sum_add_distrib]
    unfold mass at e
    rw [e,add_sub_cancel,mul_inv_cancel₀ a.pos.ne']

end
end Designs.Resolvable.Fractional
