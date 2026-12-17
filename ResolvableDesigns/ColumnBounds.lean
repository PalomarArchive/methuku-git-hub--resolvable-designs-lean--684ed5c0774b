module

public import ResolvableDesigns.ColumnSample

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}

def copies (c : Colouring n k q) := ∑ i, (c i).card

namespace Ready

theorem spread (h : Ready k M S) (d : Colouring n k q) :
    h.sample.prob (fun c => ∀ i, d i ⊆ c i) ≤ rate k M ^ copies d := by
  rw [h.prob,copies,← prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  obtain ⟨m,v⟩ := h.mult i
  have p : 0 < ((perfect k (S i)).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (perfect_nonempty v))
  rw [div_le_iff₀ p,mul_comm]
  exact uniform_spread h.order h.pos (h.large i) v _

theorem atom (h : Ready k M S) (d : Colouring n k q) :
    h.sample.prob (fun c => ∀ i, d i ⊆ c i) ≤
      exp (-(copies d:ℝ)*scale k M + coeff k*((q:ℝ)*M-area S) + 2*q*(1+log M)) := by
  have e : h.sample.prob (fun c => ∀ i, d i ⊆ c i) ≤
      ∏ i, exp (charge k M (S i).card (d i).card) := by
    rw [h.prob]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    obtain ⟨m,v⟩ := h.mult i
    have p : 0 < ((perfect k (S i)).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (perfect_nonempty v))
    rw [div_le_iff₀ p,mul_comm]
    exact uniform_atom h.order h.pos (h.upper i) v _
  refine e.trans_eq ?_
  rw [← exp_sum]
  congr 1
  simp only [charge,area,copies,sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,
    sum_neg_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sum]
  ring

end Ready

end
end Designs.Resolvable.Omissions
