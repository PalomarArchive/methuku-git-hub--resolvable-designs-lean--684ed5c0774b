module

public import ResolvableDesigns.CrossEntropy

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {μ : Order q → ℝ} {w : Order q} {σ : ℝ}

/-- KL divergence from the uniform law, in natural units. -/
def kl {α : Type} [Fintype α] (a : α → ℝ) :=
  (∑ i, a i * log (a i)) + log (Fintype.card α)

theorem sum_defect {α : Type} [Fintype α] [Nonempty α] {a : α → ℝ}
    (h : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 1) :
    ∑ i, defect (centre (Fintype.card α)) (a i) = kl a := by
  let s := centre (Fintype.card α)
  have p : 0 < (Fintype.card α:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have g : 0 < s := inv_pos.mpr p
  have e (i : α) : defect s (a i) = a i*log (a i) + a i*log (Fintype.card α) - a i + s := by
    rcases (h i).eq_or_lt with v|v
    · simp [defect,← v]
    rw [defect,log_div v.ne' g.ne',show log s = -log (Fintype.card α) from log_inv _,sub_neg_eq_add,mul_add]
  change ∑ i, defect s (a i) = _
  simp only [e,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,
    mass,one_mul,kl]
  rw [show (Fintype.card α:ℝ)*s=1 from mul_inv_cancel₀ p.ne',sub_add_cancel]

theorem rows_defect (hq : 2 ≤ q) (h : ∀ w, 0 ≤ μ w) (mass : ∑ w, μ w = 1) :
    (∑ i, ∑ j, defect (centre q) (row μ i j)) = ∑ i, kl (row μ i) := by
  have : Nonempty (Fin q) := ⟨⟨0,by omega⟩⟩
  exact sum_congr rfl fun i _ => by simpa using sum_defect (row_nonneg h i) (row_mass mass i)

theorem row_rebate (g : Large q σ) (h : ∀ w, 0 ≤ μ w) (mass : ∑ w, μ w = 1) (i : Fin q) :
    (∑ j, row μ i j * rebate q (row μ i j)) ≤ base q +
      q * σ * ∑ j, defect (centre q) (row μ i j) := by
  have hq := g.two
  have p : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have b := sum_le_sum (s := univ) fun j _ =>
    g.rebate_le (row_nonneg h i j) (row_upper (row_nonneg h) (row_mass mass) i j)
  simpa only [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,centre,mul_inv_cancel₀ p.ne',
    row_mass mass,one_mul,sub_self,mul_zero,add_zero] using b

end
end Designs.Resolvable.Entropy
