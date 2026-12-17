module

public import ResolvableDesigns.PairExpansion

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {M D f c χ C J σ : ℝ}
  {A : Fin q → Fin q → ℝ} {μ : Order q → ℝ}

structure Parameters (q : ℕ) (σ C : ℝ) : Prop where
  large : Large q σ
  pos : 0 < C
  smooth : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ 1 →
    defect (centre q) x ≤ (1+σ/2)*defect (centre q) y + C*(x-y)^2

theorem parameters (g : Large q σ) : ∃ C, Parameters q σ C := by
  have e : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q from le_trans (by decide) g.two)
  have a : 0 < (q:ℝ) := lt_of_lt_of_le zero_lt_one e
  obtain ⟨C,h,u⟩ := perturb (inv_pos.mpr a) (inv_le_one_of_one_le₀ e) (half_pos g.pos)
  exact ⟨C,g,h,u⟩

theorem Parameters.total (g : Parameters q σ C) (p : 0 < M) (a : ∀ i j, 0 ≤ A i j)
    (h : ∀ w, 0 ≤ μ w) (mass : ∑ w, μ w = 1)
    (close : ∀ i j, |A i j/M - row μ i j| ≤ f/M) :
    M*(∑ i, ∑ j, defect (centre q) (A i j/M)) ≤
      M*(1+σ/2)*(∑ i, ∑ j, defect (centre q) (row μ i j)) +
      q^2*C*(f^2/M) := by
  have b (i j : Fin q) : defect (centre q) (A i j/M) ≤
      (1+σ/2)*defect (centre q) (row μ i j) + C*(f/M)^2 := by
    have e := g.smooth _ _ (div_nonneg (a i j) p.le) (row_nonneg h i j)
      (row_upper (row_nonneg h) (row_mass mass) _ _)
    exact e.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp (close i j)).1
        (abs_le.mp (close i j)).2) g.pos.le) _)
  have e := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => b i j
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  apply (mul_le_mul_of_nonneg_left e p.le).trans_eq
  field_simp

theorem room (p : 0 < M) (hs : σ ≤ 1) (hj : (1-σ/2)*M ≤ J) :
    (1-2*σ)*(M*(1+σ/2)) ≤ J*(1-σ) := by
  linarith only [mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hs),
    mul_nonneg p.le (sq_nonneg σ)]

end
end Designs.Resolvable.Entropy
