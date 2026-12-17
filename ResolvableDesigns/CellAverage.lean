module

public import ResolvableDesigns.CellCorrection

@[expose] public section
namespace Designs.Resolvable.Fractional
open Finset Designs.Resolvable.Patch
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k}
  {δ m c : ℝ} {z : Matrix n r}

def Bounded (z : Matrix n r) (m : ℝ) := ∀ i x, |z i x| ≤ m

theorem sum_bound {α : Type} {S : Finset α} {g : α → ℝ}
    (b : ∀ a ∈ S, |g a| ≤ c) : |∑ a ∈ S, g a| ≤ (S.card : ℝ)*c := by
  simpa only [sum_const,nsmul_eq_mul] using
    (abs_sum_le_sum_abs g S).trans (sum_le_sum b)

theorem score_bound (b : Bounded z m) (T : Face n k) (i : Fin r) :
    |score z T i| ≤ (k : ℝ)*m := by
  simpa only [score,T.property] using sum_bound (S := T.val) (g := z i) fun x _ => b i x

theorem score_zero (b : z ∈ zeroRows B) (T : Face n k) : ∑ i, score z T i = 0 := by
  unfold score
  rw [sum_comm]
  exact sum_eq_zero fun x _ => b.2 x

theorem missing (p : Finset (Fin r)) (g : Fin r → ℝ)
    (b : ∀ i, |g i| ≤ c) (eq : ∑ i, g i = 0) :
    |∑ i ∈ p, g i| ≤ ((r : ℝ)-p.card)*c := by
  have e := (sum_sdiff (s₁ := p) (subset_univ p) (f := g)).trans eq
  have u := sum_bound (S := univ \ p) (g := g) fun i _ => b i
  rw [card_sdiff_of_subset (subset_univ p),
    Nat.cast_sub (card_le_card (subset_univ p)),card_univ,Fintype.card_fin] at u
  rwa [eq_neg_of_add_eq_zero_left e,abs_neg] at u

theorem Dense.avg_bound (a : Dense D A B h δ) (b : Bounded z m) (zero : z ∈ zeroRows B)
    (hm : 0 ≤ m) (t : T ∈ A) : |avg B z T| ≤ 2*δ*k*m := by
  have u := missing (palette B T) (score z T) (score_bound b T) (score_zero zero T)
  rw [avg,abs_div,abs_of_pos (a.palette_pos t),div_le_iff₀ (a.palette_pos t)]
  calc
    _ ≤ _ := u
    _ ≤ (δ*r)*(k*m) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [a.lists T t]
    _ = 2*δ*k*m*((r : ℝ)/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (a.palette_large t)
      (by have := a.small; positivity)

theorem Dense.change_bound (a : Dense D A B h δ) (b : Bounded z m) (zero : z ∈ zeroRows B)
    (hm : 0 ≤ m) (t : T ∈ A) (i : Fin r) : |change B z T i| ≤ 2*k*m := by
  apply (abs_sub _ _).trans
  have g := mul_le_mul_of_nonneg_right a.half_delta (show 0 ≤ (k : ℝ)*m by positivity)
  linarith [score_bound b T i, a.avg_bound b zero hm t]

end
end Designs.Resolvable.Fractional
