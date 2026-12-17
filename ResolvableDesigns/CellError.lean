module

public import ResolvableDesigns.CellAverage

@[expose] public section
namespace Designs.Resolvable.Fractional
open Finset Designs.Resolvable.Patch
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k}
  {δ m c : ℝ} {z : Matrix n r}

theorem Dense.missing_bound (a : Dense D A B h δ) (b : Bounded z m)
    (hm : 0 ≤ m) (mem : x ∈ B i) :
    |∑ T ∈ star D x \ live A B i x, score z T i| ≤ δ*r*(k*m) := by
  refine (sum_bound fun _ _ => score_bound b _ i).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [card_sdiff_of_subset (a.live_sub i x),Nat.cast_sub (card_le_card (a.live_sub i x)),
    card_star,a.point]
  have small : (1-δ)*r ≤ (live A B i x).card := a.cells i x mem
  linarith

theorem Dense.correction_error (a : Dense D A B h δ) (b : Bounded z m)
    (zero : z ∈ zeroRows B) (hm : 0 ≤ m) (mem : x ∈ B i) :
    |((r : ℝ)-h)*z i x + (h : ℝ)*∑ y, z i y - mass A B (change B z) i x| ≤
      (r : ℝ)*m/16 := by
  have avg_sum : |∑ T ∈ live A B i x, avg B z T| ≤ r*(2*δ*k*m) := by
    refine (sum_bound fun T ht => a.avg_bound b zero hm (live_mem ht).1).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a.live_le i x))
      (by have := a.small; positivity)
  have e : ((r : ℝ)-h)*z i x + (h : ℝ)*∑ y, z i y =
      ∑ T ∈ star D x, score z T i := (star_sum (a.point x) (a.pair x) (z i)).symm
  rw [e,← sum_sdiff (a.live_sub i x)]
  simp only [mass,change,sum_sub_distrib]
  rw [add_comm,add_sub_sub_cancel]
  apply (abs_add_le _ _).trans
  refine (add_le_add (a.missing_bound b hm mem) avg_sum).trans ?_
  have u := mul_le_mul_of_nonneg_right a.tiny (show 0 ≤ (r : ℝ)*m by positivity)
  linarith [show 0 ≤ (r : ℝ)*m by positivity]

/-- Summing down the column bounds the common off-diagonal term.
Subtracting it then bounds each entry individually. -/
theorem column_bound {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f : Fin n → ℝ) (p : Finset (Fin n)) (off : ∀ x, x ∉ p → f x = 0)
    (est : ∀ x ∈ p, |s * f x + a*∑ y, f y| ≤ b) (x : Fin n) :
    s * |f x| ≤ 2*b := by
  by_cases hx : x ∈ p
  · have c := abs_le.mp (est x hx)
    have h : |a*∑ y, f y| ≤ b := by
      let d := a*∑ y, f y
      have test : ∀ y ∈ p, -(b+d) ≤ s*f y ∧ s*f y ≤ b-d := by
        intro y hy
        obtain ⟨u,v⟩ := abs_le.mp (est y hy)
        dsimp [d]
        constructor <;> linarith
      have eq : (∑ y ∈ p, s*f y) = s*∑ y, f y := by
        rw [← mul_sum]
        congr 1
        exact (sum_subset (subset_univ _) fun y _ hy => off y hy)
      have u := sum_le_sum (fun y hy => (test y hy).1)
      have v := sum_le_sum (fun y hy => (test y hy).2)
      rw [sum_const,nsmul_eq_mul,eq] at u
      rw [sum_const,nsmul_eq_mul,eq] at v
      have pos : 0 < (p.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
      change |d| ≤ b
      rw [abs_le]
      constructor
      · by_contra! e
        have t := (mul_pos pos (by linarith : 0 < -(b+d))).trans_le u
        have q := pos_of_mul_pos_right t hs
        have w : 0 ≤ d := mul_nonneg ha q.le
        linarith
      · by_contra! e
        have t := v.trans_lt (mul_neg_of_pos_of_neg pos (by linarith : b-d < 0))
        have q := neg_of_mul_neg_right t hs
        have w : d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha q.le
        linarith
    rw [← abs_of_nonneg hs,← abs_mul,abs_le]
    obtain ⟨u,v⟩ := abs_le.mp h
    constructor <;> linarith
  · rw [off x hx,abs_zero,mul_zero]
    positivity

end
end Designs.Resolvable.Fractional
