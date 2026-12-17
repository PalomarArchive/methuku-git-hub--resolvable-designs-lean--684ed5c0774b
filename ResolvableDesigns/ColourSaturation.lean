module

public import ResolvableDesigns.LoadTotals

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network Inputs
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r} {S : Source V Ω n r}
variable {m g : ℕ} {p : Fin n → Fin m} {D : Frame (Fin n) (Fin r)} {E : Labels U n r}
  {α β δ ε η : ℝ}
variable [Fintype U]
variable {s : Finset U} {A : U → Fin r}

def uses (s : Finset U) (A : U → Fin r) (y : Fin r) :=
  (s.filter fun u => A u = y).card

theorem class_count (w : Width E X p q g δ) (a : ∀ u ∈ s, q (A u) = q (E.y u))
    (d : 0 ≤ δ) (j : Fin l) :
    (∑ y ∈ fibre q j, (uses s A y:ℝ)) ≤ 4*g*(δ*n) := by
  have c : (∑ y ∈ fibre q j, uses s A y) ≤ ∑ y ∈ fibre q j, (E.column y).card := by
    simp only [uses,Labels.column,fibre,card_filter]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun _ _ _ => Nat.zero_le _))
    refine sum_le_sum fun x m => ?_
    simp [a x m]
    split
    · next b =>
      rw [sum_eq_single (E.y x)]
      · simp
      · intro i _ ne; simp [Ne.symm ne]
      · simp [b]
    · exact Nat.zero_le _
  have b (y : Fin r) : ((E.column y).card:ℝ) ≤ δ*n :=
    (le_add_of_nonneg_right (by positivity)).trans (w.vertical d y)
  rw [← Nat.cast_sum]
  apply (Nat.cast_le.mpr c).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun y _ => b y)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (w.cols.size j).2) (by positivity)

omit [Fintype U] in
theorem heavy_count {A : Type} {F : Finset A} {f : A → ℝ} {a b c z : ℝ}
    (on : ∀ x, 0 ≤ f x) (u : ∑ x ∈ F, f x ≤ b)
    (h : 2*c ≤ a) (l : 0 < a) (e : 2*b ≤ z*a) :
    ((F.filter fun x => a < f x + c).card:ℝ) ≤ z := by
  let S := F.filter fun x => a < f x + c
  have q : (S.card:ℝ) * (a/2) ≤ b := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ ((sum_le_sum_of_subset_of_nonneg (show S ⊆ F from filter_subset _ _)
      (fun x _ _ => on x)).trans u)
    exact sum_le_sum (fun x m => by linarith only [h,(mem_filter.mp m).2])
  exact le_of_mul_le_mul_right (by linarith only [q,e]) l

theorem saturated (w : Width E X p q g δ) (a : ∀ u ∈ s, q (A u) = q (E.y u))
    (d : 0 ≤ δ) (j : Fin l) (z : 32*δ ≤ α) (n₀ : 2 ≤ α*n) :
    (((fibre q j).filter fun i => α*n < (uses s A i : ℝ) + 1).card:ℝ) ≤ g/4 := by
  apply heavy_count (fun _ => Nat.cast_nonneg _) (class_count w a d j)
    (by linarith only [n₀]) (by linarith only [n₀])
  linarith only [mul_le_mul_of_nonneg_right z (show 0 ≤ (g:ℝ)*n by positivity)]

end
end Designs.Resolvable.Layout
