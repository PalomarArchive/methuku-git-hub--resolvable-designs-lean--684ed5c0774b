module

public import ResolvableDesigns.RandomGroups

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}
open Omissions
variable [NeZero g]

def distinct (X : Fin n → Fin g) (T : Face n k) := Set.InjOn X T.val

def exceptional (X : Fin n → Fin g) (R : Family n k) :=
  R.filter fun T => ¬distinct X T

attribute [-instance] Nat.decidableForallFin in
theorem repeated (g : ℕ) [NeZero g] {x y : Fin n} (ne : x ≠ y) :
    (labels g n).prob (fun X => X x = X y) ≤ 1/(g:ℝ) := by
  let P (j : Fin g) (X : Fin n → Fin g) := ∀ i ∈ ({x,y} : Finset (Fin n)), belongs {j} i (X i)
  have h (j : Fin g) : (labels g n).prob (P j) = (1/(g:ℝ))^2 := by
    have e := product_test (fun _ : Fin n => label g) {x,y} (belongs {j})
    simp_rw [belongs_prob,prod_const,ratio,card_singleton,Nat.cast_one,card_pair ne] at e
    unfold P labels
    exact e
  have v := prob_cover (labels g n) univ (fun X => X x = X y) P (by
    intro X e
    exact ⟨X y,mem_univ _,by simp [P,belongs,e]⟩)
  refine v.trans_eq ?_
  simp_rw [h]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : 0 < (g:ℝ) := Nat.cast_pos.mpr (NeZero.pos g)
  field_simp

theorem repeat_prob (g : ℕ) [NeZero g] (T : Face n k) :
    (labels g n).prob (fun X => ¬distinct X T) ≤ (k:ℝ)^2/g := by
  let pairs := (T.val ×ˢ T.val).filter fun u => u.1 ≠ u.2
  have e : pairs.card ≤ k^2 := (card_filter_le _ _).trans_eq
    (by rw [card_product,T.property,sq])
  have b := prob_cover (labels g n) pairs (fun X => ¬distinct X T)
    (fun u X => X u.1 = X u.2) (by
      intro X v
      by_contra ne
      apply v
      intro x m y t u
      by_contra h
      exact ne ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨m,t⟩,h⟩,u⟩)
  refine b.trans ((sum_le_sum fun z v => repeated g (mem_filter.mp v).2).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast e) (by positivity)

theorem expected_repeats (g : ℕ) [NeZero g] (R : Family n k) :
    mean (labels g n) (fun X => ((exceptional X R).card:ℝ)) ≤ R.card*((k:ℝ)^2/g) := by
  rw [mean_count _ (fun X => exceptional X R) R (fun _ => filter_subset _ _)]
  have e (T : Face n k) : (labels g n).prob (fun X => T ∈ exceptional X R) ≤
      (k:ℝ)^2/g :=
    (Draw.prob_le _ (fun X => T ∈ exceptional X R) (fun X => ¬distinct X T) (fun _ m => (mem_filter.mp m).2)).trans
      (repeat_prob g T)
  exact (sum_le_sum (s := R) fun T _ => e T).trans_eq (by rw [sum_const,nsmul_eq_mul])

end
end Designs.Resolvable.ArrayPlan
