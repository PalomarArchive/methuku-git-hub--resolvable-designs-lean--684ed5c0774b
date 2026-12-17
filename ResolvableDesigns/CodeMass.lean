module

public import ResolvableDesigns.OrderCode

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {i j x : Fin q}
  {p : Fin q → Fin q → ℝ} {o w : Order q} {m : ℕ}

theorem prefix_nonneg (h : ∀ i j, 0 ≤ p i j) (m : ℕ) (w : Order q) :
    0 ≤ prefixCode p o m w :=
  prod_nonneg fun _ _ => div_nonneg (h _ _) (sum_nonneg (fun _ _ => h _ _))

theorem code_step (h : ∀ i j, 0 ≤ p i j) (o : Order q) (i : Fin q) :
    ((o i).val+1 : ℝ)*(∑ w, prefixCode p o (o i).val w) ≤
      ∑ w, prefixCode p o ((o i).val+1) w := by
  let F := prefixCode p o (o i).val
  have e (w : Order q) :
      ∑ j ∈ remaining o i, F (change i j w) ≤ prefixCode p o ((o i).val+1) w := by
    have g (j : Fin q) (hj : j ∈ remaining o i) :
        F (change i j w) = prefixCode p o ((o i).val+1) w * pay p o (change i j w) i := by
      unfold F
      rw [prefix_decompose,prefix_change ((remain_iff _).mp hj)]
    rw [sum_congr rfl g,← mul_sum]
    exact mul_le_of_le_one_right (prefix_nonneg h _ _) (pay_total _ _ _ _)
  have u := sum_le_sum (s := univ) fun w _ => e w
  rw [sum_comm,sum_congr rfl (fun j _ => sum_change i j F),sum_const,
    nsmul_eq_mul,remain_card,Nat.cast_succ] at u
  exact u

theorem prefix_mass (h : ∀ i j, 0 ≤ p i j) (o : Order q) (le : m ≤ q) :
    ∑ w, prefixCode p o m w ≤ (m.factorial : ℝ) := by
  induction le using Nat.decreasingInduction with
  | self =>
    have e (w : Order q) : prefixCode p o q w = 1 := by
      unfold prefixCode
      rw [filter_false_of_mem (fun x _ => (o x).isLt.not_ge),prod_empty]
    simp only [e,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
      nsmul_eq_mul,mul_one,le_refl]
  | of_succ m g ih =>
    let i := o.symm ⟨m,g⟩
    have u := code_step h o i
    have e : (o i).val = m := by simp [i]
    rw [e] at u
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m+1)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at ih
    exact u.trans ih

def code (p : Fin q → Fin q → ℝ) (o w : Order q) := ∏ i, pay p o w i

theorem code_mass (h : ∀ i j, 0 ≤ p i j) (o : Order q) : ∑ w, code p o w ≤ 1 := by
  simpa [prefixCode,code] using prefix_mass h o (Nat.zero_le q)

theorem offer_pos (h : ∀ i j, 0 ≤ p i j) (o : Order q) (hi : 0 < p i (w i)) :
    0 < offer p o w i :=
  hi.trans_le (single_le_sum (fun j _ => h i (w j)) ((remain_iff _).mpr le_rfl))

theorem code_pos (h : ∀ i j, 0 ≤ p i j) (o : Order q) (g : ∀ i, 0 < p i (w i)) :
    0 < code p o w :=
  prod_pos fun i _ => div_pos (g i) (offer_pos h _ (g i))

theorem log_code (h : ∀ i j, 0 ≤ p i j) (o : Order q) (g : ∀ i, 0 < p i (w i)) :
    log (code p o w) = (∑ i, log (p i (w i))) - ∑ i, log (offer p o w i) := by
  unfold code pay
  rw [log_prod (fun i _ => (div_pos (g i) (offer_pos h o (g i))).ne'),← sum_sub_distrib]
  exact sum_congr rfl fun i _ => log_div (g i).ne' (offer_pos h o (g i)).ne'

end
end Designs.Resolvable.Entropy
