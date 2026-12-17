module

public import ResolvableDesigns.QuotaSides

@[expose] public section
namespace Designs.Resolvable.Quota
open Finset
open scoped Classical
noncomputable section

variable {β ι : Type} [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι]
  {L : β → Finset ι} {N : β → Finset β} {q : ι → ℕ} {c : ι → Finset β}
  {S : Finset ι} {A : β → Finset ι} {d a z w l E M : ℕ}

omit [DecidableEq β] in
theorem pair_lower (S : Finset ι) (A : β → Finset ι)
    (pair : ∀ i j, i ≠ j → w ≤ (univ.filter fun x => i ∈ A x ∧ j ∈ A x).card) :
    S.card*Sᶜ.card*w ≤ ∑ x, choices A S x * choices A Sᶜ x := by
  have lower : S.card*Sᶜ.card*w ≤
      ∑ i ∈ S, ∑ j ∈ Sᶜ, (univ.filter fun x => i ∈ A x ∧ j ∈ A x).card := by
    rw [mul_assoc]
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := S) (fun i hi => sum_le_sum (s := Sᶜ)
        (fun j hj => pair i j (fun e => mem_compl.mp hj (e ▸ hi)))))
  refine lower.trans_eq ?_
  simp only [card_filter]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [choices,← filter_mem_eq_inter,card_filter,sum_mul,mul_sum,ite_mul,
    zero_mul,one_mul,ite_and]
  exact sum_comm

theorem pair_upper (S : Finset ι) (Y : Finset β) (size : ∀ x, (A x).card ≤ l) :
    (∑ x, choices A S x * choices A Sᶜ x) ≤
      l * (links A Y Sᶜ + links A Yᶜ S) := by
  rw [← sum_add_sum_compl Y,links,links,mul_add,mul_sum,mul_sum]
  apply add_le_add
  · exact sum_le_sum fun x _ => Nat.mul_le_mul_right _
      ((card_le_card inter_subset_right).trans (size x))
  · apply sum_le_sum
    intro x _
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (size x))

/-- Quantitative sufficient conditions for conflict-free list colouring
with exactly the prescribed numbers in every colour. -/
theorem quota_colour (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (total : ∑ i, q i = Fintype.card β)
    (degree : ∀ x, (N x).card ≤ d) (lower : ∀ x, a+d ≤ (L x).card)
    (sub : ∀ x, A x ⊆ L x) (size : ∀ x, (A x).card ≤ l)
    (col : ∀ i, z ≤ (univ.filter fun x => i ∈ A x).card)
    (pair : ∀ i j, i ≠ j → w ≤ (univ.filter fun x => i ∈ A x ∧ j ∈ A x).card)
    (cap : ∀ i, q i ≤ M) (ample : (a+d)*M < z)
    (balance : ∀ i, l*q i ≤ z + E)
    (margin : 2*l*(2*(Fintype.card β*d)+Fintype.card ι*E) < a*Fintype.card ι*w) :
    ∃ c, Valid L N q c ∧ occupied c = univ ∧ ∀ i, (c i).card = q i := by
  apply exact_colouring sym total
  intro c S h
  have s := h.large_side sym degree sub col cap ample
  have b := h.large_complement degree lower
  have count : a * Fintype.card ι ≤ 2*(S.card*Sᶜ.card) := by
    conv_lhs => rw [← card_add_card_compl S,mul_add]
    rw [two_mul]
    exact Nat.add_le_add (by rw [mul_comm a]; exact Nat.mul_le_mul_left _ b)
      (Nat.mul_le_mul_right _ s)
  have x := h.few_forward degree sub
  have y := h.few_backward size col balance
  have bound := (pair_lower S A pair).trans (pair_upper S (S.biUnion c) size)
  apply margin.not_ge
  calc
    _ ≤ _ := Nat.mul_le_mul_right w count
    _ = 2*(S.card*Sᶜ.card*w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)

end
end Designs.Resolvable.Quota
