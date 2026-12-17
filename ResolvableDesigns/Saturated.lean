module

public import ResolvableDesigns.StarLoss

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k j m L : ℕ}

def saturated (j L : ℕ) (G : Family n k) : Family n j :=
  univ.filter fun U => L ≤ degree G U.val

theorem saturated_size (G : Family n k) (j L : ℕ) :
    (saturated j L G).card * L ≤ G.card * k.choose j := by
  rw [← degree_sum]
  calc
    _ = ∑ _ ∈ saturated j L G, L := by simp
    _ ≤ ∑ U ∈ saturated j L G, degree G U.val := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem saturated_degree (G : Family n k) (x : Fin n) (hj : 1 ≤ j) (L : ℕ) :
    degree (saturated j L G) {x} * L ≤ degree G {x} * (k-1).choose (j-1) := by
  have f := flags G (⟨{x},card_singleton _⟩ : Face n 1) hj
  refine le_trans ?_ f.le
  let A := (saturated j L G).filter (fun U => {x} ⊆ U.val)
  calc
    _ = ∑ _ ∈ A, L := by rw [sum_const,smul_eq_mul]; rfl
    _ ≤ ∑ U ∈ A, degree G U.val := by
      apply sum_le_sum
      intro U h
      exact (mem_filter.mp (mem_filter.mp h).1).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (subset_univ _)) (fun _ _ _ => Nat.zero_le _)

theorem saturated_loss (G : Family n k) (x : Fin n) (hj : 1 ≤ j) (hk : j < k)
    (size : G.card ≤ n * m) (L : ℕ) :
    (loss k x (saturated j L G)).card * L ≤
      (degree G {x} + m) * 2^k * n^(k-j) := by
  have s := (saturated_size G j L).trans (Nat.mul_le_mul size (Nat.choose_le_two_pow _ _))
  have d := (saturated_degree G x hj L).trans (Nat.mul_le_mul_left _
    ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
  refine (Nat.mul_le_mul_right L (loss_bound x _ hk)).trans ?_
  rw [add_mul,mul_right_comm _ _ L,mul_right_comm (saturated _ _ _).card _ L]
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ d) (Nat.mul_le_mul_right _ s)).trans_eq
  have e : n * n^(k-j-1) = n^(k-j) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [show n*m*2^k*n^(k-j-1) = (n*n^(k-j-1))*(m*2^k) by ring,e]
  ring

/-- For extra points of a rooted block, exclude saturated points other than the root. -/
def full_points (L : ℕ) (x : Fin n) (G : Family n k) : Family n 1 :=
  (saturated 1 L G).filter fun U => x ∉ U.val

theorem full_loss (G : Family n k) (x : Fin n) (hk : 1 < k)
    (size : G.card ≤ n * m) (L : ℕ) :
    (loss k x (full_points L x G)).card * L ≤ m*k*n^(k-1) := by
  have e : degree (full_points L x G) {x} = 0 := by simp [degree,full_points,filter_filter]
  have a := loss_bound x (full_points L x G) hk
  rw [e,zero_mul,zero_add] at a
  have s : (full_points L x G).card * L ≤ n * m * k := by
    apply (Nat.mul_le_mul_right L (card_le_card (filter_subset _ _))).trans
    exact (saturated_size G 1 L).trans (by rw [Nat.choose_one_right]; exact Nat.mul_le_mul_right _ size)
  apply (Nat.mul_le_mul_right L a).trans
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right _ s).trans_eq
  have b : n * n^(k-1-1) = n^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [show n*m*k*n^(k-1-1) = (n*n^(k-1-1))*(m*k) by ring,b,mul_comm]

end
end Designs.Resolvable.Greedy
