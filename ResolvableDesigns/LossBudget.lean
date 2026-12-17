module

public import ResolvableDesigns.Saturated

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k j m L : ℕ}

/-- Each of four exclusions is charged at most n^(k-1) / (8 scale k). -/
def factor (k : ℕ) := 8 * scale k
def auxCap (k : ℕ) := factor k * k
def overhead (k : ℕ) := factor k * (auxCap k + 2) * 2^k

theorem factor_pos (k : ℕ) : 0 < factor k :=
  Nat.mul_pos (by decide) (scale_pos _)

theorem overhead_pos (k : ℕ) : 0 < overhead k :=
  Nat.mul_pos (Nat.mul_pos (factor_pos _) (by omega)) (by positivity)

theorem aux_budget (G : Family n k) (x : Fin n) (hk : 1 < k)
    (size : G.card ≤ n * m) (hm : 0 < m) :
    factor k * (loss k x (full_points (auxCap k*m) x G)).card ≤ n^(k-1) := by
  have hp : 0 < auxCap k * m := Nat.mul_pos (Nat.mul_pos (factor_pos k) (by omega)) hm
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ (full_loss G x hk size _)).trans_eq
  unfold auxCap
  ring

theorem row_budget (G : Family n k) (x : Fin n) (hj : 1 ≤ j) (hk : j < k)
    (size : G.card ≤ n*m) (deg : degree G {x} ≤ (auxCap k+1)*m) (hl : 0 < L)
    (budget : overhead k*m ≤ n^(j-1)*L) :
    factor k * (loss k x (saturated j L G)).card ≤ n^(k-1) := by
  apply le_of_mul_le_mul_right _ hl
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ (saturated_loss G x hj hk size L)).trans
  calc
    _ ≤ factor k * (((auxCap k+1)*m + m)*2^k*n^(k-j)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right deg _)))
    _ = overhead k*m * n^(k-j) := by unfold overhead; ring
    _ ≤ _ := Nat.mul_le_mul_right _ budget
    _ = _ := by rw [mul_right_comm,← pow_add,show j-1+(k-j) = k-1 by omega]

def candidates (t m L : ℕ) (G F : Family n k) (x : Fin n) : Family n k :=
  star k x \ ((((star k x ∩ F) ∪ loss k x (full_points (auxCap k*m) x G)) ∪
    loss k x (saturated t 1 G)) ∪ loss k x (saturated (t-1) L G))

theorem forbidden_budget (F : Family n k) (x : Fin n) :
    (star k x ∩ F).card ≤ delta 1 F := by
  apply le_trans _ (degree_le_delta F (⟨{x},card_singleton _⟩ : Face n 1))
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩

theorem four_losses {u A B C D : Family n k} {z r : ℕ}
    (size : 8*z ≤ r*u.card)
    (a : r*A.card ≤ z) (b : r*B.card ≤ z) (c : r*C.card ≤ z) (d : r*D.card ≤ z) :
    z ≤ r*(u \ (A ∪ B ∪ C ∪ D)).card := by
  have sub : u ⊆ (u \ (A ∪ B ∪ C ∪ D)) ∪ (A ∪ B ∪ C ∪ D) := by
    rw [sdiff_union_self_eq_union]
    exact subset_union_left
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _))
  have h := Nat.mul_le_mul_left r bound
  simp only [mul_add] at h
  omega

end
end Designs.Resolvable.Greedy
