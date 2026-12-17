module

public import ResolvableDesigns.DesignSize
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k j : ℕ}

/-- All candidate blocks through a fixed set of points. -/
def completions (k : ℕ) (U : Finset (Fin n)) : Family n k :=
  univ.filter fun T => U ⊆ T.val

def star (k : ℕ) (x : Fin n) := completions k {x}

def loss (k : ℕ) (x : Fin n) (A : Family n j) :=
  A.biUnion fun U => completions k (insert x U.val)

def scale (k : ℕ) := 2^(k-1) * (k-1).factorial

theorem scale_pos (k : ℕ) : 0 < scale k :=
  Nat.mul_pos (by positivity) (Nat.factorial_pos _)

theorem star_size (x : Fin n) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    n^(k-1) ≤ scale k * (star k x).card := by
  have s : (star k x).card = (n-1).choose (k-1) :=
    full_degree (⟨{x},card_singleton x⟩ : Face n 1) hk
  rw [s,scale,mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ (2*((n-1)+1-(k-1)))^(k-1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)

theorem completions_le (U : Finset (Fin n)) (h : U.card ≤ k) :
    (completions k U).card ≤ n^(k-U.card) := by
  have a : (completions k U).card = (n-U.card).choose (k-U.card) :=
    full_degree (⟨U,rfl⟩ : Face n U.card) h
  exact a.le.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

/-- Only the second term is needed for prohibited faces which miss x. -/
theorem loss_bound (x : Fin n) (A : Family n j) (hj : j < k) :
    (loss k x A).card ≤ degree A {x} * n^(k-j) + A.card * n^(k-j-1) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ U ∈ A, ((if {x} ⊆ U.val then 1 else 0) * n^(k-j) + n^(k-j-1)) := by
      apply sum_le_sum
      intro U _
      by_cases hx : x ∈ U.val
      · rw [insert_eq_of_mem hx,ite_eq_left (singleton_subset_iff.mpr hx),one_mul]
        exact (completions_le U.val (U.property.le.trans hj.le)).trans
          (by rw [U.property]; exact Nat.le_add_right _ _)
      · rw [ite_eq_right (mt singleton_subset_iff.mp hx),zero_mul,zero_add]
        have e : (insert x U.val).card = j+1 := by rw [card_insert_of_notMem hx,U.property]
        exact (completions_le _ (e.le.trans hj)).trans_eq
          (by rw [e,Nat.sub_add_eq])
    _ = _ := by rw [sum_add_distrib,← sum_mul,← card_filter,sum_const,smul_eq_mul,degree]

end
end Designs.Resolvable.Greedy
