module

public import ResolvableDesigns.ProductFlow
public import ResolvableDesigns.IndependentDraw
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Resolvable.Routing.Expansion
open Finset
open scoped Classical
noncomputable section

variable {s t n : ℕ}

theorem middle (h : 2*s ≤ n) : 2^s ≤ n.choose s := by
  apply le_trans _ (Nat.choose_le_choose _ h)
  clear h
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ,show 2*s+2=2*s+1+1 by omega,Nat.choose_succ_succ',Nat.choose_symm_half,pow_succ]
    have l : 2^s ≤ (2*s+1).choose s := ih.trans (Nat.choose_le_succ (2*s) s)
    omega

theorem partial_bound (a : t ≤ s) (b : 2*s ≤ n) : n.choose t ≤ n.choose s := by
  induction s, a using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem bigger (h : 2*s ≤ n) (l : s ≤ t) (w : 8*t ≤ 9*s) :
    n.choose t ≤ (n.choose s)^2 := by
  apply (Nat.le_mul_of_pos_right _ (Nat.choose_pos l)).trans
  rw [Nat.choose_mul l,sq]
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_choose _ (Nat.sub_le _ _)).trans
    (partial_bound (by omega) h))

theorem binomial_term (l : s ≤ t) : 4^s*t.choose s ≤ 5^t := by
  have e := single_le_sum (s := range (t+1)) (f := fun m => 4^m*1^(t-m)*t.choose m)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le l))
  have m := add_pow (4:ℕ) 1 t
  simp only [Nat.cast_id] at m
  rw [← m] at e
  simpa using e

theorem small_target (h : 2*s ≤ n) (l : s ≤ t) (w : 8*t ≤ 9*s) :
    (t.choose s)^8 ≤ (n.choose s)^5 := by
  apply le_of_mul_le_mul_left _ (show 0 < (4^s)^8 by positivity)
  rw [← mul_pow]
  calc
    _ ≤ (5^t)^8 := Nat.pow_le_pow_left (binomial_term l) _
    _ ≤ (5^9)^s := by
      rw [← pow_mul,← pow_mul,mul_comm t]
      exact Nat.pow_le_pow_right (by decide) w
    _ ≤ (4^8*2^5)^s := Nat.pow_le_pow_left (by decide) _
    _ = (4^s)^8 * (2^s)^5 := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      mul_comm 8 s,mul_comm 5 s]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (middle h) _)

end
end Designs.Resolvable.Routing.Expansion
