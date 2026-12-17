module

public import ResolvableDesigns.FiniteDraw
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ}

/-- The path has five states. We only need both endpoints at each
active position, and a single fixed edge elsewhere. -/
abbrev Word (m : ℕ) := Fin m → Fin 5

def count (P : Word m → Prop) : ℕ := (univ.filter P).card

def join (y : Fin 5) (w : Word m) : Word (m+1) := Fin.cons y w

def pair (P : Word (m+1) → Prop) (j : Fin 4) (w : Word m) :=
  P (join j.castSucc w) ∨ P (join j.succ w)

def ends (P : Word (m+1) → Prop) (w : Word m) :=
  P (join 0 w) ∧ P (join (Fin.last 4) w)

/-- If the last vertex is missing, charge each vertex to the edge on
its right. Otherwise charge to the left and pay for the first
vertex only when both endpoints occur. -/
theorem path_bound (p : Fin 5 → Prop) :
    (∑ x, if p x then 1 else 0 : ℕ) ≤
    (∑ i : Fin 4, if p i.castSucc ∨ p i.succ then 1 else 0) +
      if p 0 ∧ p (Fin.last 4) then 1 else 0 := by
  by_cases last : p (Fin.last 4)
  · rw [Fin.sum_univ_succ,add_comm]
    simp only [last,and_true]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro i _
    split
    next h => rw [ite_eq_left (Or.inr h)]
    next => exact Nat.zero_le _
  · rw [Fin.sum_univ_castSucc]
    simp only [last,and_false,ite_false,add_zero]
    apply sum_le_sum
    intro i _
    split
    next h => rw [ite_eq_left (Or.inl h)]
    next => exact Nat.zero_le _

theorem count_bound (P : Word (m+1) → Prop) :
    count P ≤ (∑ i : Fin 4, count (pair P i)) + count (ends P) := by
  let e : Fin 5 × Word m ≃ Word (m+1) := Fin.consEquiv fun _ => Fin 5
  have u := Fintype.sum_equiv e (fun z => if P (join z.1 z.2) then 1 else 0 : Fin 5 × Word m → ℕ)
    (fun z => if P z then 1 else 0) (fun _ => rfl)
  simp only [count,card_filter]
  rw [← u,Fintype.sum_prod_type,sum_comm,sum_comm (s := (univ : Finset (Fin 4))),
    ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  convert! path_bound (fun i => P (join i w)) using 1
  congr 1
  · exact sum_congr rfl fun i _ => by unfold pair; congr
  · unfold ends
    congr

theorem alternative (P : Word (m+1) → Prop) :
    (∃ i : Fin 4, 2*count P ≤ 9*count (pair P i)) ∨ count P ≤ 9*count (ends P) := by
  by_cases a : ∃ i : Fin 4, 2*count P ≤ 9*count (pair P i)
  · exact Or.inl a
  right
  have g := sum_le_sum (s := univ) fun (i : Fin 4) _ => (lt_of_not_ge (show ¬2*count P ≤ 9*count (pair P i) from fun h => a ⟨i,h⟩)).le
  rw [← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at g
  linarith [count_bound P]

end
end Designs.Resolvable.Exchange
