module

public import ResolvableDesigns.OmissionBoard
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}
  {a t : ℝ} {w : X}
variable {ε : ℝ}

theorem subset_tilt (V : Finset (Fin n)) (t : ℝ) :
    (∑ R ∈ V.powerset, exp (-t * R.card)) = (1+exp (-t))^V.card := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert x V h ih =>
    have e (R : Finset (Fin n)) (u : R ∈ V.powerset) :
        exp (-t * ((insert x R).card:ℝ)) = exp (-t)*exp (-t*R.card) := by
      have s : x ∉ R := fun y => h (mem_powerset.mp u y)
      rw [card_insert_of_notMem s,Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add,mul_comm]
    rw [sum_powerset_insert h,card_insert_of_notMem h,sum_congr rfl e,← mul_sum,ih,pow_succ]
    ring

def records (q : ℕ) (V : Finset (Fin n)) : Finset (Board n q) :=
  Fintype.piFinset fun _ => V.powerset

@[simp] theorem mem_records : Z ∈ records q V ↔ ∀ i, Z i ⊆ V := by
  simp only [records,Fintype.mem_piFinset,mem_powerset]

def smallRecords (q : ℕ) (V : Finset (Fin n)) (ε : ℝ) :=
  (records q V).filter (fun Z => (area Z:ℝ) ≤ ε * V.card)

theorem record_tilt (q : ℕ) (V : Finset (Fin n)) (t : ℝ) :
    (∑ Z ∈ records q V, exp (-t*area Z)) =
    ((1+exp (-t))^V.card)^q := by
  have e (Z : Board n q) : exp (-t*area Z) = ∏ i, exp (-t*(Z i).card) := by
    rw [area,Nat.cast_sum,mul_sum,exp_sum]
  rw [sum_congr rfl (fun Z _ => e Z),records,
    ← prod_univ_sum (fun _ : Fin q => V.powerset)
      (fun _ (R : Finset (Fin n)) => exp (-t*R.card))]
  rw [prod_const,card_univ,Fintype.card_fin,subset_tilt]

end
end Designs.Resolvable.Omissions
