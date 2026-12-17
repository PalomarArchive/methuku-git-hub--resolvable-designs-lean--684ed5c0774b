module

public import ResolvableDesigns.EntropyRange
public import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {i j x : Fin q}

abbrev Order (q : ℕ) := Equiv.Perm (Fin q)

def remaining (o : Order q) (i : Fin q) := univ.filter fun j => o j ≤ o i

@[simp] theorem remain_iff (o : Order q) : j ∈ remaining o i ↔ o j ≤ o i :=
  by simp [remaining]

theorem remain_card (o : Order q) (i : Fin q) : (remaining o i).card = (o i).val+1 := by
  rw [← Fin.card_Iic]
  exact card_bij' (fun j _ => o j) (fun j _ => o.symm j)
    (fun _ h => mem_Iic.mpr ((remain_iff _).mp h))
    (fun _ h => (remain_iff _).mpr (by simpa using mem_Iic.mp h))
    (fun _ _ => o.symm_apply_apply _) (fun _ _ => o.apply_symm_apply _)

def change (i j : Fin q) (w : Order q) : Order q := (Equiv.swap i j).trans w

theorem sum_change (i j : Fin q) (g : Order q → ℝ) :
    ∑ w, g (change i j w) = ∑ w, g w := by
  have inv : Function.Involutive (change i j) := by
    intro w
    ext a
    simp [change]
  exact Fintype.sum_equiv (inv.toPerm) _ _ (fun _ => rfl)

theorem swap_set {X : Finset (Fin q)} (a : i ∈ X) (b : j ∈ X)
    (g : Fin q → ℝ) : ∑ u ∈ X, g (Equiv.swap i j u) = ∑ u ∈ X, g u := by
  have sub (u : Fin q) (m : u ∈ X) : Equiv.swap i j u ∈ X := by
    by_cases e : u = i
    · simpa [e] using b
    by_cases v : u = j
    · simpa [v] using a
    rw [Equiv.swap_apply_of_ne_of_ne e v]
    exact m
  exact sum_bij' (fun u _ => Equiv.swap i j u) (fun u _ => Equiv.swap i j u)
    sub sub (fun u _ => by simp) (fun u _ => by simp) (fun _ _ => rfl)

/-- Every rank occurs equally often at a fixed row. -/
theorem uniform (i : Fin q) (g : Fin q → ℝ) :
    q * (∑ o : Order q, g (o i)) = q.factorial * ∑ j, g j := by
  have e (j : Fin q) : (∑ o : Order q, g (o i)) = ∑ o : Order q, g (o j) := by
    symm
    simpa [change] using sum_change i j (fun o => g (o i))
  have h := sum_congr (s₁ := univ) rfl fun j _ => e j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at h
  rw [h,sum_congr rfl (fun o _ => Fintype.sum_equiv o (fun x => g (o x)) g
    (fun _ => rfl)),sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

end
end Designs.Resolvable.Entropy
