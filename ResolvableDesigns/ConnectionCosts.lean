module

public import ResolvableDesigns.Synchronized
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Network
open Finset
open scoped Classical
noncomputable section

open Routing Rectangles
variable {V E Ω : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {s : Ω → V → Bool} {f : E → ℤ}
variable {B T : Type} [Fintype B] [Fintype T]
variable {D : Diagram V B T}
namespace Diagram
open Select Requests
variable {n r h : ℕ} {K : Board n r} {L : Fin r → Finset (Fin r)} {x : Fin n} {i : Fin r}
  {P : D.Path → Wire n r} {c : T → Fin r}

def tally (D : Diagram V B T) (i : Fin r) (P : D.Path → Wire n r) (c : T → Fin r) :=
  (∑ j, (tick i + tick (P j).a)) + ∑ t, (tick i + tick (c t))

theorem tick_nonneg (i : Fin r) : 0 ≤ tick i := by
  intro y; change 0 ≤ if y = i then (1:ℤ) else 0;split <;> decide

omit [Fintype T] in
theorem left_cost (D : Diagram V B T) (i : Fin r) (P : D.Path → Wire n r) :
    (∑ b, pairs (left (D := D) P b) i) ≤ ∑ j, (tick i + tick (P j).a) := by
  rw [Fintype.sum_sum_type]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg (fun _ _ => add_nonneg (tick_nonneg _) (tick_nonneg _))
  · exact (Fintype.sum_sigma fun e : D.Link => tick i + tick (P (.inr e)).a).symm.le

theorem right_cost (D : Diagram V B T) (i : Fin r) (P : D.Path → Wire n r)
    (c : T → Fin r) (y : Fin r) :
    (∑ t, due (right (D := D) P t) i (c t)) y =
      (∑ _t : T, tick i y) + 2 * (∑ j, tick (P j).a y) +
        ∑ t, ((D.atRight t).card:ℤ)*tick (c t) y := by
  have z : (∑ t, ∑ j : ↥(D.atRight t), tick (P j).a y) = ∑ j, tick (P j).a y :=
    fibre_sum D.finish (fun j => tick (P j).a y)
  simp only [due,pairs,right,Finset.sum_apply,Pi.add_apply,sum_add_distrib]
  rw [z]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  ring

theorem bill (a : Supports D s) (i : Fin r) (P : D.Path → Wire n r)
    (c : T → Fin r) (y : Fin r) :
    D.cost i P c y ≤ 1027 * D.tally i P c y := by
  have p : (∑ t, ((D.atRight t).card:ℤ)*tick (c t) y) ≤ 1027*(∑ t, tick (c t) y) := by
    rw [mul_sum]
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast incoming a t) (tick_nonneg _ _)
  have z := left_cost D i P y
  simp only [Finset.sum_apply,Pi.add_apply,sum_add_distrib] at z
  have u : 0 ≤ ∑ j, tick (P j).a y := sum_nonneg fun _ _ => tick_nonneg _ _
  have v : 0 ≤ ∑ _j : D.Path, tick i y := sum_nonneg fun _ _ => tick_nonneg _ _
  have w : 0 ≤ ∑ _t : T, tick i y := sum_nonneg fun _ _ => tick_nonneg _ _
  rw [cost,Pi.add_apply,right_cost,tally]
  simp only [Finset.sum_apply,Pi.add_apply,sum_add_distrib] at *
  linarith only [p,z,u,v,w]

end Diagram

end
end Designs.Resolvable.Network
