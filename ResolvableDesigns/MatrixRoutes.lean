module

public import ResolvableDesigns.CubeLaw
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}
variable {M : V → V → ℤ} {P : V × V → E → ℤ} {w : V × V → ℤ}
  {x y : V} {d : ℤ} {j : E}

def routed (P : V × V → E → ℤ) (M : V → V → ℤ) (y : V) (j : E) :=
  ∑ x, M x y*P (x,y) j

def cap (P : V × V → E → ℤ) (y : V) (j : E) := ∑ x, |P (x,y) j|

def total (P : V × V → E → ℤ) (M : V → V → ℤ) (j : E) := ∑ y, routed P M y j

def Fits (M : V → V → ℤ) (w : V × V → ℤ) :=
  Balanced M ∧ Bounded 1 M ∧ ∀ x y, M x y*w (x,y) = M x y

omit [Fintype E] in
theorem Fits.bound (h : Fits M w) (P : V × V → E → ℤ) (y : V) (j : E) :
    |routed P M y j| ≤ cap P y j := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (h.2.1 x y))

theorem Routes.matrix (r : Routes G m Prod.fst Prod.snd w d P) (h : Fits M w) (x y : V) :
    G.div (routed P M y) x = M x y := by
  have e (v : V) : G.div (fun j => M v y*P (v,y) j) x =
      M v y*unit v x - M v y*unit y x := by
    rw [Graph.div_mul,r.net,← mul_assoc,h.2.2,mul_sub]
  unfold routed
  rw [Graph.sum_div (f := fun v j => M v y*P (v,y) j),sum_congr rfl (fun v _ => e v),
    sum_sub_distrib,← sum_mul,h.1.2]
  simp [unit,mul_ite,sum_ite_eq]

theorem Routes.closed (r : Routes G m Prod.fst Prod.snd w d P) (h : Fits M w) (x : V) :
    G.div (total P M) x = 0 := by
  unfold total
  rw [Graph.sum_div,sum_congr rfl (fun y _ => r.matrix h x y),h.1.1]

theorem Routes.edge_cap (r : Routes G m Prod.fst Prod.snd w d P) (j : E) :
    ∑ y, cap P y j ≤ 4*d := by
  have e := r.cost j
  rw [Fintype.sum_prod_type,sum_comm] at e
  exact e

theorem Routes.col_cap (r : Routes G m Prod.fst Prod.snd w d P)
    (t : Traffic Prod.fst Prod.snd w d) (y : V) :
    ∑ j, cap P y j ≤ 2*m*d := by
  have l := t.2.2 y
  rw [load,Fintype.sum_prod_type] at l
  simp [unit,mul_ite,sum_ite_eq] at l
  unfold cap
  rw [sum_comm]
  apply (sum_le_sum fun x _ => r.length (x,y)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left l (by positivity)

theorem Routes.amount (r : Routes G m Prod.fst Prod.snd w d P) (h : Fits M w) (j : E) :
    |total P M j| ≤ 4*d :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => h.bound P y j).trans (r.edge_cap j))

end
end Designs.Resolvable.Routing
