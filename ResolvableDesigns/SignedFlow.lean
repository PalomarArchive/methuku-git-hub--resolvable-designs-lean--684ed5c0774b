module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E]

/-- Signed flows on a finite oriented multigraph. Loops have no effect. -/
structure Graph (V E : Type) where
  start : E → V
  stop : E → V

def unit (x : V) (v : V) : ℤ := if v = x then 1 else 0

namespace Graph
variable {G : Graph V E} {s : Finset V} {x y v : V} {i : E} {f g l u : E → ℤ} {b : V → ℤ}

def edge (G : Graph V E) (i : E) (v : V) : ℤ := unit (G.start i) v - unit (G.stop i) v

def div (G : Graph V E) (f : E → ℤ) (v : V) := ∑ i, f i * G.edge i v

def Inside (l u f : E → ℤ) := ∀ i, l i ≤ f i ∧ f i ≤ u i

def cut (G : Graph V E) (l u : E → ℤ) (s : Finset V) :=
  ∑ i, if G.start i ∈ s then (if G.stop i ∈ s then 0 else u i)
    else (if G.stop i ∈ s then -l i else 0)

def Covers (G : Graph V E) (l u : E → ℤ) (b : V → ℤ) :=
  ∀ s : Finset V, ∑ v ∈ s, b v ≤ G.cut l u s

omit [Fintype E] in
theorem edge_sum (G : Graph V E) (i : E) (s : Finset V) :
    ∑ v ∈ s, G.edge i v = (if G.start i ∈ s then 1 else 0) -
      (if G.stop i ∈ s then 1 else 0) := by
  simp [edge,unit,sum_sub_distrib,sum_ite_eq']

theorem net (G : Graph V E) (f : E → ℤ) (s : Finset V) :
    ∑ v ∈ s, G.div f v =
    ∑ i, f i * ((if G.start i ∈ s then 1 else 0) -
      (if G.stop i ∈ s then 1 else 0)) := by
  simp only [div]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum,edge_sum]

theorem total [Fintype V] (G : Graph V E) (f : E → ℤ) : ∑ v, G.div f v = 0 := by
  rw [net];simp

theorem covers (G : Graph V E) (a : Inside l u f) : G.Covers l u (G.div f) := by
  intro s
  rw [net,cut]
  apply sum_le_sum
  intro i _
  have := a i
  split_ifs <;> omega

theorem div_add (G : Graph V E) (f g : E → ℤ) (v : V) :
    G.div (fun i => f i + g i) v = G.div f v + G.div g v := by
  simp [div,add_mul,sum_add_distrib]

theorem div_sub (G : Graph V E) (f g : E → ℤ) (v : V) :
    G.div (fun i => f i - g i) v = G.div f v - G.div g v := by
  simp [div,sub_mul,sum_sub_distrib]

theorem div_mul (G : Graph V E) (f : E → ℤ) (a : ℤ) (v : V) :
    G.div (fun i => a * f i) v = a * G.div f v := by
  simp [div,mul_sum,mul_assoc]

def bump (f : E → ℤ) (i : E) (a : ℤ) := fun j => f j + if j = i then a else 0

theorem div_bump (G : Graph V E) (f : E → ℤ) (i : E) (a : ℤ) (v : V) :
    G.div (bump f i a) v = G.div f v + a * G.edge i v := by
  simp [bump,div,add_mul,sum_add_distrib,ite_mul,sum_ite_eq']

end Graph

end
end Designs.Resolvable.Routing
