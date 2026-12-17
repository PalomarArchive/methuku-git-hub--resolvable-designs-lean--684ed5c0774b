module

public import ResolvableDesigns.CubeLoad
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
variable {Q : V → E → ℤ}

theorem Parts.coefficient (h : Fits M w) (a : Parts G m (4*d) (total P M) Q) (y : V) (i : E) :
    |routed P M y i - Q y i| ≤ budget G P m d y i := by
  apply (abs_sub _ _).trans
  apply add_le_add (h.bound P _ _)
  split
  · exact a.size _ _
  · next z => rw [a.localize _ _ z,abs_zero]

/-- A zero total on each edge allows us to subtract the same fixed
column from every occurrence of that edge. -/
theorem anchor (G : Graph V E) (f : V → E → ℤ) (s : ∀ j, ∑ v, f v j = 0)
    (x y : V) : G.div (f y) x =
      ∑ i, ∑ v, f v i * G.edge i x * (unit v y - unit (G.start i) y) := by
  apply sum_congr rfl
  intro i _
  simp only [mul_sub,sum_sub_distrib,← sum_mul,s,zero_mul,sub_zero]
  simp [unit,mul_ite,sum_ite_eq]

theorem Cube.represent (a : Cube G m) (r : Routes G m Prod.fst Prod.snd w d P) (p : 0 ≤ d)
    (h : Fits M w) :
    ∃ F : V → E → ℤ, (∀ y i, |F y i| ≤ budget G P m d y i) ∧
      ∀ x y, M x y =
        ∑ i, ∑ v, F v i * G.edge i x * (unit v y - unit (G.start i) y) := by
  obtain ⟨Q,q⟩ := a.cycles _ _ (by positivity : 0 ≤ 4*d) (r.amount h) (r.closed h)
  let f := fun y i => routed P M y i - Q y i
  have e (i) : ∑ y, f y i = 0 := by unfold f;rw [sum_sub_distrib,q.sum];exact sub_self _
  refine ⟨f,q.coefficient h,?_⟩
  intro x y
  rw [← anchor G f e]
  unfold f
  rw [Graph.div_sub,r.matrix h,q.closed,sub_zero]

/-- A single nonnegative integer budget works for every balanced
signed matrix on the prescribed sparse set of positions. -/
theorem Cube.group_rectangles (a : Cube G m) (t : Traffic Prod.fst Prod.snd w d) (p : 0 ≤ d) :
    ∃ B : V → E → ℤ, (∀ y i, 0 ≤ B y i) ∧
    (∀ i, ∑ y, B y i ≤ 4*d+(m+1:ℤ)*(2*m*(4*d))) ∧
    (∀ y, ∑ i, B y i ≤ 2*m*d+(m+1:ℤ)*m*(2*m*(4*d))) ∧
    ∀ M, Fits M w → ∃ F : V → E → ℤ, (∀ y i, |F y i| ≤ B y i) ∧
      ∀ x y, M x y = ∑ i, ∑ v, F v i * G.edge i x * (unit v y - unit (G.start i) y) := by
  obtain ⟨P,r⟩ := a.route _ _ w d t
  refine ⟨budget G P m d,?_,a.edge_budget r p,a.col_budget r p t,fun _ => a.represent r p⟩
  intro y i
  apply add_nonneg (sum_nonneg (fun _ _ => abs_nonneg _))
  split <;> positivity

end
end Designs.Resolvable.Routing
