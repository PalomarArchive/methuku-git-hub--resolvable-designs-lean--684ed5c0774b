module

public import ResolvableDesigns.CubeFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {m : ℕ}
  {B : V → E → ℤ} {w : V × V → ℤ} {d : ℤ}

def charge (m : ℕ) (d : ℤ) : ℤ := 40 * (m+1:ℤ)^3 * d

theorem group_frame (g : Cube G m) (t : Traffic Prod.fst Prod.snd w d) (p : 0 ≤ d) :
    ∃ D : Frame V V, (∀ x, ∑ y, D.fee x y ≤ charge m d) ∧
      (∀ y, ∑ x, D.fee x y ≤ charge m d) ∧
      ∀ M, Fits M w → Renders D M := by
  obtain ⟨B,a,l,u,r⟩ := g.group_rectangles t p
  have c : 0 ≤ 4*d+(m+1:ℤ)*(2*m*(4*d)) := by positivity
  have h : 2*((m:ℤ)*(4*d+(m+1:ℤ)*(2*m*(4*d))) +
      (2*m*d+(m+1:ℤ)*m*(2*m*(4*d)))) ≤ charge m d := by
    unfold charge
    linarith [show 0 ≤ (m:ℤ)^3*d by positivity,show 0 ≤ (m:ℤ)^2*d by positivity,
      show 0 ≤ (m:ℤ)*d by positivity]
  refine ⟨cubeList G B a,?_,fun x => (cube_col g.degree a l c x (u x)).trans h,?_⟩
  · intro x
    apply (cube_row g.degree a l c x).trans
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by decide)) h
  · intro M z
    obtain ⟨F,b,k⟩ := r _ z
    refine ⟨fun e => F e.2 e.1,fun e => b _ _,?_⟩
    intro x y
    dsimp only [cubeList]
    rw [Fintype.sum_prod_type,k x y]
    exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => (mul_assoc _ _ _).symm

omit [Fintype E] in
theorem row_traffic (t : Traffic Prod.fst Prod.snd w d) (x : V) :
    ∑ y, w (x,y) ≤ d := by
  have s := t.2.1 x
  rw [load,Fintype.sum_prod_type,sum_eq_single x] at s
  · simpa [unit] using s
  · intro y _ e; simp [unit,Ne.symm e]
  · simp

omit [Fintype E] in
theorem col_traffic (t : Traffic Prod.fst Prod.snd w d) (y : V) :
    ∑ x, w (x,y) ≤ d := by
  have s := t.2.2 y
  simpa [load,Fintype.sum_prod_type,unit,mul_ite] using s

end
end Designs.Resolvable.Rectangles
