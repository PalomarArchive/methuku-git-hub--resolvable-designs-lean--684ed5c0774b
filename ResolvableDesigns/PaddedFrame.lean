module

public import ResolvableDesigns.LiftPositions
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {U V W E : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype E]
  {G : Graph V E} {m : ℕ} {w : V × V → ℤ} {d : ℤ}
  {D : Frame V V} {P : U × W → V → V → ℤ}

def allowance (m : ℕ) (d : ℤ) : ℤ := charge m d + 1048577*d

/-- Include a separate unit for each marked cell. This will pay for
the choice on that cell itself in addition to any rectangles using it. -/
structure Padded (w : V × V → ℤ) (D : Frame (V × U) (V × W)) (c : ℤ) : Prop where
  row : ∀ x b, ∑ y, (D.fee x (y,b) + w (x.1,y)) ≤ c
  col : ∀ y a, ∑ x, (D.fee (x,a) y + w (x,y.1)) ≤ c
  near : ∀ y, (partners D y).card ≤ 1025 * Fintype.card V
  universal : ∀ K, Balanced K → Bounded 1 K → OnGroups K w → Renders D K

theorem padded_frame (U W : Type) [Fintype U] [Fintype W]
    (g : Cube G m) (t : Traffic Prod.fst Prod.snd w d) (p : 0 ≤ d) :
    ∃ D : Frame (V × U) (V × W), Padded w D (allowance m d) := by
  obtain ⟨D,r,c,s⟩ := group_frame g t p
  obtain ⟨F,H,f,h⟩ := mixed (U := U) (W := W) w
  let D₀ := positions D U W
  let D₁ := append D₀ (assemble F)
  let D₂ := append D₁ (assemble H)
  have bound (x : V × U) (y : V × W) :
      D₂.fee x y + w (x.1,y.1) ≤ D.fee x.1 y.1 + 1048577 * w (x.1,y.1) := by
    unfold D₂ D₁ D₀
    rw [append_fee,append_fee,lift_fee]
    linarith only [f.cheap t.1 x y,h.cheap t.1 x y]
  refine ⟨D₂,?_,?_,?_,?_⟩
  · intro x b
    apply (sum_le_sum (s := univ) (fun y _ => bound x (y,b))).trans
    simp only [sum_add_distrib,← mul_sum]
    exact add_le_add (r _) (mul_le_mul_of_nonneg_left (row_traffic t x.1) (by decide))
  · intro y a
    apply (sum_le_sum (s := univ) (fun x _ => bound (x,a) y)).trans
    simp only [sum_add_distrib,← mul_sum]
    exact add_le_add (c _) (mul_le_mul_of_nonneg_left (col_traffic t y.1) (by decide))
  · intro y
    have l := (few_append D₀ (assemble F) y).trans
      (Nat.add_le_add (lift_partners D y) (few_union y fun v => (f v).few y))
    apply (few_append D₁ (assemble H) y).trans
    apply (Nat.add_le_add l (few_union y (fun v => (h v).few y))).trans
    omega
  · intro K z b j
    obtain ⟨P,L,N,a,l,n,q,e,u,v,k⟩ := decompose z b j
    exact (((lift_works (fun i => s (P i) (a i))).append (f.works u l q)).append
      (h.works v n e)).eq fun x y => (k x y).symm

end
end Designs.Resolvable.Rectangles
