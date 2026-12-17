module

public import ResolvableDesigns.ExpandFlow
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype E] [Fintype F]
  {M A : U → V → ℤ} {c : ℤ} {C : U → V → ℤ}
variable {G : Graph U E} {H : Graph V F}

theorem Balanced.row_routes (z : Balanced M) (s : Bounded c M) (p : 0 ≤ c)
    (e : H.Expands) :
    ∃ f : U → F → ℤ, Bounded c f ∧ (∀ x, H.div (f x) = M x) ∧
      ∀ y, H.div (fun j => ∑ x, f x j) y = 0 := by
  choose f w h using fun x => e.route p (z.1 x) (s x)
  refine ⟨f,w,h,?_⟩
  intro y
  rw [Graph.sum_div]
  exact (sum_congr rfl (fun x _ => congrFun (h x) y)).trans (z.2 y)

omit [Fintype V] in
theorem sum_range (s : Bounded c M) (y : V) :
    -((Fintype.card U:ℤ)*c) ≤ ∑ x, M x y ∧ ∑ x, M x y ≤ (Fintype.card U:ℤ)*c := by
  have a := (sum_le_sum (s := univ) fun x _ => (s x y).1)
  have b := (sum_le_sum (s := univ) fun x _ => (s x y).2)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_neg] at a b
  exact ⟨a,b⟩

theorem Balanced.route (z : Balanced M) (s : Bounded c M) (p : 0 ≤ c)
    (e : H.Expands) :
    ∃ f : U → F → ℤ, Bounded (2*c) f ∧ (∀ x, H.div (f x) = M x) ∧
      ∀ j, ∑ x, f x j = 0 := by
  obtain ⟨f,w,d,a⟩ := z.row_routes s p e
  obtain ⟨g,l,m,v⟩ := Graph.split_layers (G := H) (b := fun _ => 0)
    (C := fun _ => c) (f := fun j => ∑ x, f x j) U (sum_range w)
    (fun y => (a y).trans (mul_zero _).symm)
  refine ⟨fun x j => f x j - g x j,?_,?_,?_⟩
  · intro x j
    have := w x j
    have := l x j
    dsimp only
    omega
  · intro x
    funext y
    rw [Graph.div_sub,d,m,sub_zero]
  · intro j
    rw [sum_sub_distrib,v,sub_self]

/-- The fixed rectangles are products of one edge on each side.
Their signed coefficients have magnitude at most twice the entry bound. -/
theorem Balanced.full_product (z : Balanced M) (s : Bounded c M) (p : 0 ≤ c)
    (a : G.Expands) (b : H.Expands) :
    ∃ w : E → F → ℤ, Bounded (2*c) w ∧ ∀ x y,
      M x y = ∑ j, ∑ i, w i j * G.edge i x * H.edge j y := by
  obtain ⟨f,v,u,t⟩ := z.route s p b
  choose w l h using fun j => a.route (by omega : 0 ≤ 2*c) (t j) (fun x => v x j)
  refine ⟨fun i j => w j i,fun i j => l j i,?_⟩
  intro x y
  rw [← u x,Graph.div]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  exact congrArg (· * H.edge j y) (congrFun (h j) x).symm

end
end Designs.Resolvable.Routing
