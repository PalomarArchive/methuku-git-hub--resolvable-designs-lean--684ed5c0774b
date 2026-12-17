module

public import ResolvableDesigns.SplitFlows
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype E] [Fintype F]
  {M A : U → V → ℤ} {c : ℤ} {C : U → V → ℤ}

def Balanced (M : U → V → ℤ) :=
  (∀ x, ∑ y, M x y = 0) ∧ (∀ y, ∑ x, M x y = 0)

def Bounded (c : ℤ) (M : U → V → ℤ) := ∀ x y, -c ≤ M x y ∧ M x y ≤ c

def bipartite (U V : Type) : Graph (U ⊕ V) (U × V) :=
  ⟨fun i => .inl i.1,fun i => .inr i.2⟩

theorem row_div (M : U → V → ℤ) (x : U) :
    (bipartite U V).div (Function.uncurry M) (.inl x) = ∑ y, M x y := by
  rw [Graph.div,Fintype.sum_prod_type]
  simp [bipartite,Graph.edge,unit,Function.uncurry,mul_ite,sum_ite_eq,sum_ite_irrel]

theorem col_div (M : U → V → ℤ) (y : V) :
    (bipartite U V).div (Function.uncurry M) (.inr y) = -(∑ x, M x y) := by
  rw [Graph.div,Fintype.sum_prod_type]
  simp [bipartite,Graph.edge,unit,Function.uncurry,mul_ite,sum_ite_eq,sum_neg_distrib]

theorem Balanced.zero (h : Balanced M) (v : U ⊕ V) :
    (bipartite U V).div (Function.uncurry M) v = 0 := by
  cases v with
  | inl x => exact (row_div M x).trans (h.1 x)
  | inr y => rw [col_div,h.2,neg_zero]

theorem balanced_of_zero {f : U × V → ℤ} (z : (bipartite U V).div f = fun _ => 0) :
    Balanced (fun x y => f (x,y)) := by
  constructor
  · intro x
    exact (row_div (fun x y => f (x,y)) x).symm.trans (congrFun z _)
  · intro y
    have v := (col_div (fun x y => f (x,y)) y).symm.trans (congrFun z _)
    exact neg_eq_zero.mp v

theorem Balanced.split (h : Balanced M) (I : Type) [Fintype I]
    (s : ∀ x y, -((Fintype.card I:ℤ)*C x y) ≤ M x y ∧ M x y ≤ (Fintype.card I:ℤ)*C x y) :
    ∃ P : I → U → V → ℤ, (∀ i, Balanced (P i)) ∧
      (∀ i x y, -C x y ≤ P i x y ∧ P i x y ≤ C x y) ∧
      ∀ x y, ∑ i, P i x y = M x y := by
  obtain ⟨z,g,d,t⟩ := Graph.split_layers (G := bipartite U V) (f := Function.uncurry M)
    (b := fun _ => 0) (C := Function.uncurry C) I
    (fun i => s i.1 i.2) (fun x => (h.zero x).trans (mul_zero _).symm)
  exact ⟨fun i x y => z i (x,y),fun i => balanced_of_zero (d i),fun i x y => g i (x,y),
    fun x y => t (x,y)⟩

end
end Designs.Resolvable.Routing
