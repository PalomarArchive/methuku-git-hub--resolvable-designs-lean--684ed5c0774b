module

public import ResolvableDesigns.GroupRectangles
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype E] [Fintype F]
  {M A : U → V → ℤ} {c : ℤ} {C : U → V → ℤ}
variable {W Z : Type} [Fintype W] [Fintype Z]

/-- Redistribute the entries of a block of total zero. Dividing each
row sum equally over its columns has the correct margins. The flow
rounding theorem makes all entries integral. -/
theorem blend (s : Bounded c M) (z : ∑ x, ∑ y, M x y = 0) :
    ∃ B : U → V → ℤ, Bounded c B ∧ (∀ x, ∑ y, B x y = ∑ y, M x y) ∧
      ∀ y, ∑ x, B x y = 0 := by
  rcases isEmpty_or_nonempty V with v|v
  · exact ⟨M,s,fun _ => rfl,fun i => isEmptyElim i⟩
  let L := fun x (_ : V) => ∑ y, M x y
  let b : U ⊕ V → ℤ := Sum.elim (fun x => ∑ y, M x y) (fun _ => 0)
  have e (i) : (bipartite U V).div (Function.uncurry L) i = Fintype.card V*b i := by
    cases i with
    | inl x => rw [row_div];simp [L,b]
    | inr y => rw [col_div];simp [L,b,z]
  have p : 0 < (Fintype.card V:ℤ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have a (i : U × V) :
      (Fintype.card V:ℤ)*(-c) ≤ Function.uncurry L i ∧
        Function.uncurry L i ≤ (Fintype.card V:ℤ)*c := by
    have w := sum_range (M := fun y x => M x y) (c := c) (fun y x => s x y) i.1
    rw [mul_neg]
    exact w
  obtain ⟨g,h,d⟩ := Graph.round_flow (l := fun _ => -c) (u := fun _ => c) p a e
  refine ⟨fun x y => g (x,y),fun x y => h (x,y),?_,?_⟩
  · intro x
    exact (row_div (fun x y => g (x,y)) x).symm.trans (congrFun d (.inl x))
  · intro y
    exact neg_eq_zero.mp ((col_div (fun x y => g (x,y)) y).symm.trans (congrFun d (.inr y)))

theorem blend_zero (s : Bounded c M) (z : ∑ x, ∑ y, M x y = 0) :
    ∃ B : U → V → ℤ, Bounded c B ∧ (∀ x, ∑ y, B x y = ∑ y, M x y) ∧
      (∀ y, ∑ x, B x y = 0) ∧ ((∀ x y, M x y = 0) → ∀ x y, B x y = 0) := by
  by_cases l : ∀ x y, M x y = 0
  · exact ⟨M,s,fun _ => rfl,by simp [l],fun _ => l⟩
  obtain ⟨B,a,b,d⟩ := blend s z
  exact ⟨B,a,b,d,fun g => (l g).elim⟩

end
end Designs.Resolvable.Routing
