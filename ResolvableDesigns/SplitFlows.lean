module

public import ResolvableDesigns.FlowRounding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing.Graph
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E]
variable {G : Graph V E} {s : Finset V} {x y v : V} {i : E} {f g l u : E → ℤ} {b : V → ℤ}
variable [Fintype V]
variable {a c : ℤ} {m : ℕ}
variable {C : E → ℤ}

theorem split_fin (size : ∀ i, -((m:ℤ)*C i) ≤ f i ∧ f i ≤ (m:ℤ)*C i)
    (e : ∀ x, G.div f x = m*b x) :
    ∃ g : Fin m → E → ℤ, (∀ j i, -C i ≤ g j i ∧ g j i ≤ C i) ∧
      (∀ j, G.div (g j) = b) ∧ ∀ i, ∑ j, g j i = f i := by
  induction m generalizing f with
  | zero =>
    refine ⟨fun _ _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    intro i
    have := size i
    simp at this ⊢
    omega
  | succ m ih =>
    obtain ⟨d,u,v,g⟩ := piece (by omega : (0:ℤ)< ↑(m+1:ℕ)) size e
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at g
    have a (x) : G.div (fun i => f i-d i) x = m*b x := by
      rw [div_sub,e,v,Nat.cast_succ]
      linarith
    obtain ⟨z,p,q,w⟩ := ih g a
    let G' : Fin (m+1) → E → ℤ := Fin.cons d z
    refine ⟨G',?_,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa [G'] using u
      | succ i => simpa [G'] using p i
    · intro j
      cases j using Fin.cases with
      | zero => simpa [G'] using v
      | succ i => simpa [G'] using q i
    · intro i
      rw [Fin.sum_univ_succ]
      simp only [G',Fin.cons_zero,Fin.cons_succ,w]
      omega

/-- Split a flow into bounded layers of equal divergence. An edge
can have its own capacity, including zero. -/
theorem split_layers (I : Type) [Fintype I]
    (size : ∀ i, -((Fintype.card I:ℤ)*C i) ≤ f i ∧ f i ≤ (Fintype.card I:ℤ)*C i)
    (e : ∀ x, G.div f x = Fintype.card I*b x) :
    ∃ g : I → E → ℤ, (∀ j i, -C i ≤ g j i ∧ g j i ≤ C i) ∧
      (∀ j, G.div (g j) = b) ∧ ∀ i, ∑ j, g j i = f i := by
  obtain ⟨g,l,p,q⟩ := split_fin size e
  let a := Fintype.equivFin I
  exact ⟨fun i => g (a i),fun j => l (a j),fun j => p (a j),fun i =>
    (Fintype.sum_equiv a _ (fun j => g j i) (fun _ => rfl)).trans (q i)⟩

end
end Designs.Resolvable.Routing.Graph
