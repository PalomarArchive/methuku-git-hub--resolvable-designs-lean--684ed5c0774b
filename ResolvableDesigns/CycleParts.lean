module

public import ResolvableDesigns.ParallelLayers
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}
variable {x y : V} {p q h : E → ℤ} {z : V → ℤ} {u : E ⊕ E ⊕ V → ℤ}
variable {P Q : V → E → ℤ}

structure Parts (G : Graph V E) (m : ℕ) (c : ℤ) (f : E → ℤ) (P : V → E → ℤ) : Prop where
  closed : ∀ x y, G.div (P x) y = 0
  localize : ∀ x i, ¬ Near G x (G.start i) → P x i = 0
  size : ∀ x i, |P x i| ≤ 2*m*c
  sum : ∀ i, ∑ x, P x i = f i

def CycleLaw (G : Graph V E) (m : ℕ) :=
  ∀ f : E → ℤ, ∀ c : ℤ, 0 ≤ c → (∀ i, |f i| ≤ c) → (∀ v, G.div f v = 0) →
    ∃ P, Parts G m c f P

def combine (G : Graph V E) (P Q : V → E → ℤ) (h : E → ℤ) :
    Bool × V → E ⊕ E ⊕ V → ℤ
  | (false,x) => stack (fun i => P x i + outgoing G h x i) (fun i => 0-outgoing G h x i)
      (fun y => -G.div (outgoing G h x) y)
  | (true,x) => stack (fun _ => 0) (Q x) (fun _ => 0)

theorem Parts.closed_combine (p₁ : Parts G m c p P) (q₁ : Parts G m c q Q) (h : E → ℤ) :
    ∀ a b, (layers G).div (combine G P Q h a) b = 0 := by
  rintro ⟨_|_,x⟩ ⟨_|_,y⟩
  · rw [combine,lower,Graph.div_add,p₁.closed];omega
  · rw [combine,upper,Graph.div_sub]
    simp [Graph.div]
  · rw [combine,lower]
    simp [Graph.div]
  · rw [combine,upper,q₁.closed,sub_zero]

theorem Parts.support_combine (p₁ : Parts G m c p P) (q₁ : Parts G m c q Q) (h : E → ℤ) :
    ∀ a i, ¬Near (layers G) a ((layers G).start i) → combine G P Q h a i = 0 := by
  rintro ⟨_|_,x⟩ (i|i|y) n
  · have v : ¬Near G x (G.start i) := fun z => n (z.up false)
    have w : G.start i ≠ x := fun e => v (Or.inl e.symm)
    simp [combine,stack,outgoing,w,p₁.localize x i v]
  · have w : G.start i ≠ x := by
      rintro r
      subst x
      exact n (Or.inr ⟨.inr (.inr (G.start i)),rfl,rfl⟩)
    simp [combine,stack,outgoing,w]
  · have v : ¬Near G x y := fun z => n (z.up false)
    simp [combine,stack,support v]
  · rfl
  · exact q₁.localize x i (fun z => n (z.up true))
  · rfl

end
end Designs.Resolvable.Routing
