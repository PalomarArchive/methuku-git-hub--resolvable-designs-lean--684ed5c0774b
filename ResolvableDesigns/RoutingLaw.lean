module

public import ResolvableDesigns.VerticalFlow
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}
variable {A B : I → V} {w u : I → ℤ} {d : ℤ}
variable {a b : I → Bool × V}

structure Routes (G : Graph V E) (m : ℕ) (A B : I → V) (w : I → ℤ) (d : ℤ)
    (P : I → E → ℤ) : Prop where
  net : ∀ i x, G.div (P i) x = w i*(unit (A i) x-unit (B i) x)
  length : ∀ i, ∑ e, |P i e| ≤ 2*m*w i
  cost : ∀ e, ∑ i, |P i e| ≤ 4*d

def RoutingLaw (G : Graph V E) (m : ℕ) :=
  ∀ {I : Type} [Fintype I] (A B : I → V) (w : I → ℤ) (d : ℤ), Traffic A B w d →
    ∃ P, Routes G m A B w d P

theorem RoutingLaw.double (r : RoutingLaw G m) : RoutingLaw (layers G) (m+1) := by
  intro I _ a b w d t
  obtain ⟨u,v,e,l,h⟩ := t.project.divide
  obtain ⟨P,p⟩ := r _ _ _ _ l
  obtain ⟨Q,q⟩ := r _ _ _ _ h
  let z := fun i => vertical (a i) (b i) (u i) (v i)
  refine ⟨fun i => stack (P i) (Q i) (z i),?_,?_,?_⟩
  · rintro i ⟨_|_,x⟩
    · rw [lower,p.net,← e i]
      simp only [z,vertical,Function.comp_apply,mul_sub,← turn_lower]
      omega
    · rw [upper,q.net,← e i]
      simp only [z,vertical,Function.comp_apply,mul_sub,← turn_upper]
      omega
  · intro i
    rw [magnitude,Nat.cast_succ,← e i]
    have a₁ : ∑ x, |z i x| ≤ 2*(u i+v i) := vertical_size _ _ (l.1 i) (h.1 i)
    linarith only [p.length i,q.length i,a₁]
  · rintro (i|i|x)
    · exact p.cost i
    · exact q.cost i
    · exact vertical_load t e l.1 h.1 x

def singleton : Graph Unit Empty := ⟨Empty.elim,Empty.elim⟩

theorem singleton_route : RoutingLaw singleton 0 := by
  intro I _ a b w d t
  refine ⟨fun _ _ => 0,?_,?_,fun i => Empty.elim i⟩
  · intro i x
    simp [Graph.div,unit]
  · simp

end
end Designs.Resolvable.Routing
