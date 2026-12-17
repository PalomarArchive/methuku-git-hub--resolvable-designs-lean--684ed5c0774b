module

public import ResolvableDesigns.AmbientFlow
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}
variable {A B : I → V} {w u : I → ℤ} {d : ℤ}

/-- The load on a vertex as a source or as a destination. -/
def load (A : I → V) (w : I → ℤ) (x : V) := ∑ i, w i * unit (A i) x

def Traffic (A B : I → V) (w : I → ℤ) (d : ℤ) :=
  (∀ i, 0 ≤ w i) ∧ (∀ x, load A w x ≤ d) ∧ ∀ x, load B w x ≤ d

def incidence (A B : I → V) : Graph (V ⊕ V) I :=
  ⟨fun i => .inl (A i),fun i => .inr (B i)⟩

omit [Fintype V] in
theorem source (A B : I → V) (w : I → ℤ) (x : V) :
    (incidence A B).div w (.inl x) = load A w x := by
  simp [Graph.div,incidence,Graph.edge,load,unit]

omit [Fintype V] in
theorem sink (A B : I → V) (w : I → ℤ) (x : V) :
    (incidence A B).div w (.inr x) = -load B w x := by
  simp [Graph.div,incidence,Graph.edge,load,unit,sum_neg_distrib]

omit [Fintype V] in
theorem load_pos (A : I → V) (z : ∀ i, 0 ≤ w i) (x : V) : 0 ≤ load A w x :=
  sum_nonneg fun i _ => mul_nonneg (z i) (by unfold unit;split <;> omega)

theorem Traffic.divide (z : Traffic A B w (2*d)) :
    ∃ u v : I → ℤ, (∀ i, u i+v i = w i) ∧ Traffic A B u d ∧ Traffic A B v d := by
  have h (y : V ⊕ V) :
      -(2*d) ≤ (incidence A B).div w y ∧ (incidence A B).div w y ≤ 2*d := by
    cases y with
    | inl x =>
      rw [source]
      have := load_pos A z.1 x
      have := z.2.1 x
      omega
    | inr x =>
      rw [sink]
      have := load_pos B z.1 x
      have := z.2.2 x
      omega
  obtain ⟨u,a,b,c⟩ := Graph.bisect z.1 h
  refine ⟨u,fun i => w i-u i,fun _ => by simp,⟨fun i => (a i).1,?_,?_⟩,
    fun i => sub_nonneg.mpr (a i).2,?_,?_⟩
  · intro x;rw [← source A B];exact (b _).2
  · intro x
    have l := (b (.inr x)).1
    rw [sink] at l
    omega
  · intro x;rw [← source A B];exact (c _).2
  · intro x
    have l := (c (.inr x)).1
    rw [sink] at l
    omega

end
end Designs.Resolvable.Routing
