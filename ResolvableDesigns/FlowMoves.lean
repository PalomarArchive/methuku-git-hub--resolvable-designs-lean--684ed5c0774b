module

public import ResolvableDesigns.SignedFlow
import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace Designs.Resolvable.Routing.Graph
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E]
variable {G : Graph V E} {s : Finset V} {x y v : V} {i : E} {f g l u : E → ℤ} {b : V → ℤ}

/-- For each point y of s one can move a unit of divergence from y
to x while changing only the edges internal to s. -/
def Reach (G : Graph V E) (l u f : E → ℤ) (x : V) (s : Finset V) :=
  ∀ y ∈ s, ∃ g, Inside l u g ∧
    (∀ i, g i ≠ f i → G.start i ∈ s ∧ G.stop i ∈ s) ∧
    ∀ v, G.div g v = G.div f v + unit x v - unit y v

theorem begin_reach (G : Graph V E) (a : Inside l u f) (x : V) :
    G.Reach l u f x {x} := by
  intro y h
  obtain rfl := mem_singleton.mp h
  exact ⟨f,a,fun _ ne => (ne rfl).elim,fun _ => by omega⟩

theorem Reach.more (h : G.Reach l u f x s)
    (m : y ∈ s) {z : V} (hz : z ∉ s) {a : ℤ}
    (step : (G.start i = y ∧ G.stop i = z ∧ a = 1 ∧ f i < u i) ∨
      (G.stop i = y ∧ G.start i = z ∧ a = -1 ∧ l i < f i)) :
    G.Reach l u f x (insert z s) := by
  intro w p
  rcases mem_insert.mp p with rfl|o
  · obtain ⟨g,e,sub,v⟩ := h y m
    have eq : g i = f i := by
      by_contra ne
      obtain ⟨p,q⟩ := sub i ne
      rcases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> contradiction
    refine ⟨bump g i a,?_,?_,?_⟩
    · intro j
      by_cases c : j = i
      · subst j
        have l := e i
        simp only [bump,ite_true]
        rcases step with ⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩ <;> omega
      simpa [bump,c] using e j
    · intro j c
      by_cases t : j = i
      · subst j
        rcases step with ⟨a,b,_⟩|⟨a,b,_⟩ <;> simp [a,b,m]
      have l := sub j (by simpa [bump,t] using c)
      exact ⟨mem_insert_of_mem l.1,mem_insert_of_mem l.2⟩
    · intro j
      rw [div_bump,v,edge]
      rcases step with ⟨a,b,rfl,_⟩|⟨a,b,rfl,_⟩ <;> rw [a,b] <;> omega
  · obtain ⟨g,e,sub,v⟩ := h w o
    exact ⟨g,e,fun i n => ⟨mem_insert_of_mem (sub i n).1,mem_insert_of_mem (sub i n).2⟩,v⟩

end
end Designs.Resolvable.Routing.Graph
