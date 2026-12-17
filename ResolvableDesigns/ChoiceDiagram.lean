module

public import ResolvableDesigns.Connections

@[expose] public section
namespace Designs.Resolvable.Network
open Finset
open scoped Classical
noncomputable section

open Routing Rectangles
variable {V E Ω : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {s : Ω → V → Bool} {f : E → ℤ}
variable {B T : Type} [Fintype B] [Fintype T]

omit [Fintype V] [Fintype E] in
theorem available_iff (s : V → Bool) (t : Ticket V E) :
    available s t ↔ serves s Sum.inl t := by
  cases t <;> simp [available,serves]

/-- A linear number of nodes of bounded degree transmits any binary
word of fixed weight. The diagram is independent of the target word. -/
theorem diagram (h : Fixed s) (θ : Ω) :
    ∃ (B T : Type) (l : Fintype B) (r : Fintype T) (D : Diagram V B T),
      @Supports V Ω _ B T l r D s := by
  obtain ⟨G,g⟩ := Expansion.sparse_graph V
  obtain ⟨q,a,z,c,v⟩ := allocation h g θ
  let B := Σ i, Fin (q i)
  let T := Ticket V (Expansion.Edges V)
  let D : Diagram V B T := ⟨Sum.inl,fun b => options G b.1⟩
  refine ⟨B,T,inferInstance,inferInstance,D,Sum.inl_injective,sum_slots q z,?_,
    fun b => limited g b.1,?_,?_⟩
  · simp only [T,Ticket,Expansion.Edges,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
      Fintype.card_bool]
    omega
  · intro t
    convert slot_bound G q z t using 1
    congr 2
  · intro ω
    obtain ⟨u,m,k,t⟩ := lift_slots (a ω) (available (s ω)) q (v ω)
    refine ⟨u,m,fun b => ?_,fun y => (t y).trans (available_iff (s ω) y)⟩
    have e := c ω (u b)
    rw [k b] at e
    exact e

end
end Designs.Resolvable.Network
