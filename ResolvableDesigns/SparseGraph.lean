module

public import ResolvableDesigns.ExpandGraph

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype E] [Fintype F]
  {M A : U → V → ℤ} {c : ℤ} {C : U → V → ℤ}
variable {G : Graph U E} {H : Graph V F}

def Graph.atVertex (G : Graph U E) (x : U) :=
  univ.filter fun i => G.start i = x ∨ G.stop i = x

omit [Fintype U] in
theorem Graph.mem_vertex {i : E} {x : U} : i ∈ G.atVertex x ↔ G.start i = x ∨ G.stop i = x := by
  simp [Graph.atVertex]

structure Graph.Sparse (G : Graph U E) : Prop where
  exp : G.Expands
  deg : ∀ x, (G.atVertex x).card ≤ 256

namespace Expansion

theorem arc_degree (f : Trials V) (x : V) : ((graph f).atVertex x).card ≤ 256 := by
  let A : Finset (Fin 16 × Fin 8) := univ
  let b : Fin 16 × Fin 8 → Edges V := fun p => ((p.1,x),p.2)
  let c : Fin 16 × Fin 8 → Edges V := fun p => ((p.1,(f p.1).symm x),p.2)
  have sub : (graph f).atVertex x ⊆ A.image b ∪ A.image c := by
    rintro ⟨⟨i,y⟩,j⟩ h
    rcases Graph.mem_vertex.mp h with a|a
    · change y = x at a
      subst y
      exact mem_union_left _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
    · change f i y = x at a
      subst x
      exact mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,by simp [c]⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans ?_))
  simp [A,Fintype.card_prod]

theorem sparse_graph (V : Type) [Fintype V] : ∃ G : Graph V (Edges V), G.Sparse := by
  obtain ⟨f,v⟩ := witness V
  exact ⟨graph f,v.expands,arc_degree f⟩

end Expansion

end
end Designs.Resolvable.Routing
