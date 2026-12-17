module

public import ResolvableDesigns.ExpandTrial

@[expose] public section
namespace Designs.Resolvable.Routing.Expansion
open Finset
open scoped Classical
noncomputable section

open Greedy Omissions Sampling
variable {V : Type} [Fintype V] {S T A B : Finset V} {n s t : ℕ}
open Equiv
open Real
variable {f : Trials V}

abbrev Edges (V : Type) := (Fin 16 × V) × Fin 8

def arcs (f : Trials V) (S : Finset V) :=
  (univ : Finset (Fin 16 × V)).filter fun z => z.2 ∈ S ∧ f z.1 z.2 ∉ S

theorem broad.arcs (g : broad f) (S : Finset V) (h : 2*S.card ≤ Fintype.card V) :
    S.card ≤ (Expansion.arcs f S).card*8 := by
  by_contra! p
  have pos : 0 < S.card := by omega
  let A := Expansion.arcs f S
  let L := A.image fun z => f z.1 z.2
  have e : (S ∪ L).card ≤ S.card+S.card/8 := by
    have u : L.card ≤ (Expansion.arcs f S).card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨T,s,_,t⟩ := exists_subsuperset_card_eq (subset_univ _) e (by rw [card_univ];omega)
  apply g S pos h
  refine ⟨S,T,rfl,t,?_⟩
  intro i _ x w
  obtain ⟨v,r,rfl⟩ := mem_map.mp w
  by_cases u : f i v ∈ S
  · exact s (mem_union_left _ u)
  exact s (mem_union_right _ (mem_image.mpr
    ⟨(i,v),mem_filter.mpr ⟨mem_univ _,r,u⟩,rfl⟩))

def graph (f : Trials V) : Graph V (Edges V) :=
  ⟨fun i => i.1.2,fun i => f i.1.1 i.1.2⟩

theorem broad.cross (g : broad f) (S : Finset V) (h : 2*S.card ≤ Fintype.card V) :
    S.card ≤ ((graph f).crossing S).card := by
  have sub : Expansion.arcs f S ×ˢ (univ : Finset (Fin 8)) ⊆ (graph f).crossing S := by
    intro i t
    obtain ⟨a,b⟩ := (mem_filter.mp (mem_product.mp t).1).2
    exact mem_filter.mpr ⟨mem_univ _,fun e => b (e.mp a)⟩
  apply (g.arcs S h).trans
  simpa using card_le_card sub

theorem broad.expands (g : broad f) : (graph f).Expands := by
  intro S
  by_cases h : 2*S.card ≤ Fintype.card V
  · exact (min_le_left _ _).trans (g.cross S h)
  have p := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at p
  have w : (graph f).crossing (univ \ S) = (graph f).crossing S := by
    ext i
    simp [Graph.crossing];tauto
  exact (min_le_right _ _).trans ((g.cross _ (by omega)).trans_eq (congrArg card w))

end
end Designs.Resolvable.Routing.Expansion
