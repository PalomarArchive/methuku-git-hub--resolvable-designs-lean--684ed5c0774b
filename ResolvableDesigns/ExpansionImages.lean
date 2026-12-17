module

public import ResolvableDesigns.ExpansionBinomial
public import ResolvableDesigns.ColumnSample
import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace Designs.Resolvable.Routing.Expansion
open Finset
open scoped Classical
noncomputable section

open Greedy Omissions Sampling
variable {V : Type} [Fintype V] [DecidableEq V] {S T A B : Finset V} {n s t : ℕ}
open Equiv

def maps (S T : Finset V) :=
  (univ : Finset (Perm V)).filter fun e => S.map e.toEmbedding = T

omit [Fintype V] [DecidableEq V] in
theorem compose (e d : Perm V) (S : Finset V) :
    S.map (e.trans d).toEmbedding = (S.map e.toEmbedding).map d.toEmbedding := by
  rw [map_map];rfl

theorem equal_maps (S : Finset V) (h : A.card = B.card) :
    (maps S A).card = (maps S B).card := by
  obtain ⟨d,w⟩ := Perm.exists_map_finset_eq A B h
  have inv : B.map d.symm.toEmbedding = A := by rw [← w,← compose];simp
  refine card_bij' (fun e _ => e.trans d) (fun e _ => e.trans d.symm) ?_ ?_ ?_ ?_
  · intro e t
    exact mem_filter.mpr ⟨mem_univ _,by rw [compose,(mem_filter.mp t).2,w]⟩
  · intro e t
    exact mem_filter.mpr ⟨mem_univ _,by rw [compose,(mem_filter.mp t).2,inv]⟩
  · intro e _
    ext; simp
  · intro e _
    ext; simp

theorem image_count (S T : Finset V) :
    (univ.filter fun e : Perm V => S.map e.toEmbedding ⊆ T).card =
      T.card.choose S.card * (maps S S).card := by
  let X := T.powersetCard S.card
  have eq : (univ.filter fun e : Perm V => S.map e.toEmbedding ⊆ T) =
      X.biUnion (maps S) := by
    ext e
    simp [X,maps,mem_powersetCard]
  have z : (X : Set (Finset V)).PairwiseDisjoint (maps S) := by
    intro A _ B _ ne
    exact disjoint_left.mpr fun _ u v => ne ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2)
  rw [eq,card_biUnion z,sum_congr rfl (fun A m => equal_maps S (mem_powersetCard.mp m).2),
    sum_const,smul_eq_mul,card_powersetCard]

end
end Designs.Resolvable.Routing.Expansion
