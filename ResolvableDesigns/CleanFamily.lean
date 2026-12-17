module

public import ResolvableDesigns.DropConflict

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}
  {T R : Face n k} {i j : Fin q} {B : Family n k}

theorem keep_linear (a : c ∈ columns k S) (s : ∀ i, S i ⊆ V) :
    IsPacking 2 (blocks (keep V B c)) := by
  apply Finset.sup_le
  intro U _
  apply card_le_one.mpr
  intro T ht R hr
  obtain ⟨t,m⟩ := mem_filter.mp ht
  obtain ⟨r,p⟩ := mem_filter.mp hr
  obtain ⟨i,_,u⟩ := mem_biUnion.mp t
  obtain ⟨j,_,v⟩ := mem_biUnion.mp r
  exact (keep_pair a s u v (U.property.symm.le.trans (card_le_card (subset_inter m p)))).2

theorem keep_paint (hk : 2 ≤ k) (a : c ∈ columns k S) (s : ∀ i, S i ⊆ V) :
    Paint (blocks (keep V B c)) (cells (keep V B c)) (keep V B c) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i j T m l
    exact (keep_pair a s m l (by rw [inter_self,T.property];exact hk)).1
  · intro i
    exact ((mem_perfect.mp (mem_columns.mp a i)).1.sub (keep_sub V B c i))
  · exact fun _ T ht _ hx => cell_mem.mpr ⟨T,ht,hx⟩

theorem keep_within (a : c ∈ columns k S) (i : Fin q) : cells (keep V B c) i ⊆ S i := by
  intro x h
  obtain ⟨T,t,v⟩ := cell_mem.mp h
  rw [← (mem_perfect.mp (mem_columns.mp a i)).2]
  exact mem_biUnion.mpr ⟨T,keep_sub _ _ _ i t,v⟩

theorem column_size (a : c ∈ columns k S) : copies c*k = area S := by
  rw [copies,sum_mul,area]
  apply sum_congr rfl
  intro i _
  obtain ⟨m,e⟩ := mem_perfect.mp (mem_columns.mp a i)
  exact m.card.symm.trans (congrArg card e)

end
end Designs.Resolvable.Omissions
