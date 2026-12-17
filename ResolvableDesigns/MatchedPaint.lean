module

public import ResolvableDesigns.ColourRows

@[expose] public section
namespace Designs.Resolvable.Colour
open Finset Designs.Resolvable.Patch Designs.Resolvable.Greedy
open Designs.Resolvable.Fractional Designs.Resolvable.Nibble
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k} {P R : Family n k}
  {p : Weights n k r} {G : Record n k r} {j : Fin r}

theorem selected_sub (m : (graph A B p).Matching G) : selected G ⊆ A := by
  intro T h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact (edge.mp (m.1 he)).1

theorem paint (m : (graph A B p).Matching G) : Paint (selected G) B (given G) := by
  constructor
  · ext T
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact mem_image_of_mem _ (given_mem.mp hi)
    · intro h
      obtain ⟨⟨U,i⟩,a,e⟩ := mem_image.mp h
      change U = T at e
      subst U
      exact mem_biUnion.mpr ⟨i,mem_univ _,given_mem.mpr a⟩
  · intro i j T a b
    by_contra ne
    have d := m.2 _ (given_mem.mp a) _ (given_mem.mp b) (fun h => ne (congrArg Prod.snd h))
    exact disjoint_left.mp d ((block_mem (T,i)).mpr rfl) ((block_mem (T,j)).mpr rfl)
  · intro i T a U b ne
    have d := m.2 _ (given_mem.mp a) _ (given_mem.mp b) (fun h => ne (congrArg Prod.fst h))
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp d
      ((cell_mem (T,i)).mpr ⟨hx,rfl⟩) ((cell_mem (U,i)).mpr ⟨hy,rfl⟩)
  · exact fun i T h => (mem_filter.mp (edge.mp (m.1 (given_mem.mp h))).2).2

theorem initial (m : (graph (D \ (R ∪ P)) B p).Matching G)
    (sub : R ∪ P ⊆ D) (dis : Disjoint R P) :
    Initial D P R ((D \ (R ∪ P)) \ selected G) B (unused B G) (given G) ∧
    tickets (D \ (R ∪ P)) (given G) = G := by
  have h := selected_sub m
  have eq : (D \ P) \ (R ∪ ((D \ (R ∪ P)) \ selected G)) = selected G := by
    ext T
    have l := @h T
    simp only [mem_sdiff,mem_union] at l ⊢
    tauto
  refine ⟨⟨fun T ht => mem_sdiff.mpr ⟨sub (mem_union.mpr (Or.inl ht)),
    disjoint_left.mp dis ht⟩,?_,?_,eq.symm ▸ paint m,fun _ => rfl⟩,?_⟩
  · intro T ht
    have s := mem_sdiff.mp (mem_sdiff.mp ht).1
    exact mem_sdiff.mpr ⟨s.1,fun u => s.2 (mem_union.mpr (Or.inr u))⟩
  · exact disjoint_left.mpr fun T hr ht =>
      (mem_sdiff.mp (mem_sdiff.mp ht).1).2 (mem_union.mpr (Or.inl hr))
  · ext ⟨T,i⟩
    exact ⟨fun u => given_mem.mp (mem_filter.mp u).2.2,fun u =>
      mem_filter.mpr ⟨mem_univ _,h (mem_image_of_mem _ u),given_mem.mpr u⟩⟩

end
end Designs.Resolvable.Colour
