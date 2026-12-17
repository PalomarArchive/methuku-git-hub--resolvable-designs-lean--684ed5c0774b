module

public import ResolvableDesigns.PatchOutput

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}
  {B W X F : Board n r} {D P : Family n k} {f : Colouring n k r}

/-- The count of F in each column is used to determine the final quota.
X includes all spare cells. -/
structure Layout (W X Y B F : Board n r) : Prop where
  main : ∀ i, Disjoint (B i) (W i)
  spare : ∀ i, Disjoint (B i) (Y i)
  all : ∀ i, B i ∪ W i ∪ X i = univ
  size : ∀ i, (B i).card + (F i).card + ((W i).card + (Y i).card) = n

/-- A partial matching on the main board B, with holes H and
unassigned ordinary blocks E. -/
structure Initial (D P R E : Family n k) (B H : Board n r) (f : Colouring n k r) : Prop where
  reserve : R ⊆ D \ P
  left : E ⊆ D \ P
  dis : Disjoint R E
  paint : Paint ((D \ P) \ (R ∪ E)) B f
  holes : ∀ i, H i = B i \ cells f i

theorem Initial.separate (h : Initial D P R E B H f) (g : State H Y R E b c ∅ G)
    (layout : Layout W X Y B F) (i : Fin r) : Disjoint (cells f i) (cells (given G) i) := by
  apply Disjoint.mono_right (g.paint.fits_cells i)
  apply disjoint_union_right.mpr
  rw [h.holes]
  exact ⟨sdiff_disjoint.symm,(layout.spare i).mono_left (h.paint.fits_cells i)⟩

theorem Initial.covers (h : Initial D P R E B H f) (g : State H Y R E b c ∅ G)
    (i : Fin r) : B i ⊆ cells (f ⊔ given G) i := by
  rw [cells_union]
  intro x hx
  by_cases m : x ∈ cells f i
  · exact mem_union.mpr (Or.inl m)
  · exact mem_union.mpr (Or.inr (g.holes i (by rw [h.holes];exact mem_sdiff.mpr ⟨hx,m⟩)))

theorem Initial.merged (h : Initial D P R E B H f) (g : State H Y R E b c ∅ G)
    (layout : Layout W X Y B F) :
    Paint ((D \ P) \ (R \ selected G)) (cells (f ⊔ given G)) (f ⊔ given G) := by
  have a := h.paint.combine g.paint (sdiff_disjoint.mono_right g.allowed) (h.separate g layout)
  have e : (D \ P) \ (R ∪ E) ∪ selected G = (D \ P) \ (R \ selected G) := by
    have sa : selected G ⊆ D \ P := g.allowed.trans (union_subset h.reserve h.left)
    ext T
    simp only [mem_union,mem_sdiff]
    have r := @sa T
    have l : T ∈ E → T ∈ selected G := fun m => g.blocks m
    simp only [mem_sdiff] at r
    tauto
  rwa [e] at a

end
end Designs.Resolvable.Patch
