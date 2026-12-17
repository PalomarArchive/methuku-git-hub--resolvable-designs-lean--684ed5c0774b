module

public import ResolvableDesigns.ColourPairs

@[expose] public section
namespace Designs.Resolvable.Colour
open Finset Designs.Resolvable.Patch Designs.Resolvable.Greedy
open Designs.Resolvable.Fractional Designs.Resolvable.Nibble
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k} {P R : Family n k}
  {p : Weights n k r} {G : Record n k r} {j : Fin r}
  {c : ℝ}

abbrev Line (n r : ℕ) := Fin n ⊕ Fin r

def width : Line n r → ℕ := Sum.elim (fun _ => r) (fun _ => n)

def line (k : ℕ) (B : Board n r) : Line n r → Finset (Vertex n k r)
  | .inl x => (atPoint B x).image (fun i => Sum.inr (x,i))
  | .inr i => (B i).image (fun x => Sum.inr (x,i))

@[simp] theorem line_row {z : Vertex n k r} :
    z ∈ line k B (.inl x) ↔ ∃ i, x ∈ B i ∧ Sum.inr (x,i) = z := by simp [line,atPoint]

@[simp] theorem line_col {z : Vertex n k r} :
    z ∈ line k B (.inr i) ↔ ∃ x ∈ B i, Sum.inr (x,i) = z := by simp [line]

theorem card_row (x : Fin n) : (line k B (.inl x)).card = row B x := by
  rw [line,card_image_of_injective]
  · rfl
  · exact fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2

theorem card_col (i : Fin r) : (line k B (.inr i)).card = (B i).card := by
  rw [line,card_image_of_injective]
  exact fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).1

theorem controls (hr : 0 < (r : ℝ)) (hn : 0 < (n : ℝ))
    (rle : (r : ℝ)⁻¹ ≤ c) (nle : (n : ℝ)⁻¹ ≤ c) :
    (graph A B p).Controls c univ (line k B) width := by
  constructor
  · rintro (x|i) _ z hz
    · obtain ⟨i,h,rfl⟩ := line_row.mp hz
      exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,h⟩)
    · obtain ⟨x,h,rfl⟩ := line_col.mp hz
      exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,h⟩)
  · rintro (x|i) _
    · rw [card_row]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    · rw [card_col]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  · rintro (_|_) _
    · exact hr
    · exact hn
  · rintro (_|_) _
    · exact rle
    · exact nle

theorem available :
    Sum.inr (x,i) ∈ (graph A B p).rest G ↔ x ∈ unused B G i := by
  rw [Graph.rest,mem_sdiff,unused,mem_sdiff]
  have e : Sum.inr (x,i) ∈ (graph A B p).U ↔ x ∈ B i := by simp [graph,boardCells]
  rw [e]
  apply and_congr_right
  intro _
  apply not_congr
  rw [mem_biUnion,Resolvable.cell_mem]
  constructor
  · rintro ⟨⟨T,j⟩,h,m⟩
    obtain ⟨u,rfl⟩ := (cell_mem (T,j)).mp m
    exact ⟨T,given_mem.mpr h,u⟩
  · rintro ⟨T,h,m⟩
    exact ⟨(T,i),given_mem.mp h,(cell_mem _).mpr ⟨m,rfl⟩⟩

theorem remain (u : Line n r) :
    line k B u ∩ (graph A B p).rest G = line k (unused B G) u := by
  ext z
  rw [mem_inter]
  cases u with
  | inl x =>
    rw [line_row,line_row]
    constructor
    · rintro ⟨⟨i,h,rfl⟩,m⟩
      exact ⟨i,available.mp m,rfl⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨⟨i,(mem_sdiff.mp h).1,rfl⟩,available.mpr h⟩
  | inr i =>
    rw [line_col,line_col]
    constructor
    · rintro ⟨⟨x,h,rfl⟩,m⟩
      exact ⟨x,available.mp m,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact ⟨⟨x,(mem_sdiff.mp h).1,rfl⟩,available.mpr h⟩

end
end Designs.Resolvable.Colour
