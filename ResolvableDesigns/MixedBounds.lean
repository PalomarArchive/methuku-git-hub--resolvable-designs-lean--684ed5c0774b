module

public import ResolvableDesigns.MixedProducts

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {X Y A B U V I : Type} {x : X} {y z : Y} {D E : Frame X Y}
  {M N : X → Y → ℤ} {r : Rect X Y} {c : ℤ}
variable [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
  {W : Type} [Fintype W] {w : V × V → ℤ}
  {K L N : (V × U) → (V × W) → ℤ}
  {F : V → Frame (V × U) (V × W)}

theorem rowProducts.works (h : rowProducts w F) (z : ByRows K) (s : Bounded 2 K)
    (t : OnGroups K w) : Renders (assemble F) K := by
  have p (x) : Renders (F x) (rowPart K x) := by
    apply (h x).works _ (row_ok z x)
    · intro a b
      have := s a b
      unfold rowPart;split <;> omega
    · rintro ⟨a,i⟩ ⟨b,j⟩ e
      by_cases r : a = x
      · subst a
        have m : w (x,b) = 1 := by
          by_contra v
          exact e (by simp [rowPart,t x b v])
        simp [atGroup,adjacent,m]
      · exact (e (by simp [rowPart,r])).elim
  exact (render_sum p).eq (by intro a b; simp [rowPart])

theorem colProducts.works (h : colProducts w F) (z : ByCols K) (s : Bounded 4 K)
    (t : OnGroups K w) : Renders (assemble F) K := by
  have p (y) : Renders (F y) (colPart K y) := by
    apply (h y).works _ (col_ok z y)
    · intro a b
      have := s a b
      unfold colPart;split <;> omega
    · rintro ⟨a,i⟩ ⟨b,j⟩ e
      by_cases r : b = y
      · subst b
        have m : w (a,y) = 1 := by
          by_contra v
          exact e (by simp [colPart,t a y v])
        simp [atGroup,source,m]
      · exact (e (by simp [colPart,r])).elim
  exact (render_sum p).eq (by intro a b; simp [colPart])

def Cheap (w : V × V → ℤ) (D : Frame (V × U) (V × W)) :=
  ∀ a b, D.fee a b ≤ 524288 * w (a.1,b.1)

theorem rowProducts.cheap (h : rowProducts w F) (n : ∀ i, 0 ≤ w i) :
    Cheap w (assemble F) := by
  rintro ⟨x,a⟩ ⟨y,b⟩
  rw [sum_fee,sum_eq_single x]
  · by_cases e : w (x,y) = 1
    · simpa [e] using (h x).hit (x,a) (y,b)
    · rw [(h x).zero _ _ (by simp [adjacent,e])]
      exact mul_nonneg (by decide) (n _)
  · intro z _ t
    exact (h z).zero _ _ (by simp [atGroup,Ne.symm t])
  · simp

theorem colProducts.cheap (h : colProducts w F) (n : ∀ i, 0 ≤ w i) :
    Cheap w (assemble F) := by
  rintro ⟨x,a⟩ ⟨y,b⟩
  rw [sum_fee,sum_eq_single y]
  · by_cases e : w (x,y) = 1
    · simpa [e] using (h y).hit (x,a) (y,b)
    · rw [(h y).zero _ _ (by simp [source,e])]
      exact mul_nonneg (by decide) (n _)
  · intro z _ t
    exact (h z).zero _ _ (by simp [atGroup,Ne.symm t])
  · simp

omit [Fintype X] in
theorem few_union [Fintype I] {F : I → Frame X Y} {a : ℕ} (y : Y)
    (h : ∀ i, (partners (F i) y).card ≤ a) :
    (partners (assemble F) y).card ≤ Fintype.card I * a := by
  have s : partners (assemble F) y ⊆ univ.biUnion (fun i => partners (F i) y) := by
    intro z m
    obtain ⟨i,v⟩ := sum_joint (mem_filter.mp m).2
    exact mem_biUnion.mpr ⟨_,mem_univ i,mem_filter.mpr ⟨mem_univ _,v⟩⟩
  apply (card_le_card s).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

omit [Fintype X] in
theorem few_append (D E : Frame X Y) (y) : (partners (append D E) y).card ≤
    (partners D y).card + (partners E y).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z h
  rcases append_joint (mem_filter.mp h).2 with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)

end
end Designs.Resolvable.Rectangles
