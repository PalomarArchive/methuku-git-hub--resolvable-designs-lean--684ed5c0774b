module

public import ResolvableDesigns.RenameColumns

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange
variable {ι : Type} {n k t m q r w L b c : ℕ} {a p η κ ε : ℝ}
  {S A : Finset ι} {i j : ι} {x : Fin n} {y : Fin r} {V : Finset (Fin n)}
  {D G F : Family n k} {h : Journal ι n k} {K : Board n r} {e : Entry n k}
variable {J : ι → Task n r q}

def response (J : ι → Task n r q) (d : ∀ i, Fin (J i).l → Bool) (i : ι) :=
  (J i).roots.choice ((J i).names ∘ (J i).tones) (d i)

def LegalReply (J : ι → Task n r q) (K : Board n r) (A : Finset ι)
    (d : ∀ i, Fin (J i).l → Bool) :=
  (∀ i ∈ A, ∀ y, response J d i y ⊆ K y) ∧
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ y, Disjoint (response J d i y) (response J d j y)

structure Internal (J : ι → Task n r q) (K : Board n r) (A : Finset ι)
    (W : ι → Finset (Fin n)) (C : ι → Board n r) : Prop where
  sub : ∀ i ∈ A, ∀ y x, x ∈ C i y → y ∈ namesOf J i ∧ x ∈ W i
  free : ∀ i ∈ A, ∀ y, Disjoint (C i y) (K y)
  sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ y, Disjoint (C i y) (C j y)

theorem Reserved.internal {W : ι → Finset (Fin n)} (s : Reserved J K A W)
    {C : ι → Board n q} (sub : ∀ i ∈ A, ∀ j, C i j ⊆ W i) :
    Internal J K A W (fun i => pushCols (J i).names (C i)) := by
  let out := fun i => pushCols (J i).names (C i)
  have u (i : ι) (v : i ∈ A) (y : Fin r) (x : Fin n) (z : x ∈ out i y) :
      y ∈ namesOf J i ∧ x ∈ W i := by
    obtain ⟨j,rfl,t⟩ := (mem_push _ _ _ _).mp z
    exact ⟨mem_image_of_mem _ (mem_univ j),sub i v j t⟩
  refine ⟨u,?_,?_⟩
  · intro i v y
    apply disjoint_left.mpr
    intro x t
    exact disjoint_left.mp (s.clear _ v _ (u i v y x t).1) (u i v y x t).2
  · intro i v j w ne y
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨r,h⟩ := u i v y x a
    obtain ⟨l,g⟩ := u j w y x b
    exact disjoint_left.mp (s.sep i v j w ne y r l) h g

variable {W : ι → Finset (Fin n)} {C : ι → Board n r}

theorem Internal.cap (s : Internal J K A W C) (size : ∀ i ∈ A, (W i).card = m) (y : Fin r) :
    (unionBoard A C y).card ≤ (atName J A y).card*m := by
  have v : unionBoard A C y ⊆ (atName J A y).biUnion W := by
    intro x h
    obtain ⟨i,t,z⟩ := mem_biUnion.mp h
    obtain ⟨a,g⟩ := s.sub i t y x z
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨t,a⟩,g⟩
  refine (card_le_card v).trans (card_biUnion_le.trans ?_)
  unfold atName
  rw [sum_congr rfl (fun i t => size i (mem_filter.mp t).1),sum_const,smul_eq_mul]

end
end Designs.Resolvable.Batches
