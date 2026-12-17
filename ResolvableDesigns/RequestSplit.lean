module

public import ResolvableDesigns.RequestCapacity

@[expose] public section
namespace Designs.Resolvable.Requests
open Finset
open scoped Classical
noncomputable section

open Batches Greedy Exchange
variable {ι : Type} {n k t q m r h H d : ℕ} {x : Fin n} {y : Fin r}
  {s S : Finset ι} {u v : ι} {K : Board n r} {F G D : Family n k}
  {a κ δ ε γ : ℝ}
variable {R : ι → Request n r} {c : Key r} {b : Bin r} {f : ι → ℕ} {j : ℕ}

theorem old_index (a : u ∉ s) (w : v ∈ s) :
    index R (Function.update f u j) v = index R f v := by
  have ne : v ≠ u := by rintro rfl;exact a w
  simp [index,ne]

@[simp] theorem new_index :
    index R (Function.update f u j) u = ((R u).key,j) := by simp [index]

theorem insert_group (a : u ∉ s) (b : Bin r) :
    group (insert u s) R (Function.update f u j) b =
      if ((R u).key,j) = b then insert u (group s R f b) else group s R f b := by
  have e : group s R (Function.update f u j) b = group s R f b := by
    exact filter_congr fun _ m => by rw [old_index a m]
  unfold group at e ⊢
  rw [filter_insert,new_index,e]

theorem split_aux (m : multiplicity S R d) (hh : 0 < h) (sub : s ⊆ S) :
    ∃ f, Split s S R h d f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by constructor <;> simp [group]⟩
  | @insert u s a ih =>
    have w := (insert_subset_iff.mp sub).2
    obtain ⟨f,b⟩ := ih w
    obtain ⟨j,p,l,r⟩ := choose_slot w m hh u f
    refine ⟨Function.update f u j,?_,?_,?_⟩
    · intro v v₁
      rcases mem_insert.mp v₁ with rfl|v₂
      · simpa using p
      · have ne : v ≠ u := by rintro rfl;exact a v₂
        simpa [ne] using b.bounded v v₂
    · intro i
      rw [insert_group a]
      split
      · next z =>
          subst i
          exact card_insert_le _ _ |>.trans l
      · exact b.short i
    · intro i i₁ v v₁ ne e
      rcases mem_insert.mp i₁ with rfl|i₂ <;> rcases mem_insert.mp v₁ with rfl|v₂
      · contradiction
      · rw [new_index,old_index a v₂] at e
        exact r v v₂ e.symm
      · rw [new_index,old_index a i₂] at e
        exact (r i i₂ e).symm
      · rw [old_index a i₂,old_index a v₂] at e
        exact b.free i i₂ v v₂ ne e

theorem split_requests (m : multiplicity S R d) (hh : 0 < h) :
    ∃ f, Split S S R h d f := split_aux m hh (Subset.refl _)

end
end Designs.Resolvable.Requests
