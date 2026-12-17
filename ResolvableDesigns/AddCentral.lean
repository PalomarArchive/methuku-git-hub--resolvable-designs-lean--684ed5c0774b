module

public import ResolvableDesigns.CentralPattern

@[expose] public section
namespace Designs.Resolvable.Centres
open Finset
open scoped Classical
noncomputable section

open Greedy Batches Filter
variable {ι : Type} {n k t v m r j h : ℕ}
  {x y : Fin n} {z : Fin r} {S U : Finset ι} {i l : ι} {K : Board n r} {F G P C : Family n k}
  {δ γ ε η : ℝ} {T : Face n k} {f : ι → Face n k}
variable {J : Pattern ι n r}

theorem updated (a : i ∉ U) (b : l ∈ U) :
    Function.update f i T l = f l :=
  Function.update_of_ne (show l ≠ i by rintro rfl;exact a b) _ _

theorem Realization.add (e : Realization J K U C f) (a : i ∉ U)
    (fresh : T ∉ C) (rt : J.root i ∈ T.val)
    (d : Disjoint (T.val.erase (J.root i)) (banned J K U f i)) :
    Realization J K (insert i U) (insert T C) (Function.update f i T) := by
  let g := Function.update f i T
  have old (l) (v : l ∈ U) : g l = f l := updated a v
  have new : g i = T := Function.update_self _ _ _
  have rest₀ (l) (v : l ∈ U) : rest J g l = rest J f l := by rw [rest,old l v];rfl
  have rest₁ : rest J g i = T.val.erase (J.root i) := by rw [rest,new]
  have diff (l) (v : l ∈ U) : g i ≠ g l := by
    rw [new,old l v]
    intro eq
    exact fresh (e.image ▸ (eq.symm ▸ mem_image_of_mem f v))
  have sep (l) (v : l ∈ U) (z) (w : z ∈ J.lock i) (t : z ∈ J.lock l) :
      Disjoint (rest J g i) (rest J g l) := by
    rw [rest₁,rest₀ l v]
    apply d.mono_right
    intro x s
    exact mem_biUnion.mpr ⟨z,w,mem_union_right _ (mem_biUnion.mpr
      ⟨l,mem_filter.mpr ⟨v,t⟩,s⟩)⟩
  change Realization J K (insert i U) (insert T C) g
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [image_insert,new,image_congr (show ∀ l ∈ U, g l = f l from old),e.image]
  · intro x v y w eq
    rcases mem_insert.mp v with rfl|u <;> rcases mem_insert.mp w with rfl|s
    · rfl
    · exact (diff _ s eq).elim
    · exact (diff _ u eq.symm).elim
    · rw [old _ u,old _ s] at eq
      exact e.inj u s eq
  · intro l v
    rcases mem_insert.mp v with rfl|w
    · rwa [new]
    · rw [old l w];exact e.root l w
  · intro l v z w
    rcases mem_insert.mp v with rfl|u
    · rw [rest₁]
      exact d.mono_right (fun _ s => mem_biUnion.mpr ⟨z,w,mem_union_left _ s⟩)
    · rw [rest₀ l u];exact e.clear l u z w
  · intro x v y w ne z p q
    rcases mem_insert.mp v with rfl|u <;> rcases mem_insert.mp w with rfl|s
    · contradiction
    · exact sep _ s _ p q
    · exact (sep _ u _ q p).symm
    · rw [rest₀ x u,rest₀ y s]
      exact e.apart x u y s ne z p q

end
end Designs.Resolvable.Centres
