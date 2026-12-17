module

public import ResolvableDesigns.InstallBatches

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Exchange
variable {n k q r l : ℕ} {Z : Board n q} {D : Family n k} {α : Type}
  {f : Fin 3 → Fin q} {R : Roots n l}

def pushCols (e : Fin q ↪ Fin r) (c : Fin q → Finset α) (j : Fin r) :=
  (univ.filter fun i => e i = j).biUnion c

theorem mem_push (e : Fin q ↪ Fin r) (c : Fin q → Finset α) (j : Fin r) (x : α) :
    x ∈ pushCols e c j ↔ ∃ i, e i = j ∧ x ∈ c i := by simp [pushCols]

theorem push_at (e : Fin q ↪ Fin r) (c : Fin q → Finset α) (i : Fin q) :
    pushCols e c (e i) = c i := by
  ext x
  simp [mem_push,e.injective.eq_iff]

theorem push_out (e : Fin q ↪ Fin r) (c : Fin q → Finset α) (j : Fin r)
    (h : ¬ ∃ i, e i = j) : pushCols e c j = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x m
  obtain ⟨i,t,_⟩ := (mem_push _ _ _ _).mp m
  exact h ⟨i,t⟩

theorem rename (a : Exact D Z) (e : Fin q ↪ Fin r) : Exact D (pushCols e Z) := by
  obtain ⟨c,h,rfl⟩ := a
  refine ⟨pushCols e c,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [← h.covers]
    ext T
    simp only [mem_biUnion,mem_univ,true_and,mem_push]
    exact ⟨fun ⟨_,i,_,m⟩ => ⟨i,m⟩,fun ⟨i,m⟩ => ⟨e i,i,rfl,m⟩⟩
  · intro i j T u v
    obtain ⟨z,rfl,l⟩ := (mem_push _ _ _ _).mp u
    obtain ⟨w,rfl,r⟩ := (mem_push _ _ _ _).mp v
    exact congrArg e (h.unique z w T l r)
  · intro i T u U v ne
    obtain ⟨z,rfl,l⟩ := (mem_push _ _ _ _).mp u
    rw [push_at] at v
    exact h.proper _ _ l _ v ne
  · intro i T u
    obtain ⟨z,rfl,l⟩ := (mem_push _ _ _ _).mp u
    rw [push_at]
    exact h.fits _ _ l
  · funext j
    by_cases a : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := a
      rw [cells,push_at,push_at];rfl
    · simp [cells,push_out _ _ _ a]

theorem push_sup (e : Fin q ↪ Fin r) (X Y : Board n q) :
    pushCols e (X ⊔ Y) = pushCols e X ⊔ pushCols e Y := by
  funext j
  by_cases a : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := a
    simp only [Pi.sup_apply,push_at]
  · simp [push_out _ _ _ a]

theorem push_choice (e : Fin q ↪ Fin r) (f : Fin 3 → Fin q) (R : Roots n l) (b : Fin l → Bool) :
    pushCols e (R.choice f b) = R.choice (e ∘ f) b := by
  funext j
  ext x
  rw [mem_push]
  simp only [Roots.choice,unionBoard,mem_biUnion,mem_univ,true_and,Job.onRoots,Pi.sup_apply,
    sup_eq_union,mem_union,mem_onlyAt,Function.comp_apply]
  constructor
  · rintro ⟨z,rfl,u,(⟨w,h⟩|⟨w,h⟩)⟩
    · exact ⟨u,Or.inl ⟨congrArg e w,h⟩⟩
    · exact ⟨u,Or.inr ⟨congrArg e w,h⟩⟩
  · rintro ⟨u,(⟨w,h⟩|⟨w,h⟩)⟩
    · exact ⟨_,w.symm,u,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨_,w.symm,u,Or.inr ⟨rfl,h⟩⟩

end
end Designs.Resolvable.Batches
