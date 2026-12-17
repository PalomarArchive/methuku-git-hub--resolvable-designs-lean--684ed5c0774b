module

public import ResolvableDesigns.ForbiddenPairs

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}
  {T R : Face n k} {i j : Fin q} {B : Family n k}

/-- Remove all forbidden blocks and both sides of every collision
between two different columns. -/
def dropped (V : Finset (Fin n)) (B : Family n k) (c : Colouring n k q) : Colouring n k q :=
  fun i => (c i).filter fun T =>
    T ∈ B ∨ ∃ j ≠ i, ∃ R ∈ collisions T V, R ∈ c j

def keep (V : Finset (Fin n)) (B : Family n k) (c : Colouring n k q) : Colouring n k q :=
  fun i => c i \ dropped V B c i

theorem mem_keep : T ∈ keep V B c i ↔
    T ∈ c i ∧ T ∉ B ∧ ∀ j, j ≠ i → ∀ R ∈ collisions T V, R ∉ c j := by
  by_cases u : T ∈ c i <;> simp [keep,dropped,u]

theorem keep_sub (V : Finset (Fin n)) (B : Family n k) (c : Colouring n k q)
    (i : Fin q) : keep V B c i ⊆ c i := sdiff_subset

theorem keep_size (V : Finset (Fin n)) (B : Family n k) (c : Colouring n k q) :
    copies (keep V B c) + copies (dropped V B c) = copies c := by
  rw [copies,copies,copies,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => card_sdiff_add_card_eq_card (filter_subset _ _)

theorem keep_disjoint (V : Finset (Fin n)) (B : Family n k) (c : Colouring n k q) :
    Disjoint (blocks (keep V B c)) B := by
  apply disjoint_left.mpr
  intro T h
  obtain ⟨i,_,m⟩ := mem_biUnion.mp h
  exact (mem_keep.mp m).2.1

theorem within_of_columns (a : c ∈ columns k S) (s : ∀ i, S i ⊆ V) (u : T ∈ c i) :
    T.val ⊆ V := by
  have e := (mem_perfect.mp (mem_columns.mp a i)).2
  intro x hx
  apply s i
  rw [← e]
  exact mem_biUnion.mpr ⟨T,u,hx⟩

theorem keep_pair (a : c ∈ columns k S) (s : ∀ i, S i ⊆ V)
    (u : T ∈ keep V B c i) (v : R ∈ keep V B c j) (h : 2 ≤ (T.val ∩ R.val).card) :
    i = j ∧ T = R := by
  obtain ⟨t,_,g⟩ := mem_keep.mp u
  have r := (mem_keep.mp v).1
  have eq : j = i := by
    by_contra ne
    exact g j ne R (collision_mem (within_of_columns a s r) h) r
  subst j
  refine ⟨rfl,?_⟩
  by_contra ne
  have z := (mem_perfect.mp (mem_columns.mp a i)).1 T t R r ne
  rw [disjoint_iff_inter_eq_empty.mp z,card_empty] at h
  omega

end
end Designs.Resolvable.Omissions
