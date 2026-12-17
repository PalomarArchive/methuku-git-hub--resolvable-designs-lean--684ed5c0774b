module

public import ResolvableDesigns.RootAccounting

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}
variable {f g : Ω → Sheet n r} {S : Finset I}
variable {h : ℕ}
open Centres
namespace Script
variable [Fintype I] {J : Script I Ω n r} {M : I → Face n k}
  {C : Family n k} {γ δ η : ℝ}

def stock (J : Script I Ω n r) (M : I → Face n k) : Board n r :=
  fun y => (atCol J.pattern univ y).biUnion (rest J.pattern M)

variable (w : Realization J.pattern K univ C M)

theorem stocked {i : Fin r} :
    x ∈ J.stock M i ↔ ∃ j, i ∈ J.pal j ∧ x ∈ rest J.pattern M j := by
  constructor
  · intro m
    obtain ⟨j,u,v⟩ := mem_biUnion.mp m
    exact ⟨j,(mem_filter.mp u).2,v⟩
  · rintro ⟨j,t,u⟩
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,t⟩,u⟩

include w in
theorem stock_clear (i) : Disjoint (J.stock M i) (K i) := by
  apply disjoint_left.mpr
  intro x h b
  obtain ⟨j,a,u⟩ := stocked.mp h
  exact disjoint_left.mp (w.clear j (mem_univ _) i a) u b

include w in
theorem stock_unique {i j : I} {y : Fin r} (a : y ∈ J.pal i) (b : y ∈ J.pal j)
    (p : x ∈ rest J.pattern M i) (q : x ∈ rest J.pattern M j) : i = j := by
  by_contra h
  exact disjoint_left.mp (w.apart i (mem_univ _) j (mem_univ _) h y a b) p q

theorem sheet_set (U : Finset (Fin n)) (V : Finset (Fin r)) (x i) :
    (∑ z ∈ U, ∑ y ∈ V, dot z y) x i = if i ∈ V ∧ x ∈ U then (1:ℤ) else 0 := by
  simp only [Finset.sum_apply]
  by_cases a : x ∈ U
  · rw [sum_eq_single_of_mem x a]
    · simp [dot,a]
    · intro z _ e; simp [dot,e]
  · have z : ∀ y ∈ U, y ≠ x := fun y h => ne_of_mem_of_not_mem h a
    rw [ite_eq_right (fun h => a h.2)]
    exact sum_eq_zero fun y h => by simp [dot,z y h]

include w in
theorem stock_eq : mark (J.stock M) =
    ∑ j, ∑ x ∈ rest J.pattern M j, ∑ y ∈ J.pal j, dot x y := by
  funext x y
  rw [Finset.sum_apply,Finset.sum_apply]
  simp only [sheet_set]
  by_cases a : x ∈ J.stock M y
  · rw [unit_occupied a]
    obtain ⟨i,t,r⟩ := stocked.mp a
    rw [sum_eq_single i]
    · simp [t,r]
    · intro j _ ne
      exact ite_eq_right fun h => ne (stock_unique w h.1 t h.2 r)
    · simp
  · rw [mark,ite_eq_right a]
    exact (sum_eq_zero fun j _ => ite_eq_right (fun h => a (stocked.mpr ⟨j,h⟩))).symm

include w in
theorem rest_size (i) : (rest J.pattern M i).card = k-1 :=
  (card_erase_of_mem (w.root i (mem_univ i))).trans (congrArg (·-1) (M i).property)

include w in
theorem stock_col (i) : (J.stock M i).card ≤ (atCol J.pattern univ i).card * k := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun j _ => (rest_size w j).le.trans (Nat.sub_le _ _))).trans
  simp

theorem stock_row (q : J.Good L h) (z : Set.InjOn M (univ : Finset I)) (e : univ.image M = C)
    (x : Fin n) : row (J.stock M) x ≤ delta 1 C*h := by
  let A := univ.filter fun i => x ∈ (M i).val
  have a : A.card ≤ delta 1 C := by
    apply le_trans _ (degree_le_delta C (⟨{x},card_singleton _⟩ : Face n 1))
    apply card_le_card_of_injOn M _ (z.mono (coe_subset.mpr (subset_univ A)))
    intro i h
    exact mem_filter.mpr ⟨e ▸ mem_image_of_mem M (mem_univ i),
      singleton_subset_iff.mpr (mem_filter.mp h).2⟩
  have b : (univ.filter fun i => x ∈ J.stock M i) ⊆ A.biUnion J.pal := by
    intro y m
    obtain ⟨i,u,s⟩ := stocked.mp (mem_filter.mp m).2
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem_of_mem_erase s⟩,u⟩
  apply (card_le_card b).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun i _ => q.size i)).trans (by simpa using Nat.mul_le_mul_right h a)

end Script

end
end Designs.Resolvable.Select
