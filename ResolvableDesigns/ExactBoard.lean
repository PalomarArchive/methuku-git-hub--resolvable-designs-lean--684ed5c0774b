module

public import ResolvableDesigns.PaintUnion

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ}
  {D E : Family n k} {Y Z : Board n r} {T : Face n k} {i : Fin r}

/-- All blocks must be used once and the prescribed set of cells must
be covered exactly. -/
def Exact (D : Family n k) (Y : Board n r) :=
  ∃ f, Paint D Y f ∧ cells f = Y

theorem Exact.combine (a : Exact D Y) (b : Exact E Z)
    (dis : Disjoint D E) (sep : ∀ i, Disjoint (Y i) (Z i)) :
    Exact (D ∪ E) (Y ⊔ Z) := by
  obtain ⟨f,p,rfl⟩ := a
  obtain ⟨g,q,rfl⟩ := b
  have eq : cells (f ⊔ g) = cells f ⊔ cells g := funext (cells_union f g)
  exact ⟨_,eq ▸ p.combine q dis sep,eq⟩

def onlyAt (S : Finset (Fin n)) (i : Fin r) : Board n r :=
  fun j => if j = i then S else ∅

@[simp] theorem mem_onlyAt {S : Finset (Fin n)} {x : Fin n} {j : Fin r} :
    x ∈ onlyAt S i j ↔ j = i ∧ x ∈ S := by
  by_cases e : j = i <;> simp [onlyAt,e]

theorem exact_empty : Exact (∅ : Family n k) (⊥ : Board n r) := by
  refine ⟨fun _ => ∅,⟨?_,?_,?_,?_⟩,?_⟩
  · ext T
    simp [mem_biUnion]
  · simp
  · simp
  · simp
  · funext i
    simp [cells]

theorem exact_one (T : Face n k) (i : Fin r) : Exact {T} (onlyAt T.val i) := by
  let f : Colouring n k r := fun j => if j = i then {T} else ∅
  have e (j : Fin r) (U : Face n k) : U ∈ f j ↔ j = i ∧ U = T := by
    by_cases h : j = i <;> simp [f,h]
  refine ⟨f,⟨?_,?_,?_,?_⟩,?_⟩
  · ext U
    simp [mem_biUnion,e]
  · intro j l U a b
    exact ((e _ _).mp a).1.trans ((e _ _).mp b).1.symm
  · intro j U a V b ne
    exact (ne (((e _ _).mp a).2.trans ((e _ _).mp b).2.symm)).elim
  · intro j U m
    obtain ⟨rfl,rfl⟩ := (e j U).mp m
    simp [onlyAt]
  · funext j
    by_cases h : j = i <;> simp [cells,f,h,onlyAt]

def unionBoard {α : Type} (S : Finset α) (f : α → Board n r) : Board n r :=
  fun i => S.biUnion fun a => f a i

theorem exact_union {α : Type} (S : Finset α) (A : α → Family n k) (Y : α → Board n r)
    (ok : ∀ x ∈ S, Exact (A x) (Y x))
    (dis : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (A x) (A y))
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ i, Disjoint (Y x i) (Y y i)) :
    Exact (S.biUnion A) (unionBoard S Y) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : unionBoard ∅ Y = ⊥ := by funext i; simp [unionBoard]
    rw [e]
    simpa using (exact_empty (n := n) (k := k) (r := r))
  | @insert x S no ih =>
    have h : S ⊆ insert x S := subset_insert _ _
    have a := ih (fun y u => ok y (h u)) (fun y u z v => dis y (h u) z (h v))
      (fun y u z v => sep y (h u) z (h v))
    have e : unionBoard (insert x S) Y = Y x ⊔ unionBoard S Y := by
      funext i
      simp [unionBoard,biUnion_insert]
    rw [biUnion_insert,e]
    apply (ok _ (mem_insert_self _ _)).combine a
    · apply (disjoint_biUnion_right _ _ _).mpr
      exact fun y hy => dis _ (mem_insert_self _ _) _ (h hy) (ne_of_mem_of_not_mem hy no).symm
    · intro i
      apply (disjoint_biUnion_right _ _ _).mpr
      exact fun y hy => sep _ (mem_insert_self _ _) _ (h hy) (ne_of_mem_of_not_mem hy no).symm i

end
end Designs.Resolvable.Exchange
