module

public import ResolvableDesigns.ExchangeBatch

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ}

namespace Batch
variable (A : Batch n k m) (f : Fin 3 → Fin r) (hk : 1 ≤ k)
  {w : Word m} {b : Fin m → Bool} {C : Board n r} {D : Family n k}

theorem split (g : A.Valid w b) (j : Fin r) :
    A.fixed f j ∪ A.filled f w b j = A.omitted f w j ∪ A.external f b j := by
  have e (i : Fin m) :
      (A.tile i).fixed f (A.job i) j ∪ A.localCells f w b i j =
      (A.tile i).omissions f (w i) j ∪ (A.job i).onRoots f (b i) j := by
    rw [((A.tile i).split f _ (g i) j).1,union_assoc]
    rfl
  unfold fixed filled omitted external unionBoard
  rw [← biUnion_union,← biUnion_union]
  exact biUnion_congr rfl (fun i _ => e i)

/-- Cell accounting for adding the extra blocks of the tiles. -/
theorem cover_eq (g : A.Valid w b) (j : Fin r) (inside : A.omitted f w j ⊆ C j)
    (outside : Disjoint (C j) (A.external f b j)) :
    Disjoint (C j \ A.omitted f w j) (A.filled f w b j) ∧
    (C j \ A.omitted f w j) ∪ A.filled f w b j =
      (C j \ A.fixed f j) ∪ A.external f b j := by
  have e (x : Fin n) : x ∈ A.fixed f j ∪ A.filled f w b j ↔ x ∈ A.omitted f w j ∪ A.external f b j := by rw [A.split f g j]
  have z := A.fixed_disjoint f w b g j
  constructor
  · apply disjoint_left.mpr
    intro x h m
    obtain ⟨u,v⟩ := mem_sdiff.mp h
    have a := (mem_union.mp ((e x).mp (mem_union.mpr (Or.inr m)))).resolve_left v
    exact disjoint_left.mp outside u a
  · ext x
    have h := e x
    have y := @inside x
    have t : x ∈ C j → x ∉ A.external f b j := fun h => disjoint_left.mp outside h
    have q : x ∈ A.fixed f j → x ∉ A.filled f w b j := fun h => disjoint_left.mp z h
    have u : x ∈ A.fixed f j → x ∉ A.external f b j := by
      intro m l
      obtain ⟨k,_,v⟩ := mem_biUnion.mp l
      exact disjoint_left.mp z m (mem_biUnion.mpr ⟨k,mem_univ _,mem_union.mpr (Or.inr v)⟩)
    simp only [mem_union,mem_sdiff] at h ⊢
    constructor
    · rintro (⟨m,no⟩|l)
      · exact Or.inl ⟨m,fun z => no ((h.mp (Or.inl z)).resolve_right (t m))⟩
      · rcases h.mp (Or.inr l) with o|r
        · exact Or.inl ⟨y o,fun k => q k l⟩
        · exact Or.inr r
    · rintro (⟨m,no⟩|l)
      · by_cases o : x ∈ A.omitted f w j
        · exact Or.inr ((h.mpr (Or.inl o)).resolve_left no)
        · exact Or.inl ⟨m,o⟩
      · exact Or.inr ((h.mpr (Or.inr l)).resolve_left (fun k => u k l))

/-- With one fixed core and one fixed family of extra blocks, all
simultaneous choices of orientations are possible. -/
theorem exchange (P : Word m → Prop) (supported : supports A.plan P)
    (core : ∀ w, P w → Exact D (C \ A.omitted f w) ∧
      ∀ j, A.omitted f w j ⊆ C j)
    (away : ∀ b j, Disjoint (C j) (A.external f b j))
    (dis : Disjoint D (A.extra hk)) :
    ∀ b, Exact (D ∪ A.extra hk) ((C \ A.fixed f) ⊔ A.external f b) := by
  intro b
  obtain ⟨w,h,v⟩ := supported (fun i => (A.job i).run (b i))
  obtain ⟨a,s⟩ := core w h
  have eq (j : Fin r) := A.cover_eq f (show A.Valid w b from v) j (s j) (away b j)
  have u : (C \ A.omitted f w) ⊔ A.filled f w b = (C \ A.fixed f) ⊔ A.external f b :=
    funext fun j => (eq j).2
  rw [← u]
  exact a.combine (A.exact_extra f hk v) dis (fun j => (eq j).1)

end Batch

end
end Designs.Resolvable.Exchange
