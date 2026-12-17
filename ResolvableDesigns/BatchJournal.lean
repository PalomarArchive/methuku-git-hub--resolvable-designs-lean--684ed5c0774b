module

public import ResolvableDesigns.VisitTests

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling
variable {ι : Type} [DecidableEq ι] {n k t m : ℕ} {a b c p : ℝ}
  {A : Finset ι} {i j : ι} {T : Face n k} {D : Family n k} {U V : Finset (Fin n)}
  {B : ι → Finset (Fin n)} {H : Finset (Face n k × ι)}

/-- Records the auxiliary set and the blocks used at each batch. -/
structure Journal (ι : Type) (n k : ℕ) where
  points : ι → Finset (Fin n)
  blocks : Finset (Face n k × ι)

abbrev Entry (n k : ℕ) := Finset (Fin n) × Family n k

def mark (i : ι) (D : Family n k) := D.image fun T => (T,i)

theorem mem_mark : (T,j) ∈ mark i D ↔ T ∈ D ∧ j = i := by
  constructor
  · intro h
    obtain ⟨S,m,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨m,rfl⟩
  · rintro ⟨m,rfl⟩
    exact mem_image.mpr ⟨T,m,rfl⟩

def aux (B : ι → Finset (Fin n)) (i : ι) (D : Family n k) :=
  D.biUnion fun T => T.val \ B i

def EntryBound (B : ι → Finset (Fin n)) (i : ι)
    (e : Draw (Entry n k)) (a p : ℝ) : Prop :=
  (∀ U, e.prob (fun y => U ⊆ y.1) ≤ a^U.card) ∧
  (∀ H, e.prob (fun y => H ⊆ y.2) ≤ p^H.card*a^(aux B i H).card)

namespace Journal

def empty (ι : Type) (n k : ℕ) : Journal ι n k :=
  ⟨fun _ => ∅,∅⟩

def add (h : Journal ι n k) (i : ι) (y : Entry n k) : Journal ι n k :=
  ⟨Function.update h.points i y.1,h.blocks ∪ mark i y.2⟩

def total (h : Journal ι n k) := h.blocks.image Prod.fst

def Legal (h : Journal ι n k) (A : Finset ι) (B : ι → Finset (Fin n)) : Prop :=
  ∀ z ∈ h.blocks, z.2 ∈ slots A B z.1.val ∧ z.1.val \ B z.2 ⊆ h.points z.2

theorem total_add (h : Journal ι n k) (i : ι) (y : Entry n k) :
    (h.add i y).total = h.total ∪ y.2 := by
  simp [total,add,mark,image_union,image_image,Function.comp_def]

variable {h : Journal ι n k} {y : Entry n k}

theorem Legal.extend (l : h.Legal A B) (g : i ∉ A)
    (a : ∀ T ∈ y.2, (T.val ∩ B i).card ≤ 1 ∧ T.val \ B i ⊆ y.1) :
    (h.add i y).Legal (insert i A) B := by
  rintro ⟨T,j⟩ v
  rcases mem_union.mp v with w|w
  · obtain ⟨m,u⟩ := l _ w
    have r := (mem_filter.mp m).1
    exact ⟨mem_filter.mpr ⟨mem_insert_of_mem r,(mem_filter.mp m).2⟩, by
      change T.val \ B j ⊆ Function.update h.points i y.1 j
      rwa [Function.update_of_ne (show j ≠ i from fun e => g (e ▸ r))]⟩
  · obtain ⟨m,rfl⟩ := mem_mark.mp w
    exact ⟨mem_filter.mpr ⟨mem_insert_self _ _,(a T m).1⟩,by simpa [add] using (a T m).2⟩

end Journal

end
end Designs.Resolvable.Batches
