module

public import ResolvableDesigns.BatchJournal

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling
variable {ι : Type} [DecidableEq ι] {n k t m : ℕ} {a b c p : ℝ}
  {A : Finset ι} {i j : ι} {T : Face n k} {D : Family n k} {U V : Finset (Fin n)}
  {B : ι → Finset (Fin n)} {H : Finset (Face n k × ι)}

def prior (i : ι) (H : Finset (Face n k × ι)) := H.filter fun z => z.2 ≠ i

def slice (i : ι) (H : Finset (Face n k × ι)) :=
  (H.filter fun z => z.2 = i).image Prod.fst

theorem mem_slice : T ∈ slice i H ↔ (T,i) ∈ H := by
  constructor
  · intro h
    obtain ⟨⟨U,j⟩,m,e⟩ := mem_image.mp h
    have eq : j = i := (mem_filter.mp m).2
    have t : U = T := e
    subst j U
    exact (mem_filter.mp m).1
  · exact fun h => mem_image.mpr ⟨(T,i),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem split_blocks (i : ι) (H : Finset (Face n k × ι)) :
    H = prior i H ∪ mark i (slice i H) := by
  ext ⟨T,j⟩
  rw [mem_union,mem_mark,mem_slice,prior,mem_filter]
  by_cases h : j = i <;> simp [h]

theorem split_count (i : ι) (H : Finset (Face n k × ι)) :
    H.card = (prior i H).card + (slice i H).card := by
  have v : Disjoint (prior i H) (mark i (slice i H)) := by
    apply disjoint_left.mpr
    rintro ⟨T,j⟩ h m
    exact (mem_filter.mp h).2 (mem_mark.mp m).2
  have e := congrArg Finset.card (split_blocks i H)
  rwa [card_union_of_disjoint v,mark,card_image_of_injective _
    (fun _ _ h => congrArg Prod.fst h)] at e

theorem split_aux (B : ι → Finset (Fin n)) (i : ι) (H : Finset (Face n k × ι)) :
    need (required B) H = need (required B) (prior i H) ∪ tagged i (aux B i (slice i H)) := by
  ext ⟨j,x⟩
  simp only [need,required,mem_biUnion,tagged_mem,mem_union,aux,mem_slice,prior,mem_filter]
  constructor
  · rintro ⟨⟨T,u⟩,m,rfl,z⟩
    by_cases h : j = i
    · subst j
      exact Or.inr ⟨rfl,T,m,z⟩
    · exact Or.inl ⟨(T,j),⟨m,h⟩,rfl,z⟩
  · rintro (⟨a,⟨m,_⟩,z⟩|⟨rfl,T,m,z⟩)
    · exact ⟨a,m,z⟩
    · exact ⟨(T,j),m,rfl,z⟩

theorem split_need (B : ι → Finset (Fin n)) (i : ι) (H : Finset (Face n k × ι)) :
    (need (required B) H).card = (need (required B) (prior i H)).card +
      (aux B i (slice i H)).card := by
  have v : Disjoint (need (required B) (prior i H)) (tagged i (aux B i (slice i H))) := by
    apply disjoint_left.mpr
    rintro ⟨j,x⟩ m h
    obtain ⟨z,p,u⟩ := mem_biUnion.mp m
    exact (mem_filter.mp p).2 ((tagged_mem.mp u).1.symm.trans (tagged_mem.mp h).1)
  rw [split_aux B i H,card_union_of_disjoint v,tagged,card_image_of_injective _
    (by intro _ _ h;exact congrArg Prod.snd h)]

end
end Designs.Resolvable.Batches
