module

public import ResolvableDesigns.PatchState

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u : Task n k r} {z : Face n k × Fin r}

theorem State.space_next (old : State H Y R E b c S G) (sub : S ⊆ demands H E)
    (hu : u ∈ S) (fresh : z ∉ G) (safe : Safe G b c u z) (i : Fin r) :
    space c (demands H E) (S.erase u) (insert z G) i := by
  refine step_bound (atCol i) (fun y : Face n k × Fin r => y.2 = i) hu fresh sub (old.cols i) ?_
  intro e
  change z.2 = i at e
  subst i
  exact safe.cols

theorem State.advance (old : State H Y R E b c S G) (sub : S ⊆ demands H E)
    (hu : u ∈ S) (hz : z ∈ menu R Y u) (safe : Safe G b c u z) :
    State H Y R E b c (S.erase u) (insert z G) := by
  have fresh : z ∉ G := fun h => (safe.free z h).1 rfl
  constructor
  · rw [card_insert_of_notMem fresh,card_erase_of_mem hu]
    have a := old.size
    have e := card_pos.mpr (show S.Nonempty from ⟨u,hu⟩)
    omega
  · apply insert_subset
    · exact mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨sub hu,notMem_erase _ _⟩,hz⟩
    · exact old.legal.trans (biUnion_subset_biUnion_of_subset_left _
        (sdiff_subset_sdiff (Subset.refl _) (erase_subset _ _)))
  · intro a ha no
    by_cases e : a = u
    · subst a
      exact ⟨z,mem_insert_self _ _,hz⟩
    obtain ⟨w,m,g⟩ := old.done_ a ha fun s => no (mem_erase.mpr ⟨e,s⟩)
    exact ⟨w,mem_insert_of_mem m,g⟩
  · intro a ha d hd ne
    rcases mem_insert.mp ha with e|m <;> rcases mem_insert.mp hd with f|n
    · exact (ne (e.trans f.symm)).elim
    · subst a; exact safe.free d n
    · subst d
      exact ⟨(safe.free a m).1.symm,fun e => ((safe.free a m).2 e.symm).symm⟩
    · exact old.proper _ m _ n ne
  · intro x
    exact step_bound (atRow x) (fun y => x ∈ y.1.val) hu fresh sub (old.rows x)
      (fun hx => safe.rows x hx)
  · intro i
    exact old.space_next sub hu fresh safe i

def given (G : Record n k r) (i : Fin r) := (G.filter fun z => z.2 = i).image Prod.fst

theorem given_mem : T ∈ given G i ↔ (T,i) ∈ G := by
  rw [given,mem_image]
  constructor
  · rintro ⟨⟨U,j⟩,h,e⟩
    obtain ⟨m,rfl⟩ := mem_filter.mp h
    change U = T at e
    subst U
    exact m
  · exact fun h => ⟨(T,i),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem given_cells (G : Record n k r) (i : Fin r) : cells (given G) i = busy G i := by
  rw [cells,given,image_biUnion]
  rfl

end
end Designs.Resolvable.Patch
