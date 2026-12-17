module

public import ResolvableDesigns.RowLabels

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {C : ℝ}
  {D : Family n k} {T R : Face n k} {x : Fin n} {i j : Fin q}
  {c d : Colouring n k q}

def relative (h : Fills D U c) (g : Fills D U d) : Maps U :=
  fun x => (h.labels x).trans (g.labels x).symm

theorem rel_apply (h : Fills D U c) (g : Fills D U d)
    (hc : T ∈ c i) (hd : T ∈ d j) (t : x ∈ T.val) :
    x ∈ pair (relative h g) i j := by
  have a := board_mem.mp (h.paint.fits _ T hc t)
  have b := board_mem.mp (g.paint.fits _ T hd t)
  have e : relative h g x ⟨i,a⟩ = ⟨j,b⟩ := by
    apply (g.labels x).injective
    rw [relative,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact Subtype.ext ((h.same hc t a).trans (g.same hd t b).symm)
  have v := extend_apply (relative h g x) ⟨i,a⟩
  rw [e] at v
  exact (pair_mem _ _ _ _).mpr ⟨a,v⟩

theorem rel_use (h : Fills D U c) (g : Fills D U d)
    (m : x ∈ pair (relative h g) i j) : ∃ T ∈ c i ∩ d j, x ∈ T.val := by
  obtain ⟨u,e⟩ := (pair_mem _ _ _ _).mp m
  let a : U x := ⟨i,u⟩
  let b := relative h g x a
  have t : b.val = j := (extend_apply (relative h g x) a).symm.trans e
  have l : (g.labels x b) = h.labels x a := (g.labels x).apply_symm_apply _
  have z := g.assigned x b
  rw [t,l] at z
  exact ⟨_,mem_inter.mpr ⟨h.assigned x a,z⟩,(mem_through.mp (h.labels x a).property).2⟩

def shared (c d : Colouring n k q) (i j : Fin q) := (c i ∩ d j).image Subtype.val

theorem shared_mem : T.val ∈ shared c d i j ↔ T ∈ c i ∧ T ∈ d j := by
  simp [shared,T.property]

theorem shared_partition (h : Fills D U c) (g : Fills D U d) (i j : Fin q) :
    shared c d i j ∈ partitions k (pair (relative h g) i j) := by
  apply mem_partitions.mpr
  constructor
  · intro A m
    obtain ⟨T,_,rfl⟩ := mem_image.mp m
    exact T.property
  · intro A m B v e
    obtain ⟨T,t,rfl⟩ := mem_image.mp m
    obtain ⟨R,r,rfl⟩ := mem_image.mp v
    exact h.paint.proper i _ (mem_inter.mp t).1 _ (mem_inter.mp r).1
      (fun eq => e (congrArg Subtype.val eq))
  · ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨A,m,v⟩
      obtain ⟨T,t,rfl⟩ := mem_image.mp m
      exact rel_apply h g (mem_inter.mp t).1 (mem_inter.mp t).2 v
    · intro m
      obtain ⟨T,t,v⟩ := rel_use h g m
      exact ⟨_,mem_image_of_mem Subtype.val t,v⟩

end
end Designs.Resolvable.Omissions
