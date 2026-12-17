module

public import ResolvableDesigns.QuotaScale
public import ResolvableDesigns.Tickets

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

abbrev Board (n r : ℕ) := Fin r → Finset (Fin n)
abbrev Colouring (n k r : ℕ) := Fin r → Family n k

def cells (c : Colouring n k r) : Board n r := fun i => (c i).biUnion Subtype.val

def palette (Y : Board n r) (T : Face n k) :=
  univ.filter fun i => T.val ⊆ Y i

/-- A partial resolution on the specified blocks. -/
structure Paint (D : Family n k) (Y : Board n r) (c : Colouring n k r) : Prop where
  covers : univ.biUnion c = D
  unique : ∀ i j, ∀ T ∈ c i, T ∈ c j → i = j
  proper : ∀ i, ∀ T ∈ c i, ∀ U ∈ c i, T ≠ U → Disjoint T.val U.val
  fits : ∀ i, ∀ T ∈ c i, T.val ⊆ Y i

variable {D E : Family n k} {Y Z : Board n r} {c e : Colouring n k r}

theorem cell_mem {i : Fin r} {x : Fin n} :
    x ∈ cells c i ↔ ∃ T ∈ c i, x ∈ T.val := mem_biUnion

theorem Paint.sub (h : Paint D Y c) (i : Fin r) : c i ⊆ D := by
  intro T ht
  rw [← h.covers]
  exact mem_biUnion.mpr ⟨i,mem_univ _,ht⟩

theorem Paint.fits_cells (h : Paint D Y c) (i : Fin r) : cells c i ⊆ Y i := by
  intro x hx
  obtain ⟨T,ht,m⟩ := cell_mem.mp hx
  exact h.fits i T ht m

theorem Paint.cell_count (h : Paint D Y c) (i : Fin r) :
    (cells c i).card = (c i).card*k := by
  rw [cells,card_biUnion]
  · rw [sum_congr rfl (fun T _ => T.property),sum_const,smul_eq_mul]
  · exact fun _ ha _ hb ne => h.proper i _ ha _ hb ne

theorem Paint.degree (h : Paint D Y c) (i : Fin r) (x : Fin n) :
    degree (c i) {x} = if x ∈ cells c i then 1 else 0 := by
  split
  next mem =>
    obtain ⟨T,ht,hx⟩ := cell_mem.mp mem
    apply card_eq_one.mpr
    refine ⟨T,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr
      ⟨ht,singleton_subset_iff.mpr hx⟩,?_⟩⟩
    intro U hu
    obtain ⟨hu,sub⟩ := mem_filter.mp hu
    by_contra ne
    exact disjoint_left.mp (h.proper i U hu T ht ne) (singleton_subset_iff.mp sub) hx
  next no =>
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun T ht => no (cell_mem.mpr
      ⟨_,(mem_filter.mp ht).1,singleton_subset_iff.mp (mem_filter.mp ht).2⟩)

theorem Paint.named (h : Paint D Y c) (all : ∀ i, cells c i = univ) : Named D c := by
  refine ⟨fun i x => ?_, fun i j ne => ?_,h.covers⟩
  · rw [h.degree,all,ite_eq_left (mem_univ _)]
  · exact disjoint_left.mpr fun T ht hu => ne (h.unique _ _ T ht hu)

end
end Designs.Resolvable
