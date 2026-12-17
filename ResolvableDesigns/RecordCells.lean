module

public import ResolvableDesigns.TrimColumns

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}
  {T R : Face n k} {i j : Fin q} {B : Family n k}

def leftover (V : Finset (Fin n)) (A : Board n q) (d : Colouring n k q) : Board n q :=
  fun i => (V \ A i) \ cells d i

theorem leftover_sub (V : Finset (Fin n)) (A : Board n q) (d : Colouring n k q) (i : Fin q) :
    leftover V A d i ⊆ V := sdiff_subset.trans sdiff_subset

theorem leftover_fits (h : F ⊆ V) (a : Prescribes F A) (d : Colouring n k q) :
    Fits V (leftover V A d) A := by
  intro i x m
  exact mem_sdiff.mpr ⟨h (a.inside i m),fun p => (mem_sdiff.mp (mem_sdiff.mp p).1).2 m⟩

theorem leftover_eq (h : ∀ i, cells d i ⊆ V \ A i) :
    board (available V (leftover V A d) A) = cells d := by
  rw [available,board_colours]
  ext i x
  simp only [leftover,mem_sdiff]
  constructor
  · rintro ⟨⟨m,u⟩,t⟩
    exact by_contra fun r => u ⟨⟨m,t⟩,r⟩
  · intro l
    obtain ⟨m,v⟩ := mem_sdiff.mp (h i l)
    exact ⟨⟨m,fun r => r.2 l⟩,v⟩

theorem keep_fills (hk : 2 ≤ k) (u : c ∈ columns k (trim k V A)) :
    Fills (blocks (keep V B c))
      (available V (leftover V A (keep V B c)) A) (keep V B c) := by
  have e := leftover_eq (V := V) (A := A) (d := keep V B c)
    (fun i => (keep_within u i).trans (cut_sub _ _))
  exact ⟨e.symm ▸ keep_paint hk u (trim_sub _ _ _),e.symm⟩

variable {U : Fin n → Finset (Fin q)}

theorem fills_total (g : Fills D U d) : total U = copies d*k := by
  have e : colours (cells d) = U := by
    rw [g.all]
    ext;simp
  rw [← e,area_total,area,copies,sum_mul]
  exact sum_congr rfl fun i _ => g.paint.cell_count i

theorem leftover_size (hk : 2 ≤ k) (s : F ⊆ V) (a : Prescribes F A)
    (u : c ∈ columns k (trim k V A)) :
    area (leftover V A (keep V B c)) ≤ q*k + copies (dropped V B c)*k := by
  have h := trim_loss (k := k) (by omega) s a
  have t := available_total a (leftover_sub _ _ (keep V B c)) (leftover_fits s a _)
  rw [fills_total (keep_fills hk u)] at t
  rw [← column_size u,← keep_size V B c,add_mul] at h
  omega

end
end Designs.Resolvable.Omissions
