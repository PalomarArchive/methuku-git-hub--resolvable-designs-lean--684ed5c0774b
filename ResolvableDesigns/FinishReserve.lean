module

public import ResolvableDesigns.LastCells

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

variable {D P Q R : Family n k} {W X Y Z U : Board n r} {c : Colouring n k r}
  {q : Fin r → ℕ}

/-- Stage just before the remaining reserve is coloured. -/
structure Remainder (D P Q R : Family n k) (W X U : Board n r) (c : Colouring n k r) : Prop where
  inside : P ⊆ Q
  reserve : R ⊆ Q
  remaining : R ⊆ D \ P
  paint : Paint ((D \ P) \ R) (cells c) c
  away : ∀ i, Disjoint (cells c i) (W i)
  cover : ∀ i, cells c i ∪ W i ∪ X i = univ
  spare : ∀ i, U i ⊆ X i
  unused : ∀ i, Disjoint (cells c i) (U i)

theorem Remainder.total (s : Remainder D P Q R W X U c) (f : Flexible P W X Y)
    (pd : P ⊆ D) (hk : 0 < k) (size : n*r = D.card*k)
    (col : ∀ i, (cells c i).card + q i*k + ((W i).card + (Y i).card) = n) :
    ∑ i, q i = R.card := by
  have a := sum_congr (s₁ := univ) rfl (fun i _ => col i)
  rw [sum_add_distrib,sum_add_distrib,s.paint.total,← sum_mul,f.total,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,mul_comm r,size,
    ← add_mul,← add_mul] at a
  have b := Nat.eq_of_mul_eq_mul_right hk a
  have e := card_sdiff_add_card_eq_card s.remaining
  have g := card_sdiff_add_card_eq_card pd
  omega

theorem Remainder.finish (s : Remainder D P Q R W X U c) (f : Flexible P W X Y)
    (pd : P ⊆ D) (reg : ∀ x : Fin n, degree D {x} = r)
    (col : ∀ i, (cells c i).card + q i*k + ((W i).card + (Y i).card) = n)
    {e : Colouring n k r} (p : Paint R U e) (size : ∀ i, (e i).card = q i) :
    ∃ b : Colouring n k r, Named D b ∧
      Greedy.tickets (D \ Q) b ⊆ Greedy.tickets (D \ Q) c := by
  have joined := s.paint.combine p sdiff_disjoint
    (fun i => (s.unused i).mono_right (p.fits_cells i))
  rw [sdiff_union_of_subset s.remaining] at joined
  have away (i : Fin r) : Disjoint (cells (c ⊔ e) i) (W i) := by
    rw [cells_union]
    exact disjoint_union_left.mpr ⟨s.away i,(f.away i).symm.mono_left
      ((p.fits_cells i).trans (s.spare i))⟩
  have cover (i : Fin r) : cells (c ⊔ e) i ∪ W i ∪ X i = univ := by
    rw [cells_union]
    have m := union_subset_union (union_subset_union
      (show cells c i ⊆ cells c i ∪ cells e i from subset_union_left)
      (Subset.refl (W i))) (Subset.refl (X i))
    rw [s.cover] at m
    exact Subset.antisymm (subset_univ _) m
  have cols (i : Fin r) : (cells (c ⊔ e) i).card + (W i).card + (Y i).card = n := by
    rw [cells_union,card_union_of_disjoint ((s.unused i).mono_right (p.fits_cells i)),
      p.cell_count,size,add_assoc _ (W i).card,col]
  obtain ⟨b,hb,sub⟩ := f.finish reg pd s.inside joined away cover cols
  refine ⟨b,hb,sub.trans ?_⟩
  intro z hz
  obtain ⟨m,a,g⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨m,a,(mem_union.mp g).resolve_right fun u =>
    (mem_sdiff.mp a).2 (s.reserve (p.sub _ u))⟩

end
end Designs.Resolvable
