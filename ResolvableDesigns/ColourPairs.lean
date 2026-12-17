module

public import ResolvableDesigns.ColourEdges

@[expose] public section
namespace Designs.Resolvable.Colour
open Finset Designs.Resolvable.Patch Designs.Resolvable.Greedy
open Designs.Resolvable.Fractional Designs.Resolvable.Nibble
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k} {P R : Family n k}
  {p : Weights n k r} {G : Record n k r} {j : Fin r}
  {S : Record n k r} {a b : Vertex n k r}

theorem cross (m : ∀ e ∈ S, Sum.inl T ∈ points e)
    (s : ∀ e ∈ S, Sum.inr (x,i) ∈ points e) : S.card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  exact Prod.ext (((block_mem _).mp (m e he)).symm.trans ((block_mem _).mp (m f hf)))
    (((cell_mem _).mp (s e he)).2.symm.trans ((cell_mem _).mp (s f hf)).2)

theorem pair_count (a₁ : A ⊆ D) (pair : ∀ x y, x ≠ y → (both D x y).card = h)
    (hp : 1 ≤ h) (ne : a ≠ b) :
    ((graph A B p).E.filter fun e => a ∈ points e ∧ b ∈ points e).card ≤ h := by
  let S := (graph A B p).E.filter fun e => a ∈ points e ∧ b ∈ points e
  change S.card ≤ h
  have m (e : Edge n k r) (he : e ∈ S) := (mem_filter.mp he).2.1
  have s (e : Edge n k r) (he : e ∈ S) := (mem_filter.mp he).2.2
  have sub (e : Edge n k r) (he : e ∈ S) := a₁ (edge.mp (mem_filter.mp he).1).1
  rcases S.eq_empty_or_nonempty with no|⟨e,he⟩
  · rw [no,card_empty];exact Nat.zero_le _
  rcases a with T|⟨x,i⟩ <;> rcases b with U|⟨y,j⟩
  · exact (ne (congrArg Sum.inl (((block_mem _).mp (m e he)).trans
      ((block_mem _).mp (s e he)).symm))).elim
  · exact (cross m s).trans hp
  · exact (cross s m).trans hp
  · have im (f : Edge n k r) (hf : f ∈ S) := (cell_mem _).mp (m f hf)
    have jm (f : Edge n k r) (hf : f ∈ S) := (cell_mem _).mp (s f hf)
    have xy : x ≠ y := fun eq => ne (congrArg Sum.inr
      (Prod.ext eq ((im e he).2.trans (jm e he).2.symm)))
    rw [← pair x y xy]
    exact card_le_card_of_injOn Prod.fst
      (fun f hf => mem_filter.mpr ⟨sub f hf,(im f hf).1,(jm f hf).1⟩)
      (fun f hf g hg eq => Prod.ext eq ((im f hf).2.symm.trans (im g hg).2))

theorem graph_unit (w : UnitWeights A B p) (a₁ : A ⊆ D)
    (pair : ∀ x y, x ≠ y → (both D x y).card = h)
    (hp : 1 ≤ h) {c : ℝ} (bound : (h : ℝ)*(2/r) ≤ c) :
    (graph A B p).Unit (k+1) c := by
  refine ⟨fun e _ => point_size e,points_sub,?_,unit_total w,?_⟩
  · intro e he
    obtain ⟨u,v⟩ := edge.mp he
    exact (w.range _ u _ v).1
  · intro a b ne
    unfold Graph.codeg
    have u := pair_count (B := B) (p := p) a₁ pair hp ne
    refine le_trans ?_ bound
    have l := sum_le_sum fun e (he : e ∈ (graph A B p).E.filter
        (fun e => a ∈ points e ∧ b ∈ points e)) =>
      (w.range e.1 (edge.mp (mem_filter.mp he).1).1 e.2 (edge.mp (mem_filter.mp he).1).2).2
    rw [sum_const,nsmul_eq_mul] at l
    exact l.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) (by positivity))

end
end Designs.Resolvable.Colour
