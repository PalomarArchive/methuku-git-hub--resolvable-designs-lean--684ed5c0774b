module

public import ResolvableDesigns.FinishReserve

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

open Greedy
variable {D P Q R : Family n k} {W X Y U : Board n r} {c : Colouring n k r}
  {q : Fin r → ℕ} {p C : ℝ}

theorem Remainder.complete (s : Remainder D P Q R W X U c) (f : Flexible P W X Y)
    (pd : P ⊆ D) (hk : 0 < k) (size : n*r = D.card*k)
    (reg : ∀ x : Fin n, degree D {x} = r) (ne : R.Nonempty)
    (col : ∀ i, (cells c i).card + q i*k + ((W i).card + (Y i).card) = n)
    {A : R → Finset (Fin r)}
    (h : Quota.Regular (fun T : R => palette U T.val) A (conflicts R) q p) :
    ∃ b : Colouring n k r, Named D b ∧ tickets (D \ Q) b ⊆ tickets (D \ Q) c := by
  have total := s.total f pd hk size col
  obtain ⟨e,paint,cnt⟩ := reserve_colour h total ne
  exact s.finish f pd reg col paint cnt

/-- The ordinary blocks and the reserve blocks used to cover the holes in
the main board have already been coloured. Only blocks outside Q need
to have their assigned colours recorded. -/
def Ready (D P Q : Family n k) (W X Y : Board n r) (z : Record n k r) : Prop :=
  ∃ (R : Family n k) (U : Board n r) (c : Colouring n k r) (q : Fin r → ℕ)
    (A : R → Finset (Fin r)) (p : ℝ),
    R.Nonempty ∧ Remainder D P Q R W X U c ∧ tickets (D \ Q) c ⊆ z ∧
    (∀ i, (cells c i).card + q i*k + ((W i).card + (Y i).card) = n) ∧
    Quota.Regular (fun T : R => palette U T.val) A (conflicts R) q p

/-- Exact correction of the reserve is deterministic. All probability
estimates after the preparation concern the other blocks. -/
theorem law_of_ready (f : Flexible P W X Y) (pd : P ⊆ D)
    (hk : 0 < k) (size : n*r = D.card*k)
    (reg : ∀ x : Fin n, degree D {x} = r) (hC : 0 ≤ C)
    (draw : Draw (Record n k r)) (cost : draw.Spread (C/r))
    (fill : ∀ i, ∃ e : Draw (Record n k r), e.Spread (C/r) ∧
      ∀ j, Ready D P Q W X Y (draw.value i ∪ e.value j)) :
    ColourLaw r (2*C) Q D := by
  apply colour_law_of_partial draw hC cost
  intro i
  obtain ⟨e,he,good⟩ := fill i
  refine ⟨e,he,?_⟩
  intro j
  obtain ⟨R,U,c,q,A,p,ne,s,tick,col,l⟩ := good j
  obtain ⟨b,hb,sub⟩ := s.complete f pd hk size reg ne col l
  exact ⟨b,hb,sub.trans tick⟩

end
end Designs.Resolvable
