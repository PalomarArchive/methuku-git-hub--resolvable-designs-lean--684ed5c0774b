module

public import ResolvableDesigns.AfterReserve

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k r : ℕ} {D Q : Family n k} {C : ℝ}

/-- A record of block colours, possibly for a partial colouring. -/
abbrev Record (n k r : ℕ) := Finset (Face n k × Fin r)

/-- The restriction of a named resolution to the specified blocks. -/
def tickets (X : Family n k) (c : Fin r → Family n k) : Record n k r :=
  univ.filter fun z => z.1 ∈ X ∧ z.1 ∈ c z.2

theorem ticket_count {c : Fin r → Family n k} (h : Named D c) {X : Family n k} (sub : X ⊆ D) :
    (tickets X c).card = X.card := by
  apply card_bij (fun z _ => z.1)
  · exact fun z hz => (mem_filter.mp hz).2.1
  · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb e
    change a = b at e
    subst b
    have ij : i = j := by
      by_contra ne
      exact disjoint_left.mp (h.2.1 ne) (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.2
    rw [ij]
  · intro T ht
    have m := sub ht
    rw [← h.2.2] at m
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp m
    exact ⟨(T,i),mem_filter.mpr ⟨mem_univ _,ht,hi⟩,rfl⟩

/-- Once the colours of D minus Q have been recorded, any rule for
completing the resolution suffices. The rule can be deterministic. -/
theorem colour_law_of_records (p : Draw (Record n k r))
    (cost : p.Spread (C/r))
    (extend : ∀ i, ∃ c : Fin r → Family n k, Named D c ∧ tickets (D \ Q) c ⊆ p.value i) :
    ColourLaw r C Q D := by
  choose f named ok using extend
  let A := univ.image f
  let w := fun c => ∑ i with f i = c, p.w i
  refine ⟨A,w,?_,?_,?_,?_⟩
  · intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact named i
  · exact fun _ _ => sum_nonneg fun i _ => (p.pos i).le
  · exact (sum_fiberwise_of_maps_to (g := f) (t := A)
      (fun i h => mem_image_of_mem _ h) _).trans p.mass
  · intro c hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    have a := cost (tickets (D \ Q) (f j))
    rw [ticket_count (named j) sdiff_subset] at a
    refine le_trans ?_ a
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (p.pos i).le)
    intro i hi
    have e := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,e ▸ ok i⟩

/-- It suffices to prove spread for the partial matching and for the
greedy colours of the remaining ordinary blocks. No probability estimates
for subsequent changes confined to Q are needed for Proposition 2. -/
theorem colour_law_of_partial (p : Draw (Record n k r)) (hC : 0 ≤ C)
    (cost : p.Spread (C/r))
    (fill : ∀ i, ∃ e : Draw (Record n k r), e.Spread (C/r) ∧
      ∀ j, ∃ c : Fin r → Family n k, Named D c ∧ tickets (D \ Q) c ⊆ p.value i ∪ e.value j) :
    ColourLaw r (2*C) Q D := by
  choose e hp finish using fill
  apply colour_law_of_records (p.bind e (· ∪ ·))
  · rw [mul_div_assoc]
    exact Draw.Spread.join (by positivity) cost hp
  · rintro ⟨i,j⟩
    exact finish i j

end
end Designs.Resolvable.Greedy
