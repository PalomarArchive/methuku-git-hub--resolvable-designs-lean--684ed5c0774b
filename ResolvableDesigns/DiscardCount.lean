module

public import ResolvableDesigns.OmissionWords

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}
  {a t : ℝ} {w : X}

/-- Hypotheses for the estimate on bad outcomes with a fixed board Z. -/
structure RecordOK (k : ℕ) (W : Finset X) (Y : X → Board n q) (V F : Finset (Fin n))
    (Z : Board n q) (C : ℝ) : Prop where
  order : 1 ≤ k
  setup : Parameters q (loss k) C
  words : W.Nonempty
  rows : ∀ w ∈ W, Prescribes F (Y w)
  pos : 0 < V.card
  inside : ∀ i, Z i ⊆ V
  small : (F.card:ℝ) + area Z ≤ loss k/2 * V.card

def used (q : ℕ) (V F : Finset (Fin n)) (Z : Board n q) :=
  q * V.card - (F.card + area Z)

def logCount (k : ℕ) (V F : Finset (Fin n)) (Z : Board n q) (C : ℝ) :=
  estimate k q V.card (used q V F Z) (F.card + area Z) C

namespace RecordOK

theorem sparse (g : RecordOK k W Y V F Z C) (h : w ∈ legal W Y V Z) :
    Sparse k (available V Z (Y w)) V C := by
  obtain ⟨p,f⟩ := mem_filter.mp h
  exact ⟨g.order,g.setup,g.pos,available_inside _ _ _,by
    rw [missing_eq (g.rows w p) g.inside f,Nat.cast_add]; exact g.small⟩

theorem total_eq (g : RecordOK k W Y V F Z C) (h : w ∈ legal W Y V Z) :
    total (available V Z (Y w)) = used q V F Z := by
  obtain ⟨p,f⟩ := mem_filter.mp h
  rw [used,← available_total (g.rows w p) g.inside f,add_assoc,Nat.add_sub_cancel]

theorem count (g : RecordOK k W Y V F Z C) (h : w ∈ legal W Y V Z) :
    ((bad k W Y V Z a).card:ℝ) *
      (∑ D ∈ bad k W Y V Z a, ((ways D (available V Z (Y w))).card:ℝ)^2) ≤
      exp (logCount k V F Z C) := by
  have u := (g.sparse h).maskcount
  obtain ⟨p,f⟩ := mem_filter.mp h
  rw [g.total_eq h,missing_eq (g.rows w p) g.inside f,squares,Nat.cast_sum] at u
  refine le_trans ?_ u
  simp only [Nat.cast_pow]
  have b := bad_sub (k := k) (a := a) g.rows h
  exact mul_le_mul (Nat.cast_le.mpr (card_le_card b))
    (sum_le_sum_of_subset_of_nonneg b (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem discard_sum (g : RecordOK k W Y V F Z C) :
    (∑ D ∈ bad k W Y V Z a, ∑ w ∈ legal W Y V Z,
      ((ways D (available V Z (Y w))).card:ℝ)) ≤
    W.card * exp ((logCount k V F Z C-a)/2) :=
  few_exp (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    (fun _ h => few_support h) (fun _ h => g.count h)

end RecordOK

end
end Designs.Resolvable.Omissions
