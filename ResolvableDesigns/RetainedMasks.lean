module

public import ResolvableDesigns.GoodRecords
public import ResolvableDesigns.OutputLaw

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
open Greedy
variable {B : Family n k} {η ε : ℝ}
  {β ρ : ℝ} {M : ℕ}

/-- All words counted here use the same family D and the same leftover Z. -/
structure Supports (W : Finset X) (Y : X → Board n q) (V F : Finset (Fin n))
    (B : Family n k) (ω ε : ℝ) (D : Family n k) : Prop where
  internal : ∀ T ∈ D, T.val ⊆ V
  avoids : Disjoint D B
  linear : IsPacking 2 D
  many : ∃ Z : Board n q, (∀ i, Z i ⊆ V) ∧ (area Z:ℝ) ≤ ε*V.card ∧
    W.card*exp (-(ω*F.card)) ≤ ((possible D W Y V Z).card:ℝ)

theorem Input.supports (d : Input k W Y V F) {u : d.trial.Ω} (h : d.good B ω ε u) :
    Supports W Y V F B ω ε (d.result B u) := by
  refine ⟨?_,keep_disjoint _ _ _,keep_linear (d.raw_valid u) (trim_sub _ _ _),
    d.record B u,leftover_sub _ _ _,h.1,le_of_not_gt h.2⟩
  intro T ht
  obtain ⟨i,_,v⟩ := mem_biUnion.mp ht
  exact within_of_columns (d.raw_valid u) (trim_sub _ _ _) (i := i) (keep_sub _ _ _ _ v)

theorem retained_masks (g : Budget k q V.card C ω β ρ ε η t)
    (r : Range V F β ρ) (hw : W.Nonempty) (a : ∀ w ∈ W, Prescribes F (Y w))
    (b : (B.card:ℝ) ≤ η*(V.card:ℝ)^k) :
    ∃ d : Draw (Family n k), d.Spread (2*(q*rate k V.card)) ∧
      ∀ i, Supports W Y V F B ω ε (d.value i) := by
  let d := input_of_range g r hw a
  let G := univ.filter (d.good B ω ε)
  have u (D : Family n k) : (∑ i ∈ G with D ⊆ d.result B i, d.trial.w i) ≤
      (q*rate k V.card)^D.card :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ G))
      (fun i _ _ => (d.trial.pos i).le)).trans (d.spread B D)
  have p := mul_nonneg (Nat.cast_nonneg q) (rate_pos k g.pos).le
  obtain ⟨S,w,pos,mass,z,ok⟩ := Batches.output_law G d.trial.w (d.result B)
    (fun i _ => d.trial.pos i) (d.success g r b) p u (Supports W Y V F B ω ε)
    (fun i h => d.supports (mem_filter.mp h).2)
  exact ⟨⟨S,Subtype.val,w,pos,mass⟩,z,ok⟩

end
end Designs.Resolvable.Omissions
