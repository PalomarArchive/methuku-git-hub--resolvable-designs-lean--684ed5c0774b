module

public import ResolvableDesigns.PastSpread
public import ResolvableDesigns.OutputLaw

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

variable {n k t v : ℕ} {ν C q : ℝ} {F : Family n k}

/-- The distribution on histories before discarding the failures.
R is the reserve, Z the central blocks and E the batches. The choice of
an actual resolution can depend on the completion. -/
structure Histories (n k t v : ℕ) (ν C q : ℝ) (F : Family n k) where
  Ω : Type
  S : Finset Ω
  H : Finset Ω
  G : Finset Ω
  hs : H ⊆ S
  gh : G ⊆ H
  w : Ω → ℝ
  pos : ∀ x ∈ S, 0 < w x
  mass : 1 ≤ 2 * ∑ x ∈ G, w x
  R : Ω → Family n k
  Z : Ω → Family n k
  E : Ω → Family n k
  reserve : ∀ T, (∑ x ∈ S with T ⊆ R x, w x) ≤ q^T.card
  central : Next S H w R Z q
  batches : Next H G w (fun x => R x ∪ Z x) E (2*q)
  legal : ∀ x ∈ G, IsPacking t (R x ∪ Z x ∪ E x) ∧ Disjoint (R x ∪ Z x ∪ E x) F ∧
    (delta (t-1) (R x ∪ Z x ∪ E x) : ℝ) ≤ ν * n
  finish : ∀ x ∈ G, ∀ D, IsDesign t v D → R x ∪ Z x ∪ E x ⊆ D →
    ColourLaw (classes n k t v) C (R x ∪ Z x ∪ E x) D

/-- Uncoloured coefficient after summing over all possible origins. -/
theorem Histories.spread (h : Histories n k t v ν C q F) (hq : 0 ≤ q) (T : Family n k) :
    (∑ x ∈ h.G with T ⊆ h.R x ∪ h.Z x ∪ h.E x, h.w x) ≤ (2*(2*q))^T.card := by
  have pos (x : h.Ω) (hx : x ∈ h.H) := (h.pos x (h.hs hx)).le
  exact h.batches.union h.gh (fun x hx => pos x (h.gh hx)) (by positivity) id
    (h.central.union h.hs pos hq id h.reserve) T

/-- What is required before conditioning, with arbitrary positive input
coefficient. The output law obtained below is on packings. -/
def Construction : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v →
    ∀ ν ε : ℝ, 0 < ν → 0 < ε →
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, k ∣ n → Admissible n k t v →
      ∀ F : Family n k, (delta 1 F : ℝ) ≤ η * (n : ℝ)^(k-1) →
        Nonempty (Histories n k t v ν C (ε / (n : ℝ)^d k t) F)

theorem construction_prepares (h : Construction) : Preparation := by
  intro k t v hk ht hv ν ε hν hε
  obtain ⟨C,η,hC,hη,m,prep⟩ := h k t v hk ht hv ν (ε/8) hν (by positivity)
  refine ⟨C,η,hC,hη,m,?_⟩
  intro n hn dvd adm F small
  obtain ⟨p⟩ := prep n hn dvd adm F small
  let q := ε/8 / (n : ℝ)^d k t
  have hq : 0 ≤ q := by unfold q; positivity
  have eq : ε / (n : ℝ)^d k t = 2*(2*(2*q)) := by unfold q; ring
  rw [eq]
  refine output_law p.G p.w (fun x => p.R x ∪ p.Z x ∪ p.E x)
    (fun x hx => p.pos x (p.hs (p.gh hx))) p.mass (by positivity) (p.spread hq)
    (fun Q => IsPacking t Q ∧ Disjoint Q F ∧ (delta (t-1) Q : ℝ) ≤ ν * n ∧
      ∀ D, IsDesign t v D → Q ⊆ D → ColourLaw (classes n k t v) C Q D) ?_
  intro x hx
  obtain ⟨a,b,c⟩ := p.legal x hx
  exact ⟨a,b,c,p.finish x hx⟩

theorem proposition_of_construction (h : Construction) : PropositionTwo :=
  proposition_of_preparation (construction_prepares h)

end
end Designs.Resolvable.Batches
