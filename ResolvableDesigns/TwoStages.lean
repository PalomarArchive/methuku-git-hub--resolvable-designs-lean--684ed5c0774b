module

public import ResolvableDesigns.BatchOrder
public import ResolvableDesigns.BatchPoints

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

variable {Ω ι α β : Type} [LinearOrder ι] [DecidableEq α] [DecidableEq β]

/-- First select the internal points and then sample the blocks in those
points. Both conditional estimates refer to histories before this batch. -/
theorem step_of_two_stages (S : Finset Ω) (w : Ω → ℝ) (D : Ω → Finset (β × ι))
    (U : β → ι → Finset α) (V : Ω → ι → Finset α) {a p : ℝ}
    (hp : 0 ≤ p)
    (pointsBound : ∀ i : ι, ∀ F : Finset (β × ι), (∀ z ∈ F, z.2 < i) →
      ∀ T, (∑ x ∈ S with F ⊆ D x ∧ T ⊆ V x i, w x) ≤
        (∑ x ∈ S with F ⊆ D x, w x) * a^T.card)
    (inside : ∀ i : ι, ∀ F H : Finset (β × ι), (∀ z ∈ F, z.2 < i) →
      (∀ z ∈ H, z.2 = i) → (∑ x ∈ S with F ∪ H ⊆ D x, w x) ≤
        (∑ x ∈ S with F ⊆ D x ∧ need U H ⊆ V x i, w x) * p^H.card) :
    BatchStep S w D U p a := by
  intro i F H hf hh
  refine (inside i F H hf hh).trans ?_
  apply (mul_le_mul_of_nonneg_right (pointsBound i F hf (need U H)) (pow_nonneg hp _)).trans_eq
  ring

variable {n k : ℕ}

/-- The visits restriction is imposed on G only. The estimates on individual
batches are on S, before any conditioning on that restriction. -/
theorem retained_spread (S G : Finset Ω) (sub : G ⊆ S)
    (w : Ω → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) (mass : ∑ x ∈ S, w x ≤ 1)
    (D : Ω → Finset (Face n k × ι)) (A : Finset ι) (B : ι → Finset (Fin n))
    (V : Ω → ι → Finset (Fin n))
    (legal : ∀ x ∈ G, ∀ z ∈ D x, z.2 ∈ slots A B z.1.val ∧ z.1.val \ B z.2 ⊆ V x z.2)
    {a p b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (step : BatchStep S w D (required B) p a)
    (visits : ∀ x ∈ G, Visits k A B (V x) a b c) (T : Family n k) :
    (∑ x ∈ G with T ⊆ (D x).image Prod.fst, w x) ≤
      (p * (2^k * a^k * b + k * (2^(k-1) * a^(k-1) * c)))^T.card :=
  spread G w (fun x hx => hw x (sub hx)) D A B V legal ha ha' hp hb hc
    (step.retained mass hw sub hp ha ha') visits T

end
end Designs.Resolvable.Batches
