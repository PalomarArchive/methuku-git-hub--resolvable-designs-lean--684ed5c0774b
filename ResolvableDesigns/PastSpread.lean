module

public import ResolvableDesigns.StageUnion

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

variable {Ω β ι : Type} [DecidableEq β] [DecidableEq ι]

/-- Conditional bound on retained histories. The denominator uses the
mass at the start of the stage, not the mass surviving its tests. -/
def Next (S G : Finset Ω) (w : Ω → ℝ) (h : Ω → ι) (E : Ω → Finset β) (q : ℝ) : Prop :=
  ∀ i ∈ S.image h, ∀ T : Finset β,
    (∑ x ∈ G with h x = i ∧ T ⊆ E x, w x) ≤ (∑ x ∈ S with h x = i, w x) * q^T.card

theorem Next.joint {S G : Finset Ω} {w : Ω → ℝ} {h : Ω → ι} {E : Ω → Finset β}
    {q : ℝ} (step : Next S G w h E q) (sub : G ⊆ S)
    (D : ι → Finset β) (U T : Finset β) :
    (∑ x ∈ G with U ⊆ D (h x) ∧ T ⊆ E x, w x) ≤
      (∑ x ∈ S with U ⊆ D (h x), w x) * q^T.card := by
  let I := (S.image h).filter fun i => U ⊆ D i
  have a (x : Ω) (hx : x ∈ G.filter (fun x => U ⊆ D (h x) ∧ T ⊆ E x)) : h x ∈ I :=
    mem_filter.mpr ⟨mem_image_of_mem _ (sub (mem_filter.mp hx).1),(mem_filter.mp hx).2.1⟩
  have b (x : Ω) (hx : x ∈ S.filter (fun x => U ⊆ D (h x))) : h x ∈ I :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  rw [← sum_fiberwise_of_maps_to (g := h) a, ← sum_fiberwise_of_maps_to (g := h) b,sum_mul]
  apply sum_le_sum
  intro i hi
  obtain ⟨m,u⟩ := mem_filter.mp hi
  have e (x : Ω) (hx : h x = i) : U ⊆ D (h x) := hx.symm ▸ u
  rw [filter_filter,filter_filter]
  have l : (fun x => (U ⊆ D (h x) ∧ T ⊆ E x) ∧ h x = i) =
      (fun x => h x = i ∧ T ⊆ E x) := by
    funext x
    exact propext ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨e x z.1,z.2⟩,z.1⟩⟩
  have r : (fun x => U ⊆ D (h x) ∧ h x = i) = (fun x => h x = i) := by
    funext x
    exact propext ⟨And.right,fun z => ⟨e x z,z⟩⟩
  simp only [l,r]
  exact step i m T

theorem Next.union {S G : Finset Ω} {w : Ω → ℝ} {h : Ω → ι} {E : Ω → Finset β}
    {q : ℝ} (step : Next S G w h E q) (sub : G ⊆ S) (pos : ∀ x ∈ G, 0 ≤ w x)
    (hq : 0 ≤ q) (D : ι → Finset β)
    (past : ∀ U : Finset β, (∑ x ∈ S with U ⊆ D (h x), w x) ≤ q^U.card)
    (T : Finset β) :
    (∑ x ∈ G with T ⊆ D (h x) ∪ E x, w x) ≤ (2*q)^T.card :=
  union_spread G w pos (fun x => D (h x)) E (fun U V _ =>
    (step.joint sub D U V).trans (mul_le_mul_of_nonneg_right (past U) (by positivity))) T

end
end Designs.Resolvable.Batches
