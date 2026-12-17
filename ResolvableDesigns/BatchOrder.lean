module

public import ResolvableDesigns.Assignment

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

variable {Ω ι α β : Type} [LinearOrder ι] [DecidableEq α] [DecidableEq β]

/-- One batch conditional on earlier block tests. There is no conditioning
on future visits or on the final success event. -/
def BatchStep (S : Finset Ω) (w : Ω → ℝ) (D : Ω → Finset (β × ι))
    (U : β → ι → Finset α) (p a : ℝ) :=
  ∀ i : ι, ∀ F H : Finset (β × ι), (∀ z ∈ F, z.2 < i) → (∀ z ∈ H, z.2 = i) →
    (∑ x ∈ S with F ∪ H ⊆ D x, w x) ≤
      (∑ x ∈ S with F ⊆ D x, w x) * (p^H.card * a^(need U H).card)

/-- Bound one complete assignment by eliminating the last nonempty
batch first. Repeated points within a batch contribute only once. -/
theorem BatchStep.fixed {S : Finset Ω} {w : Ω → ℝ} {D : Ω → Finset (β × ι)}
    {U : β → ι → Finset α} {p a : ℝ} (step : BatchStep S w D U p a)
    (mass : ∑ x ∈ S, w x ≤ 1) (hp : 0 ≤ p) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (R : Finset (β × ι)) :
    (∑ x ∈ S with R ⊆ D x, w x) ≤ p^R.card * a^(need U R).card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with e|ne
    · subst R
      simpa [need] using mass
    obtain ⟨z,hz,top⟩ := exists_max_image R Prod.snd ne
    let F := R.filter fun y => y.2 < z.2
    let H := R.filter fun y => y.2 = z.2
    have eq : F ∪ H = R := by
      ext y
      simp only [F,H,mem_union,mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun h =>
        (top y h).lt_or_eq.imp (fun s => ⟨h,s⟩) (fun s => ⟨h,s⟩)⟩
    have dj : Disjoint F H := disjoint_left.mpr fun _ hf hh =>
      (mem_filter.mp hf).2.ne (mem_filter.mp hh).2
    have sub : F ⊂ R := ⟨filter_subset _ _,fun h => lt_irrefl _ (mem_filter.mp (h hz)).2⟩
    have s := step z.2 F H (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2)
    rw [eq] at s
    refine s.trans ((mul_le_mul_of_nonneg_right (ih F sub) (by positivity)).trans ?_)
    have size : (need U R).card ≤ (need U F).card + (need U H).card := by
      rw [← eq,need,union_biUnion]
      exact card_union_le _ _
    rw [mul_mul_mul_comm,← pow_add,← pow_add,← card_union_of_disjoint dj,eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha' size) (by positivity)

theorem BatchStep.retained {S G : Finset Ω} {w : Ω → ℝ} {D : Ω → Finset (β × ι)}
    {U : β → ι → Finset α} {p a : ℝ} (step : BatchStep S w D U p a)
    (mass : ∑ x ∈ S, w x ≤ 1) (hw : ∀ x ∈ S, 0 ≤ w x) (sub : G ⊆ S)
    (hp : 0 ≤ p) (ha : 0 ≤ a) (ha' : a ≤ 1) (R : Finset (β × ι)) :
    (∑ x ∈ G with R ⊆ D x, w x) ≤ p^R.card * a^(need U R).card :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
    (fun x hx _ => hw x (mem_filter.mp hx).1)).trans (step.fixed mass hp ha ha' R)

end
end Designs.Resolvable.Batches
