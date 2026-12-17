module

public import ResolvableDesigns.SamplingScale

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Function
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] {d : ι → Draw α}
  {i : ι} {s : Finset ι} {x y : ι → α} {F : (ι → α) → ℝ} {b t u : ℝ}
variable {A : Finset β} {S : β → Finset ι} {P : ι → α → Prop} {p : ℝ}

/-- Count the objects for which every incident point passed its test. -/
def hits (A : Finset β) (S : β → Finset ι) (P : ι → α → Prop) [∀ i, DecidablePred (P i)]
    (x : ι → α) := A.filter fun z => ∀ j ∈ S z, P j (x j)

def count (A : Finset β) (S : β → Finset ι) (P : ι → α → Prop) [∀ i, DecidablePred (P i)]
    (x : ι → α) : ℝ := (hits A S P x).card

theorem count_mean (d : ι → Draw α) (A : Finset β) (S : β → Finset ι)
    (P : ι → α → Prop) [∀ i, DecidablePred (P i)] :
    mean (product d) (count A S P) = ∑ z ∈ A, ∏ i ∈ S z, (d i).prob (P i) := by
  classical
  unfold count
  rw [mean_count (product d) (hits A S P) A (fun _ => filter_subset _ _)]
  apply sum_congr rfl
  intro z m
  rw [← product_test d (S z) P]
  have e : (fun x => z ∈ hits A S P x) = fun x => ∀ j ∈ S z, P j (x j) :=
    funext fun x => propext (by simp [hits,m])
  exact le_antisymm (Draw.prob_le _ _ _ (fun x => (congrFun e x).mp))
    (Draw.prob_le _ _ _ (fun x => (congrFun e x).mpr))

theorem count_uniform {k : ℕ} (h : ∀ z ∈ A, (S z).card = k)
    [∀ i, DecidablePred (P i)] (g : ∀ i, (d i).prob (P i) = p) :
    mean (product d) (count A S P) = A.card*p^k := by
  rw [count_mean]
  simp_rw [g,prod_const]
  rw [sum_congr rfl (fun z m => congrArg (p^·) (h z m)),sum_const,nsmul_eq_mul]

theorem count_change [∀ i, DecidablePred (P i)] (m : ∀ i, ((A.filter fun z => i ∈ S z).card:ℝ) ≤ b) :
    Change (count A S P) b := by
  classical
  intro i x y e
  have sub : hits A S P x ⊆ hits A S P y ∪ A.filter (fun z => i ∈ S z) := by
    intro z v
    obtain ⟨u,h⟩ := mem_filter.mp v
    by_cases g : i ∈ S z
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨u,g⟩))
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨u,?_⟩))
    intro j t
    rw [← e j (fun l => g (l ▸ t))]
    exact h j t
  have le := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at le
  exact le.trans (add_le_add le_rfl (m i))

end
end Designs.Resolvable.Sampling
