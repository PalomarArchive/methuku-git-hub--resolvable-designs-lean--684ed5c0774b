module

public import ResolvableDesigns.WeightedGraph

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {V β : Type} [DecidableEq V] {b : ℕ} {c : ℝ}

namespace Graph
variable {H : Graph V β} {M : Finset β} {A T : Finset V} {v : V}


def weight (H : Graph V β) (A : Finset V) := ∑ e ∈ H.edges A, H.w e
def loss (H : Graph V β) (A T : Finset V) := H.weight A - H.weight (A \ T)

theorem loss_sum (H : Graph V β) (A T : Finset V) :
    H.loss A T = ∑ f ∈ H.edges A with ¬Disjoint (H.pts f) T, H.w f := by
  have e : H.edges (A \ T) = (H.edges A).filter (fun f => Disjoint (H.pts f) T) := by
    ext f
    simp only [edges,mem_filter,subset_sdiff,and_assoc]
  rw [loss,weight,weight,e,sub_eq_iff_eq_add',sum_filter_add_sum_filter_not]

theorem loss_singleton (H : Graph V β) (A : Finset V) (v : V) :
    H.loss A {v} = H.through A v := by
  simp [loss_sum,through,incident]

theorem loss_insert (H : Graph V β) (A T : Finset V) (v : V) :
    H.loss A (insert v T) = H.loss A T + H.through (A \ T) v := by
  have eq : A \ insert v T = (A \ T) \ {v} := by
    ext y
    simp only [mem_sdiff,mem_insert,mem_singleton]
    tauto
  rw [← loss_singleton,loss,loss,loss,eq]
  ring

/-- Insert the points of T one by one. The discrepancy at a new point
is the loss already incurred in its link. -/
theorem Unit.loss_estimate (a : H.Unit b c) (hc : 0 ≤ c)
    {d e : ℝ} (sub : A ⊆ H.U) (close : ∀ v ∈ A, |H.through A v - d| ≤ e)
    (part : T ⊆ A) (size : T.card ≤ b) :
    |H.loss A T - T.card*d| ≤ T.card*(e + b*c) := by
  induction T using Finset.induction_on with
  | empty => simp [loss]
  | @insert x T hx ih =>
    obtain ⟨mem,part⟩ := insert_subset_iff.mp part
    rw [card_insert_of_notMem hx] at size
    have l := Nat.le_of_succ_le size
    have u := ih part l
    have g := (a.test hc (sub mem)).loss hc A l
    rw [link_value _ _ mem,link_value _ _ (mem_sdiff.mpr ⟨mem,hx⟩)] at g
    have v := abs_le.mp (close x mem)
    have est : |H.through (A \ T) x - d| ≤ e+b*c := by
      rw [abs_le]
      constructor <;> linarith
    rw [loss_insert,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_mul,one_mul,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add u est)

end Graph

end
end Designs.Resolvable.Nibble
