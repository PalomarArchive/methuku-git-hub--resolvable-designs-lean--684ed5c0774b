module

public import ResolvableDesigns.QuotaCut
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Resolvable.Quota
open Finset
open scoped Classical
noncomputable section

variable {β ι : Type} [Fintype ι] [DecidableEq β] [DecidableEq ι]
  {L : β → Finset ι} {N : β → Finset β} {q : ι → ℕ} {c : ι → Finset β}
  {S : Finset ι} {A : β → Finset ι} {d a z w l E M : ℕ}

/-- The sublists A can omit the exceptional blocks. -/
def choices (A : β → Finset ι) (S : Finset ι) (x : β) := (S ∩ A x).card

def links (A : β → Finset ι) (X : Finset β) (S : Finset ι) :=
  ∑ x ∈ X, choices A S x

omit [Fintype ι] [DecidableEq β] in
theorem transpose (A : β → Finset ι) (X : Finset β) (S : Finset ι) :
    links A X S = ∑ i ∈ S, (X.filter fun x => i ∈ A x).card := by
  simp only [links,choices,← filter_mem_eq_inter,card_filter]
  exact sum_comm

omit [DecidableEq β] in
theorem links_split (A : β → Finset ι) (X : Finset β) (S : Finset ι) :
    links A X S + links A X Sᶜ = ∑ x ∈ X, (A x).card := by
  rw [links,links,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold choices
  rw [← card_union_of_disjoint (disjoint_compl_right.mono inter_subset_left inter_subset_left),
    ← union_inter_distrib_right,union_compl,univ_inter]

/-- An exterior block has at most d options among the reached colours. -/
theorem Blocked.exterior (h : Blocked L N q c S) {x : β}
    (out : x ∉ S.biUnion c) (sub : A x ⊆ L x) (degree : (N x).card ≤ d) :
    choices A S x ≤ d := by
  have f (i : ↥(S ∩ A x)) : ∃ y ∈ c i.val, y ∈ N x :=
    h.wall x out _ (mem_inter.mp i.property).1 (sub (mem_inter.mp i.property).2)
  choose y hy m using f
  have inj : Function.Injective y := by
    intro i j e
    exact Subtype.ext (h.valid.unique _ _ _ (hy i) (e.symm ▸ hy j))
  have ct := card_le_card_of_injOn y (s := univ) (t := N x) (fun i _ => m i) inj.injOn
  rw [card_univ,Fintype.card_coe] at ct
  exact ct.trans degree

theorem Blocked.large_complement (h : Blocked L N q c S)
    (degree : ∀ x, (N x).card ≤ d) (lower : ∀ x, a+d ≤ (L x).card) :
    a ≤ Sᶜ.card := by
  obtain ⟨x,hx⟩ := h.missing
  have out : x ∉ S.biUnion c := fun m =>
    hx (biUnion_subset_biUnion_of_subset_left c (subset_univ _) m)
  have upper := h.exterior out (Subset.refl (L x)) (degree x)
  have sub : L x ⊆ Sᶜ ∪ (S ∩ L x) := by
    intro i hi
    by_cases e : i ∈ S
    · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨e,hi⟩))
    · exact mem_union.mpr (Or.inl (mem_compl.mpr e))
  have f := (lower x).trans ((card_le_card sub).trans (card_union_le _ _))
  unfold choices at upper
  omega

end
end Designs.Resolvable.Quota
