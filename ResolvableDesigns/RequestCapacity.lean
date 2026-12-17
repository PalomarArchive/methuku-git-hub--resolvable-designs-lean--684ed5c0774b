module

public import ResolvableDesigns.Request

@[expose] public section
namespace Designs.Resolvable.Requests
open Finset
open scoped Classical
noncomputable section

open Batches Greedy Exchange
variable {ι : Type} {n k t q m r h H d : ℕ} {x : Fin n} {y : Fin r}
  {s S : Finset ι} {u v : ι} {K : Board n r} {F G D : Family n k}
  {a κ δ ε γ : ℝ}
variable {R : ι → Request n r} {c : Key r} {b : Bin r} {f : ι → ℕ} {j : ℕ}

theorem disjoint_sum {α β : Type} {U : Finset α} {C : Finset β} (V : β → Finset α)
    (sub : ∀ i ∈ C, V i ⊆ U)
    (ne : ∀ i ∈ C, ∀ j ∈ C, ∀ x ∈ V i, x ∈ V j → i = j) :
    ∑ i ∈ C, (V i).card ≤ U.card := by
  have z : (C : Set β).PairwiseDisjoint V := by
    intro i hi j hj h
    exact disjoint_left.mpr fun x a b => h (ne i hi j hj x a b)
  rw [← card_biUnion z]
  exact card_le_card (biUnion_subset.mpr sub)

def full (s : Finset ι) (R : ι → Request n r) (f : ι → ℕ) (h L : ℕ) (c : Key r) :=
  (range L).filter fun j => h ≤ (group s R f (c,j)).card

theorem full_bound (sub : s ⊆ S) (hh : 0 < h) (L : ℕ) :
    (full s R f h L c).card ≤ (atKey S R c).card/h := by
  apply (Nat.le_div_iff_mul_le hh).mpr
  rw [← smul_eq_mul,← sum_const]
  refine (sum_le_sum fun i u => (mem_filter.mp u).2).trans ?_
  apply disjoint_sum (fun i => group s R f (c,i))
  · intro i _ a z
    obtain ⟨a₁,a₂⟩ := mem_filter.mp z
    exact mem_filter.mpr ⟨sub a₁,congrArg Prod.fst a₂⟩
  · intro i _ j _ a z w
    exact congrArg Prod.snd ((mem_filter.mp z).2.symm.trans (mem_filter.mp w).2)

def conflicts (S : Finset ι) (R : ι → Request n r) (f : ι → ℕ) (i : ι) :=
  ((R i).ends).biUnion fun x => (point (colour S R (R i).i) R x).image f

theorem conflicts_bound (m : multiplicity S R d) :
    (conflicts S R f u).card ≤ 2*d := by
  apply card_biUnion_le.trans
  refine (sum_le_sum fun i _ => (card_image_le.trans (m i (R u).i))).trans ?_
  rw [sum_const,smul_eq_mul,Request.ends,card_pair (R u).ne]

theorem choose_slot (sub : s ⊆ S) (m : multiplicity S R d) (hh : 0 < h)
    (u : ι) (f : ι → ℕ) :
    ∃ j < slots S R h d (R u).key, (group s R f ((R u).key,j)).card < h ∧
      ∀ v ∈ s, index R f v = ((R u).key,j) → Disjoint (R u).ends (R v).ends := by
  let L := slots S R h d (R u).key
  let C := conflicts S R f u
  let B := full s R f h L (R u).key
  have lt : (C ∪ B).card < (range L).card := by
    apply lt_of_le_of_lt (card_union_le _ _)
    have a : C.card ≤ 2*d := conflicts_bound m
    have b : B.card ≤ (atKey S R (R u).key).card/h := full_bound sub hh L
    rw [card_range]
    unfold L slots
    omega
  obtain ⟨j,t,z⟩ := exists_mem_notMem_of_card_lt_card lt
  have e := not_or.mp (mt mem_union.mpr z)
  refine ⟨j,mem_range.mp t,lt_of_not_ge (fun g => e.2 (mem_filter.mpr ⟨t,g⟩)),?_⟩
  intro v w eq
  apply disjoint_left.mpr
  intro x a b
  have g : (R v).key = (R u).key := congrArg Prod.fst eq
  have e' : f v = j := congrArg Prod.snd eq
  have l : has (R v).key (R u).i := by rw [g];exact Or.inl rfl
  exact e.1 (mem_biUnion.mpr ⟨x,a,mem_image.mpr
    ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨sub w,l⟩,b⟩,e'⟩⟩)

end
end Designs.Resolvable.Requests
