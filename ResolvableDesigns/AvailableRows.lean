module

public import ResolvableDesigns.ReservedCells

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange
variable {ι : Type} {n k t m q r w L b c : ℕ} {a p η κ C ε : ℝ}
  {S A : Finset ι} {i j : ι} {x : Fin n} {y : Fin r} {V : Finset (Fin n)}
  {D G F : Family n k} {h : Journal ι n k} {K : Board n r} {e : Entry n k}
variable {J : ι → Task n r q}

theorem Capacity.locked_bound (cap : Capacity A J K m w b c)
    (sub : S ⊆ A) (size : ∀ i ∈ S, (h.points i).card = m) (y : Fin r) :
    6*q*(Batches.locked J K h S y).card ≤ n := by
  refine le_trans ?_ (cap.locked y)
  apply Nat.mul_le_mul_left
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine card_biUnion_le.trans ?_
  unfold atName
  rw [sum_congr rfl (fun j u => size j (mem_filter.mp u).1),sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right m (card_le_card (filter_subset_filter _ sub))

theorem Capacity.blocked_bound (cap : Capacity A J K m w b c)
    (sub : S ⊆ A) (size : ∀ i ∈ S, (h.points i).card = m) (i : ι) :
    6*((namesOf J i).biUnion (Batches.locked J K h S)).card ≤ n := by
  let X := namesOf J i
  have eq : X.card = q := by simp [X,namesOf,card_image_of_injective _ (J i).names.injective]
  by_cases g : q = 0
  · rw [show namesOf J i = ∅ from card_eq_zero.mp (eq.trans g)]
    simp
  have v := sum_le_sum (s := X) fun y _ => cap.locked_bound sub size y
  rw [sum_const,smul_eq_mul,eq,← mul_sum,mul_comm (6:ℕ),mul_assoc] at v
  exact (Nat.mul_le_mul_left _ card_biUnion_le).trans
    (Nat.le_of_mul_le_mul_left v (Nat.pos_of_ne_zero g))

theorem Capacity.room (cap : Capacity A J K m w b c)
    (sub : S ⊆ A) (size : ∀ i ∈ S, (h.points i).card = m) (hi : i ∈ A) :
    n ≤ 2*(available J K h S w i).card := by
  let U := rootsOf J i
  let Y := (namesOf J i).biUnion (Batches.locked J K h S)
  let Z := heavy h S w
  have a : 6*U.card ≤ n := by
    have e : U.card ≤ 2*(J i).l := sites_card _
    have l := cap.roots i hi
    omega
  have d : 6*Y.card ≤ n := cap.blocked_bound sub size i
  have f : 6*Z.card ≤ n := cap.heavy_bound sub size
  have b := card_union_le U Y
  have c := card_union_le (U ∪ Y) Z
  have e := card_sdiff_add_card_eq_card (subset_univ (U ∪ Y ∪ Z))
  rw [card_univ,Fintype.card_fin] at e
  change n ≤ 2*(univ \ (U ∪ Y ∪ Z)).card
  omega

theorem away_roots (J : ι → Task n r q) (K : Board n r) (h : Journal ι n k)
    (S : Finset ι) (w : ℕ) (i : ι) : (J i).roots.inside (available J K h S w i) := by
  intro z
  apply disjoint_left.mpr
  intro x v g
  exact (mem_sdiff.mp v).2 (mem_union.mpr (Or.inl (mem_union.mpr
    (Or.inl (mem_biUnion.mpr ⟨z,mem_univ _,g⟩)))))

theorem admitted (v : x ∈ available J K h S w i) :
    (usedAt h S x).card < w ∧ ∀ y ∈ namesOf J i, x ∉ Batches.locked J K h S y := by
  have a := (mem_sdiff.mp v).2
  exact ⟨lt_of_not_ge fun t => a (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,t⟩))),
    fun y m t => a (mem_union.mpr (Or.inl (mem_union.mpr
      (Or.inr (mem_biUnion.mpr ⟨y,m,t⟩)))))⟩

end
end Designs.Resolvable.Batches
