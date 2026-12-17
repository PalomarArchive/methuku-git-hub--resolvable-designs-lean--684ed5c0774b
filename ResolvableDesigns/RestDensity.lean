module

public import ResolvableDesigns.BoardComplement

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Greedy Sampling Filter Patch
variable {n k t r v m u w : ℕ} {a p ρ β δ τ ξ : ℝ}
  {F R A : Family n k} {Y Z Q : Board n r} {x : Fin n} {i : Fin r} {T : Face n k}
open Fractional
variable {W X : Board n r} {D : Family n k} {η : ℝ}

theorem Lists.large (h : Lists R Y Z Q p τ) (f : Flexible D W (Y ⊔ Z) Y)
    (hr : (0:ℝ) < r) (big : 2*k ≤ n) (hd : 0 ≤ δ)
    (small : 384*(k:ℝ)^2*δ ≤ 1) (dis : Disjoint R D)
    (rows : (delta 1 R:ℝ) + delta 1 D ≤ δ*r) (cols : ∀ i, ((W i).card:ℝ) ≤ η*n)
    (cost : η + 4*p ≤ δ) :
    LargeBoard D R (rest (W ⊔ (Y ⊔ Q))) δ := by
  refine ⟨hr,big,hd,small,dis,h.balance f,?_,?_⟩
  · intro x
    let U : Face n 1 := ⟨{x},card_singleton x⟩
    have le : (degree R {x}:ℝ)+degree D {x} ≤ δ*r :=
      (add_le_add (Nat.cast_le.mpr (degree_le_delta R U))
        (Nat.cast_le.mpr (degree_le_delta D U))).trans rows
    have z := congrArg (Nat.cast (R := ℝ)) (h.balance f x)
    push_cast at z
    linarith only [le,z]
  · intro i
    have l := ((Nat.cast_le (α := ℝ)).mpr (card_le_card (h.inc i))).trans (h.cols i)
    have z := rest_col (W ⊔ (Y ⊔ Q)) i
    rw [Pi.sup_apply,sup_eq_union,card_union_of_disjoint (h.whole f i)] at z
    have e := congrArg (Nat.cast (R := ℝ)) z
    push_cast at e
    linarith only [l,e,cols i,mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α := ℝ) n)]

end
end Designs.Resolvable.ArrayPlan
