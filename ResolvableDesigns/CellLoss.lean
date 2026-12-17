module

public import ResolvableDesigns.CellWeights

@[expose] public section
namespace Designs.Resolvable.Fractional
open Finset Designs.Resolvable.Patch
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k}
  {δ m c : ℝ}

def atPoint (B : Board n r) (x : Fin n) := univ.filter fun i => x ∈ B i

theorem palette_bound (rows : ∀ x, (1-δ)*r ≤ (row B x : ℝ)) (T : Face n k) :
    (1-k*δ)*r ≤ ((palette B T).card : ℝ) := by
  let bad (x : Fin n) := univ \ atPoint B x
  have sub : univ ⊆ palette B T ∪ T.val.biUnion bad := by
    intro i hi
    by_cases q : T.val ⊆ B i
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,q⟩))
    obtain ⟨x,hx,e⟩ := not_subset.mp q
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨x,hx,mem_sdiff.mpr ⟨hi,fun u => e (mem_filter.mp u).2⟩⟩))
  have le (x : Fin n) : ((bad x).card : ℝ) ≤ δ*r := by
    rw [show bad x = univ \ atPoint B x from rfl,card_sdiff_of_subset (subset_univ _),
      Nat.cast_sub (card_le_card (subset_univ _)),card_univ,Fintype.card_fin]
    change (r : ℝ) - row B x ≤ δ*r
    linarith [rows x]
  have g := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [card_univ,Fintype.card_fin] at g
  have u := Nat.cast_le (α := ℝ) |>.mpr g
  rw [Nat.cast_add,Nat.cast_sum] at u
  have e := sum_le_sum (s := T.val) fun x _ => le x
  rw [sum_const,nsmul_eq_mul,T.property] at e
  linarith

theorem star_loss (sub : A ⊆ D) (pair : ∀ y, x ≠ y → (both D x y).card = h)
    (mem : x ∈ B i) :
    degree A {x} ≤ (live A B i x).card + (n - (B i).card)*h := by
  have cover : star A x ⊆ live A B i x ∪ (univ \ B i).biUnion (both D x) := by
    intro T ht
    by_cases g : T.val ⊆ B i
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ht,mem_filter.mpr ⟨mem_univ _,g⟩⟩))
    obtain ⟨y,hy,off⟩ := not_subset.mp g
    obtain ⟨u,v⟩ := mem_filter.mp ht
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨y,mem_sdiff.mpr ⟨mem_univ _,off⟩,mem_filter.mpr ⟨sub u,v,hy⟩⟩))
  rw [← card_star]
  apply (card_le_card cover).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  rw [sum_congr rfl (fun y hy => pair y (fun e => (mem_sdiff.mp hy).2 (e ▸ mem))),
    sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

theorem cell_bound (sub : A ⊆ D) (pair : ∀ y, x ≠ y → (both D x y).card = h)
    (mem : x ∈ B i) (hd : 0 ≤ δ) (hb : (1-δ)*n ≤ ((B i).card : ℝ))
    (ncodeg : (n : ℝ)*h ≤ 2*k*r) (pt : (1-δ)*r ≤ (degree A {x} : ℝ))
    (hk : 1 ≤ (k : ℝ)) : (1-3*k*δ)*r ≤ ((live A B i x).card : ℝ) := by
  have le := (Nat.cast_le (α := ℝ)).mpr (star_loss sub pair mem)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ((card_le_univ _).trans_eq (Fintype.card_fin _))] at le
  have u := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) h)
  have v := mul_le_mul_of_nonneg_left ncodeg hd
  have w := mul_le_mul_of_nonneg_right hk (mul_nonneg hd (Nat.cast_nonneg (α := ℝ) r))
  linarith

end
end Designs.Resolvable.Fractional
