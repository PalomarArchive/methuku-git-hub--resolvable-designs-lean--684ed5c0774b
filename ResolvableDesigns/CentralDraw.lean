module

public import ResolvableDesigns.CentralStep

@[expose] public section
namespace Designs.Resolvable.Centres
open Finset
open scoped Classical
noncomputable section

open Greedy Batches Filter
variable {ι : Type} {n k t v m r j h : ℕ}
  {x y : Fin n} {z : Fin r} {S U : Finset ι} {i l : ι} {K : Board n r} {F G P C : Family n k}
  {δ γ ε η : ℝ} {T : Face n k} {f : ι → Face n k}
variable {J : Pattern ι n r}

structure Chosen (J : Pattern ι n r) (K : Board n r) (S : Finset ι) (t : ℕ) (ε : ℝ)
    (F P C : Family n k) : Prop where
  pack : IsPacking t (P ∪ C)
  prev : Disjoint P C
  safe : Disjoint C F
  degree : (delta 1 C:ℝ) ≤ ε*(n:ℝ)^(t-1)
  placed : ∃ f, Realization J K S C f

theorem Partial.finish (g : Partial J K S t m F P 0 U C)
    (l : ((auxCap k:ℝ)+1)*m ≤ ε*(n:ℝ)^(t-1)) :
    Chosen J K S t ε F P C := by
  have sub : S ⊆ U := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp g.left)
  have e := Subset.antisymm g.sub sub
  subst U
  exact ⟨g.pack,g.prev,g.safe,le_trans (Nat.cast_le.mpr g.degree)
    (by push_cast;exact l),g.done⟩

theorem Setup.draw (a : Setup t h m δ F P) (g : Light J K S t h δ)
    (pack : IsPacking t P) (cost : (k:ℝ)*factor k*δ ≤ ε)
    (d : ((auxCap k:ℝ)+1)*δ ≤ ε) :
    ∃ b : Draw (Family n k), b.Spread (ε/(n:ℝ)^(k-t)) ∧
      ∀ i, Chosen J K S t ε F P (b.value i) := by
  have := a.pos
  have mn : (m:ℝ) ≤ δ*(n:ℝ)^(t-1) := a.size ▸ Nat.floor_le (by positivity)
  have pn : 0 < n := by have := a.big;have := a.block;omega
  have step := fun j U C (s : Partial J K S t m F P (j+1) U C) => s.picks g a
  obtain ⟨b,w,s⟩ := Greedy.run (Partial J K S t m F P)
    (fun U => price (remaining J S U)) (fun _ => price_nonneg _) step _ _ _ (a.start g pack)
  have z : (k:ℝ)*m*unitCost n k ≤ ε/(n:ℝ)^(k-t) :=
    scaled_price a.block.le (by have := a.strength;omega) pn mn cost
  have le (T : Face n k) : price (remaining J S ∅) T ≤ ε/(n:ℝ)^(k-t) := by
    apply le_trans _ z
    rw [← price_start m T]
    apply mul_le_mul_of_nonneg_right _ (by unfold unitCost;positivity)
    apply Nat.cast_le.mpr
    exact sum_le_sum fun x _ => by
      rw [remaining,sdiff_empty,a.size]
      exact Nat.le_floor (g.roots x)
  refine ⟨b,?_,?_⟩
  · intro T
    apply (s T).trans
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => price_nonneg _ _) (fun T _ => le T)
  · intro i
    obtain ⟨U,u⟩ := w i
    rw [empty_union] at u
    apply u.finish
    linarith only [mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ (n:ℝ)^(t-1)),
      mul_le_mul_of_nonneg_left mn (by positivity : 0 ≤ (auxCap k:ℝ)+1)]

end
end Designs.Resolvable.Centres
