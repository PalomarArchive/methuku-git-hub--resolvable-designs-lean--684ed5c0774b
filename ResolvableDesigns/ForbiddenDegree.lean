module

public import ResolvableDesigns.PriorPacking

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange
variable {n k t m q r l : ℕ} {a p η κ C ε : ℝ}
  {R : Roots n l} {A V : Finset (Fin n)}
  {F D G : Family n k} {T : Face n k} {f : Fin 3 → Fin q} {x : Fin n}

theorem card_by_point (G : Family n k) (hk : 1 ≤ k) :
    G.card ≤ n * delta 1 G := by
  have h : G ∩ Omissions.within k univ = G :=
    inter_eq_left.mpr (fun _ _ => Omissions.mem_within.mpr (subset_univ _))
  have e := Omissions.restrict_count (n := n) hk G univ
  rwa [h,card_univ,Fintype.card_fin] at e

theorem forbidden_degree (F G : Family n k) (ht : 1 ≤ t) (hk : t < k) :
    delta 1 (forbidden t F G) ≤
      delta 1 F + (2*delta 1 G)*2^k*n^(k-t) := by
  apply delta_one
  intro x
  let X : Face n 1 := ⟨{x},card_singleton x⟩
  have sub : (forbidden t F G).filter (fun T => {x} ⊆ T.val) ⊆
      (F.filter fun T => {x} ⊆ T.val) ∪ loss k x (saturated t 1 G) := by
    intro T a
    obtain ⟨z,h⟩ := mem_filter.mp a
    rcases mem_union.mp z with z|z
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨z,h⟩))
    obtain ⟨U,v,g⟩ := mem_biUnion.mp z
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨U,v,mem_filter.mpr
      ⟨mem_univ _,insert_subset (singleton_subset_iff.mp h) (mem_filter.mp g).2⟩⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (degree_le_delta F X) ?_))
  have b := saturated_loss G x ht hk (card_by_point G (by omega)) 1
  rw [mul_one] at b
  exact b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by rw [two_mul];exact Nat.add_le_add_right (degree_le_delta G X) _)))

theorem forbidden_small (ht : 1 ≤ t) (hk : t < k)
    (g : (delta 1 F:ℝ) ≤ η*(n:ℝ)^(k-1)) (u : (delta 1 G:ℝ) ≤ ε*(n:ℝ)^(t-1)) :
    (delta 1 (forbidden t F G):ℝ) ≤ (η+2*ε*2^k)*(n:ℝ)^(k-1) := by
  have z := Nat.cast_le (α := ℝ) |>.mpr (forbidden_degree F G ht hk)
  push_cast at z
  apply z.trans
  rw [add_mul]
  refine add_le_add g ?_
  have e : (n:ℝ)^(k-1) = (n:ℝ)^(t-1)*(n:ℝ)^(k-t) := by
    rw [← pow_add,show t-1+(k-t) = k-1 by omega]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right u
    (by positivity : 0 ≤ (2:ℝ)*2^k*(n:ℝ)^(k-t))]

end
end Designs.Resolvable.Batches
