module

public import ResolvableDesigns.DemandSizes

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}
  {B W X F : Board n r} {D P : Family n k} {f : Colouring n k r}

/-- Once the reserve row sizes have been subtracted, the degree of
uncoloured ordinary blocks is the number of holes in that row. -/
theorem Initial.holes_degree (h : Initial D P R E B H f)
    (reg : ∀ x : Fin n, degree D {x} = r) (pd : P ⊆ D)
    (bal : ∀ x, row B x + degree P {x} + degree R {x} = r)
    (x : Fin n) : degree E {x} = row H x := by
  have a := degree_union (D := D \ P) (G := P) sdiff_disjoint {x}
  rw [sdiff_union_of_subset pd,reg] at a
  have b := degree_union (D := (D \ P) \ (R ∪ E)) (G := R ∪ E) sdiff_disjoint {x}
  rw [sdiff_union_of_subset (union_subset h.reserve h.left),degree_union h.dis,
    ← h.paint.row_count] at b
  have sep (i : Fin r) : Disjoint (H i) (cells f i) := by rw [h.holes];exact sdiff_disjoint
  have e : H ⊔ cells f = B := by
    funext i
    change H i ∪ cells f i = B i
    rw [h.holes,sdiff_union_of_subset (h.paint.fits_cells i)]
  have c := row_add sep x
  rw [e] at c
  have y := bal x
  unfold Resolvable.row at c y ⊢
  omega

theorem demands_bound (hk : 0 < k)
    (rows : ∀ x, row H x ≤ a) (cols : ∀ i, (H i).card ≤ s)
    (eq : ∀ x : Fin n, degree E {x} = row H x) :
    (demands H E).card ≤ r*s + n*a := by
  rw [task_total]
  apply Nat.add_le_add
  · simpa using sum_le_sum (s := univ) fun i _ => cols i
  · have b (U : Face n 1) : degree E U.val ≤ a := by
      obtain ⟨x,hx⟩ := card_eq_one.mp U.property
      rw [hx,eq]
      exact rows _
    have le := sum_le_sum (s := univ) fun U _ => b U
    rw [degree_sum,Nat.choose_one_right,sum_const,smul_eq_mul,card_univ,face_count,N,
      Nat.choose_one_right] at le
    exact (Nat.le_mul_of_pos_right _ hk).trans le

end
end Designs.Resolvable.Patch
