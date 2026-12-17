module

public import ResolvableDesigns.AssignColours

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r}
variable {m g : ℕ} {p : Fin n → Fin m} {D : Frame (Fin n) (Fin r)} {E : Labels U n r}
  {α β δ ε η : ℝ}
variable {R : U → Finset (Fin r)} {s : Finset U} {W Z : Board n r}

def perCol (K : Board n r) (β : ℝ) := ∀ j, ((K j).card:ℝ) ≤ β*n
def perRow (K : Board n r) (α : ℝ) := ∀ x, (row K x:ℝ) ≤ α*r

theorem perCol.total (b : perCol W β) :
    (∑ x, (row W x:ℝ)) ≤ r*(β*n) := by
  have z : ∑ x, (row W x:ℤ) = ∑ j, ((W j).card:ℤ) := by
    simp only [← mark_row,← mark_col]
    rw [sum_comm]
  have t : ∑ x, (row W x:ℝ) = ∑ j, ((W j).card:ℝ) := by exact_mod_cast z
  rw [t]
  exact (sum_le_sum (fun j _ => b j)).trans_eq (by simp)

theorem perCol.join (a : perCol K α) (b : perCol W β) : perCol (K ⊔ W) (α+β) := by
  intro j
  rw [Pi.sup_apply,sup_eq_union,add_mul]
  exact (union_real _ _).trans (add_le_add (a _) (b _))

theorem perCol.weaken (a : perCol K α) (b : α ≤ β) : perCol K β :=
  fun y => (a y).trans (mul_le_mul_of_nonneg_right b (by positivity))

theorem perRow.join (a : perRow K α) (b : perRow W β) : perRow (K ⊔ W) (α+β) := by
  intro x
  have t : (univ.filter fun i => x ∈ (K ⊔ W) i) =
      (univ.filter fun i => x ∈ K i) ∪ (univ.filter fun i => x ∈ W i) := by
    ext; simp
  rw [row,t,add_mul]
  exact (union_real _ _).trans (add_le_add (a x) (b x))

structure Capacity (n r h : ℕ) (α β : ℝ) : Prop where
  small : 0 ≤ β
  ratio : 8*β ≤ α
  width : (h:ℝ)*(β+β) ≤ 1/4
  large : 2*h ≤ α*r
  cells : 0 < α*r
  pos : 0 < n

theorem Capacity.next (c : Capacity n r h α β) (k : perCol K β) (w : perCol W β)
    {S : Finset (Fin r)} (z : S.card ≤ h) :
    ∃ x, (row W x:ℝ) + h ≤ α*r ∧ ∀ i ∈ S, x ∉ K i ∪ W i := by
  let B := univ.filter fun x => α*r < (row W x:ℝ) + h
  let A := S.biUnion (K ⊔ W)
  have a : (A.card:ℝ) ≤ n/4 := by
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum fun i _ => (k.join w) i).trans
    rw [sum_const,nsmul_eq_mul]
    have := c.small
    have b := mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ h by exact_mod_cast z)
      (show 0 ≤ (β+β)*n by positivity)
    linarith only [b,mul_le_mul_of_nonneg_right c.width (Nat.cast_nonneg (α := ℝ) n)]
  have b : (B.card:ℝ) ≤ n/4 := by
    apply heavy_count (fun x => Nat.cast_nonneg (row W x)) w.total c.large c.cells
    linarith only [mul_le_mul_of_nonneg_right c.ratio (show 0 ≤ (r:ℝ)*n by positivity)]
  have d : ((A ∪ B).card:ℝ) < ((univ : Finset (Fin n)).card:ℝ) := by
    rw [card_univ,Fintype.card_fin]
    linarith only [a,b,union_real A B,(Nat.cast_pos (α := ℝ)).mpr c.pos]
  obtain ⟨x,_,e⟩ := avoid d
  exact ⟨x,le_of_not_gt fun t =>
    e (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,t⟩)),
    fun i z u => e (mem_union_left _ (mem_biUnion.mpr ⟨i,z,u⟩))⟩

end
end Designs.Resolvable.Layout
