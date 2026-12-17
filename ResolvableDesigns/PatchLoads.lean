module

public import ResolvableDesigns.PatchTasks

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}

def uses (G : Record n k r) (x : Fin n) :=
  (G.filter fun z => x ∈ z.1.val).card

def per (G : Record n k r) (i : Fin r) :=
  (G.filter fun z => z.2 = i).card

def fullRows (b : ℕ) (G : Record n k r) := univ.filter fun x => b ≤ uses G x
def fullCols (b : ℕ) (G : Record n k r) := univ.filter fun i => b ≤ per G i

def busy (G : Record n k r) (i : Fin r) :=
  (G.filter fun z => z.2 = i).biUnion fun z => z.1.val

def seen (G : Record n k r) (x : Fin n) :=
  (G.filter fun z => x ∈ z.1.val).image Prod.snd

def used (G : Record n k r) (x : Fin n) :=
  (G.filter fun z => x ∈ z.1.val).image Prod.fst

theorem seen_le (G : Record n k r) (x : Fin n) : (seen G x).card ≤ uses G x :=
  card_image_le

theorem used_le (G : Record n k r) (x : Fin n) : (used G x).card ≤ uses G x :=
  card_image_le

theorem busy_le (G : Record n k r) (i : Fin r) : (busy G i).card ≤ per G i*k := by
  refine card_biUnion_le.trans_eq ?_
  rw [sum_congr rfl (fun z _ => z.1.property),sum_const,smul_eq_mul]
  rfl

theorem uses_sum (G : Record n k r) : ∑ x, uses G x = G.card*k := by
  simp only [uses,card_filter]
  rw [sum_comm]
  have a (z : Face n k × Fin r) : (∑ x, if x ∈ z.1.val then 1 else 0) = k := by
    rw [← card_filter,filter_mem_eq_inter,univ_inter,z.1.property]
  rw [sum_congr rfl fun z _ => a z,sum_const,smul_eq_mul]

theorem per_sum (G : Record n k r) : ∑ i, per G i = G.card := by
  simp only [per,card_filter]
  rw [sum_comm]
  simp

theorem full_rows (G : Record n k r) (b : ℕ) :
    (fullRows b G).card*b ≤ G.card*k := by
  rw [← uses_sum]
  calc
    _ = ∑ _ ∈ fullRows b G, b := by simp
    _ ≤ ∑ x ∈ fullRows b G, uses G x := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

theorem full_cols (G : Record n k r) (b : ℕ) :
    (fullCols b G).card*b ≤ G.card := by
  rw [← per_sum]
  calc
    _ = ∑ _ ∈ fullCols b G, b := by simp
    _ ≤ ∑ i ∈ fullCols b G, per G i := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

end
end Designs.Resolvable.Patch
