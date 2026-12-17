module

public import ResolvableDesigns.Tracking

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {V β : Type} [DecidableEq V] {b : ℕ} {c : ℝ}

/-- The family to be tracked need not have distinct members. -/
structure Sets (V : Type) where
  ι : Type
  index : Finset ι
  pts : ι → Finset V
  w : ι → ℝ
  rank : ℕ

namespace Sets
variable {F : Sets V} {A T : Finset V}

def alive (F : Sets V) (A : Finset V) := F.index.filter fun x => F.pts x ⊆ A
def mass (F : Sets V) := ∑ x ∈ F.index, F.w x
def value (F : Sets V) (A : Finset V) := ∑ x ∈ F.alive A, F.w x
def deg (F : Sets V) (v : V) := ∑ x ∈ F.index with v ∈ F.pts x, F.w x

structure Test (F : Sets V) (U : Finset V) (b : ℕ) (c : ℝ) : Prop where
  bound : F.rank ≤ b
  size : ∀ x ∈ F.index, (F.pts x).card = F.rank
  sub : ∀ x ∈ F.index, F.pts x ⊆ U
  pos : ∀ x ∈ F.index, 0 ≤ F.w x
  low : ∀ v, F.deg v ≤ c
  total : F.mass ≤ 1

variable {U : Finset V}

theorem Test.start (g : F.Test U b c) : F.value U = F.mass := by
  rw [value,alive,filter_true_of_mem g.sub,mass]

theorem Test.value_range (g : F.Test U b c) (A : Finset V) :
    0 ≤ F.value A ∧ F.value A ≤ 1 :=
  ⟨sum_nonneg fun _ hx => g.pos _ (mem_filter.mp hx).1,
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => g.pos i hi)).trans
      g.total⟩

def lost (F : Sets V) (A T : Finset V) :=
  (F.alive A).filter fun x => ¬Disjoint (F.pts x) T

theorem loss_eq (F : Sets V) (A T : Finset V) :
    F.value A - F.value (A \ T) = ∑ x ∈ F.lost A T, F.w x := by
  have e : F.alive (A \ T) = (F.alive A).filter (fun x => Disjoint (F.pts x) T) := by
    ext x
    simp only [alive,mem_filter,subset_sdiff, and_assoc]
  unfold value
  rw [e,sub_eq_iff_eq_add',lost,sum_filter_add_sum_filter_not]

theorem Test.loss (g : F.Test U b c) (hc : 0 ≤ c) (A : Finset V) (ht : T.card ≤ b) :
    0 ≤ F.value A - F.value (A \ T) ∧ F.value A - F.value (A \ T) ≤ b*c := by
  rw [loss_eq]
  have inc (x : F.ι) (hx : x ∈ F.lost A T) : x ∈ F.index :=
    (mem_filter.mp (mem_filter.mp hx).1).1
  refine ⟨sum_nonneg fun x hx => g.pos x (inc x hx),?_⟩
  have e (x : F.ι) (hx : x ∈ F.lost A T) : F.w x ≤
      ∑ v ∈ T, if v ∈ F.pts x then F.w x else 0 := by
    obtain ⟨v,h,m⟩ := not_disjoint_iff.mp (mem_filter.mp hx).2
    have pos (u : V) (_ : u ∈ T) : 0 ≤ if u ∈ F.pts x then F.w x else 0 :=
      ite_nonneg (g.pos _ (inc x hx)) le_rfl
    simpa only [ite_eq_left h] using single_le_sum pos m
  refine (sum_le_sum e).trans ?_
  rw [sum_comm]
  have l (v : V) (_ : v ∈ T) :
      (∑ x ∈ F.lost A T, if v ∈ F.pts x then F.w x else 0) ≤ c := by
    rw [← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (fun _ h => inc _ h))
      (fun x h _ => g.pos _ (mem_filter.mp h).1)).trans (g.low v)
  apply (sum_le_sum l).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hc

end Sets

end
end Designs.Resolvable.Nibble
