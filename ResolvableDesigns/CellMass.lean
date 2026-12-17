module

public import ResolvableDesigns.PairBalance
import Mathlib.Tactic.GCongr

@[expose] public section
namespace Designs.Resolvable.Fractional
open Finset Designs.Resolvable.Patch
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k}
  {δ m c : ℝ}

abbrev Matrix (n r : ℕ) := Fin r → Fin n → ℝ
abbrev Weights (n k r : ℕ) := Face n k → Fin r → ℝ

def live (A : Family n k) (B : Board n r) (i : Fin r) (x : Fin n) :=
  (star A x).filter fun T => i ∈ palette B T

def mass (A : Family n k) (B : Board n r) (p : Weights n k r) : Matrix n r :=
  fun i x => ∑ T ∈ live A B i x, p T i

theorem Dense.live_sub (a : Dense D A B h δ) (i : Fin r) (x : Fin n) :
    live A B i x ⊆ star D x :=
  (filter_subset _ _).trans (filter_subset_filter _ a.sub)

theorem Dense.live_le (a : Dense D A B h δ) (i : Fin r) (x : Fin n) :
    (live A B i x).card ≤ r :=
  (card_le_card (a.live_sub i x)).trans_eq ((card_star D x).trans (a.point x))

theorem live_mem (hT : T ∈ live A B i x) : T ∈ A ∧ x ∈ T.val ∧ i ∈ palette B T :=
  ⟨(mem_filter.mp (mem_filter.mp hT).1).1,(mem_filter.mp (mem_filter.mp hT).1).2,
    (mem_filter.mp hT).2⟩

theorem mass_off (A : Family n k) (p : Weights n k r) (no : x ∉ B i) :
    mass A B p i x = 0 := by
  refine sum_eq_zero fun T hT => ?_
  obtain ⟨_,m,inB⟩ := live_mem hT
  exact (no ((mem_filter.mp inB).2 m)).elim

theorem total_mass (p : Weights n k r)
    (block : ∀ T ∈ A, ∑ i ∈ palette B T, p T i = c) (x : Fin n) :
    ∑ i, mass A B p i x = degree A {x} * c := by
  unfold mass live
  simp only [sum_filter]
  rw [sum_comm]
  have e (T : Face n k) (m : T ∈ star A x) :
      ∑ i, (if i ∈ palette B T then p T i else 0) = c := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    exact block T (mem_filter.mp m).1
  rw [sum_congr rfl e,sum_const,card_star,nsmul_eq_mul]

theorem Dense.k_ge (a : Dense D A B h δ) : 1 ≤ (k : ℝ) := by exact_mod_cast a.block

theorem Dense.half_delta (a : Dense D A B h δ) : δ ≤ 1/2 := by
  have le := le_mul_of_one_le_left a.small a.k_ge
  linarith [a.tiny]

theorem Dense.palette_large (a : Dense D A B h δ) (m : T ∈ A) :
    (r : ℝ)/2 ≤ (palette B T).card := by
  have u := a.lists T m
  nlinarith [a.half_delta,a.pos]

theorem Dense.palette_pos (a : Dense D A B h δ) (m : T ∈ A) :
    0 < ((palette B T).card : ℝ) :=
  lt_of_lt_of_le (half_pos a.pos) (a.palette_large m)

theorem palette_le (B : Board n r) (T : Face n k) : ((palette B T).card : ℝ) ≤ r := by
  exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin r)

end
end Designs.Resolvable.Fractional
