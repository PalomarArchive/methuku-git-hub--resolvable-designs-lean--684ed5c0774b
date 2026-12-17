module

public import ResolvableDesigns.VisitTail

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling
variable {ι α β : Type} [DecidableEq ι] [DecidableEq β]
  {n k l m t : ℕ} {a b c p u z : ℝ} {A : Finset ι}
  {d : Draw α} {V : α → ι → Finset (Fin n)} {B : ι → Finset (Fin n)}

def smallSets (n k : ℕ) := (range (k+1)).biUnion
  (fun j => (univ : Finset (Fin n)).powersetCard j)

theorem mem_smallSets {U : Finset (Fin n)} : U ∈ smallSets n k ↔ U.card ≤ k := by
  simp [smallSets]

theorem small_count (k : ℕ) (hn : 0 < n) : (smallSets n k).card ≤ (k+1)*n^k := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ range (k+1), n^k := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard,card_univ,Fintype.card_fin]
      exact (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right hn
        (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

def relevant (A : Finset ι) (B : ι → Finset (Fin n)) : Option (Fin n) → Finset ι
  | none => A
  | some x => A.filter (fun i => x ∈ B i)

def budget {X : Type} (b c : ℝ) : Option X → ℝ
  | none => b
  | some _ => c

def visitEvent (A : Finset ι) (B : ι → Finset (Fin n)) (V : α → ι → Finset (Fin n))
    (a b c : ℝ) (z : Option (Fin n) × Finset (Fin n)) (x : α) :=
  a^z.2.card * budget b c z.1 <
    (((relevant A B z.1).filter (fun i => z.2 ⊆ V x i)).card : ℝ)

omit [DecidableEq ι] in
theorem visit_cover (x : α) (h : ¬Visits k A B (V x) a b c) :
    ∃ z ∈ univ ×ˢ smallSets n k, visitEvent A B V a b c z x := by
  by_contra ne
  apply h
  exact ⟨fun U u => le_of_not_gt (fun v =>
    ne ⟨(none,U),mem_product.mpr ⟨mem_univ _,mem_smallSets.mpr u⟩,v⟩),
    fun y U u => le_of_not_gt (fun v =>
    ne ⟨(some y,U),mem_product.mpr ⟨mem_univ _,mem_smallSets.mpr u⟩,v⟩)⟩

theorem PointCost.visits (h : PointCost d V a) (hn : 0 < n) (ha : 0 ≤ a) (sa : a ≤ 1)
    (hb : 4*(A.card:ℝ) ≤ b) (hc : ∀ x, 4*((A.filter fun i => x ∈ B i).card:ℝ) ≤ c)
    (cut : 4*((n:ℝ)+1)*((k:ℝ)+1)*n^k ≤ exp (a^k*min b c/4)) :
    1/2 ≤ d.prob (fun x => Visits k A B (V x) a b c) := by
  refine simult _ (univ ×ˢ smallSets n k) _ (visitEvent A B V a b c) visit_cover ?_ ?_
    (u := a^k*min b c/4)
  · rintro ⟨z,U⟩ m
    have l := mem_smallSets.mp (mem_product.mp m).2
    have r : 4*((relevant A B z).card:ℝ) ≤ budget b c z := by
      cases z with
      | none => exact hb
      | some x => exact hc x
    have t : min b c ≤ budget b c z := by cases z; exact min_le_left _ _; exact min_le_right _ _
    refine (h.tail ha _ U r).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le one_le_two)
    have v := mul_le_mul (pow_le_pow_of_le_one ha sa l) t
      (le_min (le_trans (by positivity) hb) (le_trans (by positivity) (hc ⟨0,hn⟩))) (by positivity)
    rw [exp_le_exp]
    linarith only [v]
  · rw [card_product,card_univ,Fintype.card_option,Fintype.card_fin]
    push_cast
    have e : ((smallSets n k).card:ℝ) ≤ ((k:ℝ)+1)*n^k := by exact_mod_cast small_count k hn
    linarith only [cut,mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ (n:ℝ)+1)]

end
end Designs.Resolvable.Batches
