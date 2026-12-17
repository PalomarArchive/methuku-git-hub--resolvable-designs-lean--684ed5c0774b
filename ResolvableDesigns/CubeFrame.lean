module

public import ResolvableDesigns.MixedBounds
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {m : ℕ}
  {B : V → E → ℤ} {w : V × V → ℤ} {d : ℤ}

abbrev cubeList (G : Graph V E) (B : V → E → ℤ) (p : ∀ v i, 0 ≤ B v i) : Frame V V :=
  ⟨E × V,fun e => ⟨G.start e.1,G.stop e.1,e.2,G.start e.1⟩,
    fun e => B e.2 e.1,fun _ => p _ _⟩

def toll (D : Frame V V) (r : D.Id → Prop) := ∑ i, if r i then D.cost i else 0

theorem at_most_two (a b : V) (n : ℤ) (p : 0 ≤ n) :
    (∑ x, if a = x ∨ b = x then n else 0) ≤ 2*n := by
  calc
    _ ≤ ∑ x, ((if a = x then n else 0) + if b = x then n else 0) :=
      sum_le_sum fun x _ => by split_ifs <;> first | omega | tauto
    _ = _ := by simp [sum_add_distrib,two_mul]

theorem total_row (D : Frame V V) (x) :
    ∑ y, D.fee x y ≤ 2 * toll D (fun i => (D.rect i).row x) := by
  unfold Frame.fee toll
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases e : (D.rect i).row x
  · simpa [Rect.uses,e,Rect.col] using
      at_most_two (D.rect i).i (D.rect i).j _ (D.ok i)
  · simp [Rect.uses,e]

theorem total_col (D : Frame V V) (y) :
    ∑ x, D.fee x y ≤ 2 * toll D (fun i => (D.rect i).col y) := by
  unfold Frame.fee toll
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases e : (D.rect i).col y
  · simpa [Rect.uses,e,Rect.row] using
      at_most_two (D.rect i).a (D.rect i).b _ (D.ok i)
  · simp [Rect.uses,e]

omit [Fintype V] in
theorem charge_incident {f : E → ℤ} {c : ℤ} (l : G.Low m) (a : ∀ i, f i ≤ c)
    (h : 0 ≤ c) (x : V) :
    (∑ i, if i ∈ G.atVertex x then f i else 0) ≤ m*c := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  apply (sum_le_sum (fun i _ => a i)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast l x) h

theorem cube_row {c : ℤ} (l : G.Low m) (p : ∀ v i, 0 ≤ B v i)
    (a : ∀ i, ∑ y, B y i ≤ c) (h : 0 ≤ c) (x : V) :
    ∑ y, (cubeList G B p).fee x y ≤ 2*(m*c) := by
  apply (total_row _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by decide)
  apply le_trans _ (charge_incident l a h x)
  dsimp only [toll,cubeList]
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  by_cases s : i ∈ G.atVertex x
  · simp [Rect.row,Graph.mem_vertex.mp s,s]
  · simp [s,Rect.row,mt Graph.mem_vertex.mpr s]

theorem cube_col {c b : ℤ} (l : G.Low m) (p : ∀ v i, 0 ≤ B v i)
    (a : ∀ i, ∑ y, B y i ≤ c) (h : 0 ≤ c) (x : V) (v : ∑ i, B x i ≤ b) :
    ∑ y, (cubeList G B p).fee y x ≤ 2*(m*c+b) := by
  apply (total_col _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by decide)
  apply le_trans _ (add_le_add (charge_incident l a h x) v)
  dsimp only [toll,cubeList]
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases s : i ∈ G.atVertex x
  · rw [ite_eq_left s]
    apply le_add_of_le_of_nonneg _ (p x i)
    refine sum_le_sum fun y _ => ?_
    split
    · exact le_rfl
    · apply p
  · have r : G.start i ≠ x := fun t => s (Graph.mem_vertex.mpr (Or.inl t))
    simp [s,Rect.col,r]

end
end Designs.Resolvable.Rectangles
