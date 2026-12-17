module

public import ResolvableDesigns.CancelTerms

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}
  {a t : ℝ} {w : X}
open Greedy
variable {B : Family n k} {η ε : ℝ}
  {β ρ : ℝ} {M : ℕ}
namespace Input
variable (d : Input k W Y V F)
  (g : Budget k q V.card C ω β ρ ε η t) (r : Range V F β ρ)

def good (B : Family n k) (ω ε : ℝ) (i : d.trial.Ω) :=
  (area (d.record B i):ℝ) ≤ ε*V.card ∧
    ¬ Few (d.result B i) W Y V (d.record B i) (ω*F.card)

include g r in
theorem few_total (B : Family n k) :
    (∑ i with (area (d.record B i):ℝ) ≤ ε*V.card ∧
      Few (d.result B i) W Y V (d.record B i) (ω*F.card), d.trial.w i) ≤ 1/4 := by
  let P (i : d.trial.Ω) := (area (d.record B i):ℝ) ≤ ε*V.card ∧
    Few (d.result B i) W Y V (d.record B i) (ω*F.card)
  have h (i : d.trial.Ω) (_ : i ∈ univ) (m : P i) :
      ∃ Z ∈ smallRecords q V ε, failure W Y V Z (ω*F.card) (d.paint B) (d.record B) i :=
    ⟨d.record B i,mem_filter.mpr ⟨mem_records.mpr (leftover_sub _ _ _),m.1⟩,rfl,m.2⟩
  have e := Batches.cover univ d.trial.w (fun i _ => (d.trial.pos i).le)
    (smallRecords q V ε) P (fun Z => failure W Y V Z (ω*F.card) (d.paint B) (d.record B)) h
  have v := e.trans (sum_le_sum fun Z hz => one_record g r d.words d.rows B hz)
  rw [sum_const,nsmul_eq_mul] at v
  refine v.trans ((mul_le_mul_of_nonneg_right (small_count q V ε g.tilt)
    (exp_pos _).le).trans ?_)
  rw [← exp_add]
  have t₁ := mul_le_mul_of_nonneg_right g.union (Nat.cast_nonneg V.card : (0:ℝ) ≤ _)
  refine le_trans (exp_le_exp.mpr (show _ ≤ -(ω*ρ/8*V.card) by linarith only [t₁])) ?_
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) g.tail

include g r in
theorem success (b : (B.card:ℝ) ≤ η*(V.card:ℝ)^k) :
    1 ≤ 2 * ∑ i with d.good B ω ε i, d.trial.w i := by
  have m := d.trial.mass
  rw [← sum_filter_add_sum_filter_not univ (fun i => (area (d.record B i):ℝ) ≤ ε*V.card),
    ← sum_filter_add_sum_filter_not _ (fun i =>
      Few (d.result B i) W Y V (d.record B i) (ω*F.card)),filter_filter,filter_filter] at m
  simp only [not_le] at m
  unfold good
  have aux (x y z : ℝ) (a : x+y+z=1) (l : x ≤ 1/4) (u : z ≤ 1/4) : 1 ≤ 2*y := by
    linarith
  have u := d.record_large b g.left g.deletes
  have t := d.few_total g r B
  apply aux _ _ _ _ t u
  refine Eq.trans ?_ m
  congr 6

end Input

end
end Designs.Resolvable.Omissions
