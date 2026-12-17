module

public import ResolvableDesigns.RecordCells

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}
  {T R : Face n k} {i j : Fin q} {B : Family n k}
variable {η ε : ℝ}

def expectedLoss (k q M : ℕ) (η : ℝ) :=
  (q:ℝ)*k + k*(q*(η * factor k * M + q*(k:ℝ)^2*factor k^2))

theorem Ready.record_loss (h : Ready k V.card (trim k V A))
    (hk : 2 ≤ k) (s : F ⊆ V) (a : Prescribes F A) (b : (B.card:ℝ) ≤ η*(V.card:ℝ)^k) :
    mean h.sample (fun c => (area (leftover V A (keep V B c)):ℝ)) ≤
      expectedLoss k q V.card η := by
  have e (u : h.sample.Ω) :
      (area (leftover V A (keep V B (h.sample.value u))):ℝ) ≤
        (q:ℝ)*k + k*copies (dropped V B (h.sample.value u)) := by
    rw [mul_comm (k:ℝ)]
    exact_mod_cast leftover_size (B := B) hk s a (mem_columns.mpr (h.valid u))
  refine (mean_le (g := fun c => (copies (dropped V B c):ℝ)) h.sample e).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (h.collisions_bound hk (trim_sub _ _ _) b) (Nat.cast_nonneg _)) _

theorem Ready.record_large (h : Ready k V.card (trim k V A))
    (hk : 2 ≤ k) (s : F ⊆ V) (a : Prescribes F A) (b : (B.card:ℝ) ≤ η*(V.card:ℝ)^k)
    (pe : 0 < ε) (l : 4*expectedLoss k q V.card η ≤ ε*V.card) :
    h.sample.prob (fun c => ε*V.card < (area (leftover V A (keep V B c)):ℝ)) ≤ 1/4 :=
  markov h.sample _ (fun _ => Nat.cast_nonneg _)
    (mul_pos pe (Nat.cast_pos.mpr h.pos))
    ((mul_le_mul_of_nonneg_left (h.record_loss hk s a b) (by norm_num : (0:ℝ) ≤ 4)).trans l)

end
end Designs.Resolvable.Omissions
