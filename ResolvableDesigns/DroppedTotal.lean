module

public import ResolvableDesigns.DropMean

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}
  {T R : Face n k} {i j : Fin q} {B : Family n k}

theorem Ready.drop_column (h : Ready k V.card S) (s : ∀ i, S i ⊆ V) (B : Family n k)
    (i : Fin q) :
    mean h.sample (fun c => ((dropped V B c i).card:ℝ)) ≤
    B.card*rate k V.card + (V.card:ℝ)^k *
      (q*(k:ℝ)^2*V.card^(k-2)*rate k V.card^2) := by
  have u (w : h.sample.Ω) : dropped V B (h.sample.value w) i ⊆ within k V := by
    intro T ht
    exact mem_within.mpr (within_of_columns (mem_columns.mpr (h.valid w)) s
      (i := i) (mem_filter.mp ht).1)
  rw [mean_count h.sample (fun c => dropped V B c i) (within k V) u]
  refine (sum_le_sum (s := within k V) (fun T _ => h.drop_one V B i T)).trans ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card inter_subset_right)) (rate_pos _ h.pos).le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast within_count k V) (by positivity))

theorem Ready.drop_total (h : Ready k V.card S) (s : ∀ i, S i ⊆ V) (B : Family n k) :
    mean h.sample (fun c => (copies (dropped V B c):ℝ)) ≤
    q*(B.card*rate k V.card + (V.card:ℝ)^k *
      (q*(k:ℝ)^2*V.card^(k-2)*rate k V.card^2)) := by
  have t := sum_le_sum (s := univ) fun i _ => h.drop_column s B i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  unfold mean at t ⊢
  rw [sum_comm] at t
  simpa only [copies,Nat.cast_sum,mul_sum] using t

theorem rate_collision (hk : 2 ≤ k) (hp : 0 < M) :
    (M:ℝ)^k * (q*(k:ℝ)^2*M^(k-2)*rate k M^2) = q*(k:ℝ)^2*factor k^2 := by
  have u : (0:ℝ) < M := Nat.cast_pos.mpr hp
  have e : (M:ℝ)^k*(M:ℝ)^(k-2) = ((M:ℝ)^(k-1))^2 := by
    rw [← pow_add,← pow_mul,show k+(k-2)=(k-1)*2 by omega]
  unfold rate
  rw [div_pow]
  field_simp
  rw [← e]
  ring

end
end Designs.Resolvable.Omissions
