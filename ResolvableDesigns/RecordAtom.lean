module

public import ResolvableDesigns.RecordLoss

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}
  {T R : Face n k} {i j : Fin q} {B : Family n k}

def atomError (k q M : ℕ) := coeff k*(q:ℝ)*k + 2*q*(1+log M)

def logAtom (k : ℕ) (V F : Finset (Fin n)) (Z : Board n q) :=
  -((used q V F Z:ℝ)/k)*scale k V.card + coeff k*F.card + atomError k q V.card

theorem retained_size (hk : 2 ≤ k) (s : F ⊆ V) (a : Prescribes F A)
    (u : c ∈ columns k (trim k V A)) (v : keep V B c = d)
    (z : leftover V A (keep V B c) = Z) :
    (copies d:ℝ) = (used q V F Z:ℝ)/k := by
  subst d Z
  have p : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have t := available_total a (leftover_sub _ _ (keep V B c)) (leftover_fits s a _)
  rw [fills_total (keep_fills hk u)] at t
  rw [used,← t,add_assoc,Nat.add_sub_cancel,Nat.cast_mul,mul_div_cancel_right₀ _ p.ne']

theorem Ready.retained (h : Ready k V.card (trim k V A))
    (hk : 2 ≤ k) (s : F ⊆ V) (a : Prescribes F A) (B : Family n k)
    (d : Colouring n k q) (Z : Board n q) :
    h.sample.prob (fun c => keep V B c = d ∧ leftover V A (keep V B c) = Z) ≤
      exp (logAtom k V F Z) := by
  by_cases e : ∃ c ∈ columns k (trim k V A),
      keep V B c = d ∧ leftover V A (keep V B c) = Z
  · obtain ⟨c,u,v,z⟩ := e
    refine le_trans (Draw.prob_le _ _ _ (fun b g i => g.1 ▸ keep_sub V B b i))
      ((h.atom d).trans (exp_le_exp.mpr ?_))
    have l : (q:ℝ)*V.card ≤ area (trim k V A) + (F.card:ℝ) + (q:ℝ)*k :=
      by exact_mod_cast trim_loss h.order s a
    rw [retained_size hk s a u v z,logAtom,atomError]
    linarith only [mul_le_mul_of_nonneg_left l (coeff_nonneg h.order)]
  · rw [Draw.prob,filter_false_of_mem,sum_empty]
    · exact (exp_pos _).le
    · exact fun i _ y => e ⟨_,mem_columns.mpr (h.valid i),y⟩

end
end Designs.Resolvable.Omissions
