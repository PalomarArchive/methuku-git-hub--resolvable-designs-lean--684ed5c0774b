module

public import ResolvableDesigns.DoubleCost

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {C : ℝ}
  {D : Family n k} {T R : Face n k} {x : Fin n} {i j : Fin q}

def overhead (q M : ℕ) :=
  (1+(q:ℝ)^2)*(1 + log (q*M:ℕ)) + q.factorial*log ((M:ℝ)+1)

def estimate (k q M D f : ℕ) (C : ℝ) :=
  2*((D:ℝ)/k * scale k M) - 2*coeff k*f +
    error q C*((f:ℝ)^2/M) + overhead q M

/-- Paper II, §4, the bound for H times the sum of squares of the
colouring counts. The logarithmic error is explicit. The estimate
holds also if no colouring exists. -/
theorem Sparse.maskcount (g : Sparse k U V C) :
    ((families k U).card:ℝ) * squares k U ≤
    exp (estimate k q V.card (total U) (missing U V) C) := by
  have l : ((full U).card:ℝ) ≤ V.card := by exact_mod_cast card_le_card (g.inside.full_sub g.qpos)
  have e : estimate k q V.card (total U) (missing U V) C =
    mainTerm k V U C + q.factorial*log ((V.card:ℝ)+1) := by
    unfold estimate mainTerm price overhead
    ring
  rw [e,exp_add,exp_nat_mul,exp_log (by positivity)]
  exact g.double_bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (exp_pos _).le)

theorem maskcount (hk : 1 ≤ k) :
    ∃ q ≥ 3, ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (V : Finset (Fin n)) (U : Fin n → Finset (Fin q)),
      0 < V.card → Inside U V → (missing U V:ℝ) ≤ loss k/2*V.card →
      ((families k U).card:ℝ) * squares k U ≤
        exp (estimate k q V.card (total U) (missing U V) C) := by
  obtain ⟨q,h,C,g⟩ := choose_parameters hk
  exact ⟨q,h,C,g.pos,fun _ _ _ p i b => (Sparse.mk hk g p i b).maskcount⟩

end
end Designs.Resolvable.Omissions
