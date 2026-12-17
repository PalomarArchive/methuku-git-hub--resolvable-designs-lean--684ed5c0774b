module

public import ResolvableDesigns.MaskScale
public import ResolvableDesigns.FactorialLog

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Entropy
variable {a n k m M B H : ℕ}

/-- Logarithmic scale per block, and main term for the logarithm
of the number of partitions of a points into blocks of size k. -/
def scale (k M : ℕ) :=
  ((k:ℝ)-1)*(log M - 1) - log ((k-1).factorial:ℝ)

def cost (k M a : ℕ) :=
  (a:ℝ)/k * scale k M + coeff k * term M a

theorem factorial_log_step (hk : 1 ≤ k) :
    log (k.factorial:ℝ) = log k + log ((k-1).factorial:ℝ) := by
  have u : k.factorial = k * (k-1).factorial := by
    simpa [Nat.sub_add_cancel hk] using Nat.factorial_succ (k-1)
  have p : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [u,Nat.cast_mul,log_mul p.ne' (by positivity)]

theorem cost_eq (hk : 1 ≤ k) (hp : 0 < M) (e : a = m*k) :
    (a:ℝ)*log a - a - m*log (k.factorial:ℝ) - (m*log m - (m:ℝ)) = cost k M a := by
  by_cases h : m = 0
  · simp [e,h,cost,term]
  have p : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have t : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have b : (0:ℝ) < M := Nat.cast_pos.mpr hp
  rw [cost,term,coeff,scale,e,Nat.cast_mul,log_div (mul_pos p t).ne' b.ne',
    log_mul p.ne' t.ne',factorial_log_step hk]
  field_simp
  ring

theorem partitions_le (hk : 1 ≤ k) (hp : 0 < M) (e : a = m*k)
    (u : a ≤ B) (hb : 0 < B)
    (h : H*m.factorial*k.factorial^m ≤ a.factorial) :
    (H:ℝ) ≤ exp (cost k M a + 1 + log B) := by
  by_cases z : H = 0
  · rw [z,Nat.cast_zero];exact (exp_pos _).le
  have p : (0:ℝ) < H := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
  have g : (H:ℝ)*m.factorial*(k.factorial:ℝ)^m ≤ a.factorial := by exact_mod_cast h
  have t := log_le_log (by positivity) g
  rw [log_mul (by positivity) (by positivity),log_mul p.ne' (by positivity),log_pow] at t
  rw [← log_le_iff_le_exp p]
  linarith only [factorial_upper_of_le u hb,factorial_lower m,cost_eq hk hp e,t]

end
end Designs.Resolvable.Omissions
