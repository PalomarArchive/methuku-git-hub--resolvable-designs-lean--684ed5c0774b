module

public import ResolvableDesigns.FactorialRatio

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Entropy
variable {k M a b m r l : ℕ}

def factor (k : ℕ) := (k.factorial:ℝ)*exp k*2^(k-1)
def rate (k M : ℕ) := factor k / (M:ℝ)^(k-1)

theorem factor_pos (k : ℕ) : 0 < factor k := by unfold factor;positivity
theorem rate_pos (k : ℕ) (h : 0 < M) : 0 < rate k M :=
  div_pos (factor_pos _) (by positivity)

theorem log_rate (hk : 1 ≤ k) (h : 0 < M) :
    log (rate k M) = log (k.factorial:ℝ) + k + ((k:ℝ)-1)*(log 2-log M) := by
  unfold rate
  rw [log_div (factor_pos _).ne' (by positivity),factor,log_mul (by positivity)
    (by positivity),log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,log_pow,
    Nat.cast_sub hk,Nat.cast_one]
  ring

def logParts (m k : ℕ) :=
  log ((m*k).factorial:ℝ) - log (m.factorial:ℝ) - m*log (k.factorial:ℝ)

theorem log_parts {X : Type} [Fintype X] [DecidableEq X] {S : Finset X}
    (hk : 1 ≤ k) (e : S.card = m*k) :
    log ((partitions k S).card:ℝ) = logParts m k := by
  have hp : (0:ℝ) < (partitions k S).card :=
    Nat.cast_pos.mpr (card_pos.mpr (partitions_nonempty e))
  have h : ((partitions k S).card:ℝ)*m.factorial*(k.factorial:ℝ)^m = (m*k).factorial :=
    by exact_mod_cast (partition_card hk e).trans (congrArg Nat.factorial e)
  have u := congrArg log h
  rw [log_mul (by positivity) (by positivity),log_mul hp.ne' (by positivity),log_pow] at u
  unfold logParts
  linarith

theorem ratio_step (hk : 1 ≤ k) (hm : 0 < m) (e : r+l=m) :
    logParts r k - logParts m k ≤
      l * (log (k.factorial:ℝ) + k - ((k:ℝ)-1)*log (m*k:ℕ)) := by
  have u := factorial_ratio_lower (Nat.mul_le_mul_right k (show r ≤ m by omega))
  rw [Nat.cast_mul,Nat.cast_mul] at u
  have b := factorial_ratio_upper (show r ≤ m by omega)
  have p : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have g := log_le_log p
    (show (m:ℝ) ≤ ↑(m*k:ℕ) from Nat.cast_le.mpr (Nat.le_mul_of_pos_right m hk))
  have y : (r:ℝ)+l=m := by exact_mod_cast e
  unfold logParts
  push_cast at *
  rw [show (r:ℝ)=(m:ℝ)-l by linarith] at u b ⊢
  linarith only [u,b,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg l)]

end
end Designs.Resolvable.Omissions
