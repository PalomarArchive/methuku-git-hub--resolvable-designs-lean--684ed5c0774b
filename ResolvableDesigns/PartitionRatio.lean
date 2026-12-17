module

public import ResolvableDesigns.PartitionRate

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} [Fintype X] [DecidableEq X]
  {S : Finset X} {P : Finset (Finset X)} {n k m M r l B : ℕ} {R : Finset X}

theorem log_ratio (hk : 1 ≤ k) (hm : 0 < M) (h : M ≤ 2*(m*k)) (e : r+l=m) :
    logParts r k - logParts m k ≤ l * log (rate k M) := by
  have hp : (0:ℝ) < M := Nat.cast_pos.mpr hm
  have ha : 0 < (↑(m*k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have u := log_le_log hp (show (M:ℝ) ≤ 2*↑(m*k:ℕ) by exact_mod_cast h)
  rw [log_mul (by norm_num) ha.ne'] at u
  have mpos : 0 < m := by
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z] at h
    omega
  rw [log_rate hk hm]
  refine (ratio_step hk mpos e).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have p : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr p)]

/-- A uniform partition contains a prescribed collection of l disjoint
blocks at a cost of order M^(1-k) per block, up to full partitions. -/
theorem ratio_spread (hk : 1 ≤ k) (hp : 0 < M) (h : M ≤ 2*S.card)
    (s : S.card = m*k) (v : R.card = r*k) (e : r+l=m) :
    ((partitions k R).card:ℝ) ≤ (partitions k S).card * rate k M ^ l := by
  have p : 0 < ((partitions k R).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (partitions_nonempty v))
  have t : 0 < ((partitions k S).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (partitions_nonempty s))
  rw [← log_le_log_iff p (mul_pos t (pow_pos (rate_pos k hp) _)),
    log_mul t.ne' (pow_pos (rate_pos k hp) _).ne',log_pow,log_parts hk v,log_parts hk s]
  linarith only [log_ratio hk hp (by rwa [← s] : M ≤ 2*(m*k)) e]

end
end Designs.Resolvable.Omissions
