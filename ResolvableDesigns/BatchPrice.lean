module

public import ResolvableDesigns.InstallBatches

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange Filter
variable {n k t m q b c : ℕ} {a δ κ η ε C : ℝ}

def price (k : ℕ) (C : ℝ) := 8*C*(16+k)*32^(k-1)

theorem price_pos (k : ℕ) (hc : 0 < C) : 0 < price k C := by unfold price;positivity

theorem price_bound (hk : t ≤ k) (ht : 1 ≤ t) (hn : 0 < n)
    (ha : 0 < a) (pos : 0 < C) (hδ : 0 < δ)
    (hm : a/2*n ≤ m) (hb : a*b ≤ δ*(n:ℝ)^(t-1)) (hc : (c:ℝ) ≤ δ*(n:ℝ)^(t-1)) :
    rate k b c m a C ≤ price k C * δ / (n:ℝ)^(k-t) := by
  have hm' : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  have first : 2^k*(8*a)^k*(4*b) + k*(2^(k-1)*(8*a)^(k-1)*(4*c)) ≤
      4*(16*a)^(k-1)*(16+k)*(δ*(n:ℝ)^(t-1)) := by
    rw [← mul_pow,← mul_pow,show (2:ℝ)*(8*a) = 16*a by ring,
      show (16*a)^k = (16*a)^(k-1)*(16*a) by
        rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 64*(16*a)^(k-1)),
      mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4*(16*a)^(k-1)*k)]
  have cost : (16*a)^(k-1)*(n:ℝ)^(t-1)*n^(k-t) ≤ (32:ℝ)^(k-1)*(m:ℝ)^(k-1) := by
    rw [mul_assoc,← pow_add,show t-1+(k-t) = k-1 by omega,← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left first (by positivity : 0 ≤ C/(m:ℝ)^(k-1))) zero_le_two).trans ?_
  unfold price
  rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 8*C*(16+k)*δ)]

theorem visit_cut (k : ℕ) (ht : 2 ≤ t) (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ b c : ℕ, c ≤ b → δ/2*(n:ℝ)^(t-1) ≤ c → visitSize n k b c a := by
  have g : 0 < (8*a)^k*(δ/2) := by positivity
  filter_upwards [eventually_ge_atTop 1,large_cut (8*((k:ℝ)+1)) (k+1) g] with n hn l b c bc u
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have w : (n:ℝ) ≤ (n:ℝ)^(t-1) := le_self_pow₀ np (by omega)
  have r : δ/2*n ≤ (c:ℝ) := (mul_le_mul_of_nonneg_left w (by positivity)).trans u
  unfold visitSize
  refine le_trans ?_ (l.trans (exp_le_exp.mpr ?_))
  · rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right np
      (by positivity : (0:ℝ) ≤ 4*((k:ℝ)+1)*n^k)]
  · rw [min_eq_right (by exact_mod_cast Nat.mul_le_mul_left 4 bc : (4:ℝ)*c ≤ 4*b)]
    linarith only [mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (8*a)^k)]

end
end Designs.Resolvable.Batches
