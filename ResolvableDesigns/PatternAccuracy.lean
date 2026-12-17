module

public import ResolvableDesigns.BalancedQuota

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}
variable {F : Family n k} {ν : ℝ} {v : ℕ}
open Omissions
variable {Z Y W : Board n r} {m : ℕ} {S : Finset (Fin r)} {τ : ℝ}
variable {a b u : ℝ} {l : ℕ}

structure Accurate (k : ℕ) (p σ τ : ℝ) : Prop where
  block : 2 ≤ k
  pos : 0 < p
  half : 2*p < 1
  close : 0 < τ
  small : τ ≤ 1/2
  slack : 0 < σ
  error : 32*σ ≤ τ*p
  precision : ((k:ℝ)+4)*σ ≤ τ*(p^k)^2

theorem accuracy (hk : 2 ≤ k) (hp : 0 < p) (hs : 2*p < 1) (hτ : 0 < τ)
    (h : τ ≤ 1/2) : ∃ σ : ℝ, Accurate k p σ τ := by
  let σ := min (τ*p/32) (τ*(p^k)^2/((k:ℝ)+4))
  have u : σ ≤ τ*p/32 := min_le_left _ _
  have v : σ ≤ τ*(p^k)^2/((k:ℝ)+4) := min_le_right _ _
  exact ⟨σ,hk,hp,hs,hτ,h,by unfold σ;positivity,by linarith,
    by rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp v⟩

theorem Accurate.p_one (u : Accurate k p σ τ) : p ≤ 1 := by linarith [u.half]

theorem Accurate.slack_le (u : Accurate k p σ τ) : 4*σ ≤ p := by
  linarith only [u.error,u.pos,mul_le_mul_of_nonneg_right u.small u.pos.le]

theorem Accurate.weak (u : Accurate k p σ τ) : ((k:ℝ)+4)*σ ≤ τ*p^k :=
  u.precision.trans (mul_le_mul_of_nonneg_left
    (by rw [sq];exact mul_le_of_le_one_right (pow_nonneg u.pos.le _) (pow_le_one₀ u.pos.le u.p_one)) u.close.le)

theorem Accurate.loose (u : Accurate k p σ τ) : 2*σ ≤ τ*p^k := by
  linarith only [u.weak,u.slack,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) u.slack.le]

theorem powers (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h : |a-b| ≤ σ) (l : ℕ) : |a^l-b^l| ≤ l*σ := by
  have pos := (abs_nonneg _).trans h
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ,pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      show a^l*a-b^l*b = (a^l-b^l)*a+b^l*(a-b) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg ha]
      exact (mul_le_of_le_one_right (abs_nonneg _) ha').trans ih
    · rw [abs_mul,abs_of_nonneg (pow_nonneg hb _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hb hb')).trans h

theorem Accurate.ratio_power (u : Accurate k p σ τ) (h : Pattern k p σ H)
    (hg : 0 < g) (b : U.card ≤ k) (l : ℕ) :
    |(ratio (joint H s U))^l - (p^U.card)^l| ≤ l*σ :=
  powers (ratio_bounds _).1 (ratio_bounds _).2 (pow_nonneg u.pos.le _)
    (pow_le_one₀ u.pos.le u.p_one) (h.fraction hg _ b) l

theorem Accurate.ratio_one (u : Accurate k p σ τ) (h : Pattern k p σ H)
    (hg : 0 < g) (s : Bool) (i : Fin g) (l : ℕ) :
    |(ratio (marks H s i))^l - p^l| ≤ l*σ :=
  powers (ratio_bounds _).1 (ratio_bounds _).2 u.pos.le u.p_one
    (h.single hg (by have := u.block;omega) s i) l

end
end Designs.Resolvable.ArrayPlan
