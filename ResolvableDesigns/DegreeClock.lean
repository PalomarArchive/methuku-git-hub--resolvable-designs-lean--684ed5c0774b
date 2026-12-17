module

public import ResolvableDesigns.MatchState

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {V β : Type} [DecidableEq V] {b : ℕ} {c : ℝ}

namespace Graph
variable {H : Graph V β} {M : Finset β} {A T : Finset V} {v : V}
open Real
variable {p L D C τ ξ : ℝ} {N j r : ℕ}

def radius (τ C p : ℝ) (j : ℕ) := τ*exp (C*(j*p))

/-- L is the total time. D is a lower bound for the target degrees.
The time discretization may be refined after the graph is fixed. -/
structure Clock (b N : ℕ) (p L D C τ ξ : ℝ) : Prop where
  pos : 0 < p
  steps : (N : ℝ)*p = L
  small : (b : ℝ)*p ≤ 1/2
  block : 1 ≤ b
  low : 0 < D
  lower : D ≤ exp (-(2*b*L))
  fast : 7*b/D ≤ C
  tiny : 0 < τ
  final : τ*exp (C*L) ≤ ξ/2
  finish : exp (-L) ≤ ξ/2
  tol : ξ ≤ 1

theorem Clock.rate (a : Clock b N p L D C τ ξ) : 0 ≤ C :=
  (div_nonneg (by positivity) a.low.le).trans a.fast

theorem Clock.elapsed (a : Clock b N p L D C τ ξ) (g : j ≤ N) : j*p ≤ L :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g) a.pos.le).trans_eq a.steps

theorem Clock.radius_range (a : Clock b N p L D C τ ξ) (g : j ≤ N) :
    τ ≤ radius τ C p j ∧ radius τ C p j ≤ ξ/2 := by
  unfold radius
  constructor
  · have := a.pos
    have := a.rate
    exact le_mul_of_one_le_right a.tiny.le (one_le_exp_iff.mpr (by positivity))
  · exact (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (a.elapsed g) a.rate)) a.tiny.le).trans a.final

theorem Clock.target_range (a : Clock b N p L D C τ ξ) (g : j ≤ N) (le : r ≤ b) :
    D ≤ target p r j ∧ target p r j ≤ 1 := by
  have hp := a.pos
  have w := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr le) hp.le).trans a.small
  have h : 0 ≤ (r : ℝ)*p := by positivity
  have s : 0 < 1-(r : ℝ)*p := by linarith
  refine ⟨a.lower.trans ?_,pow_le_one₀ s.le (by linarith)⟩
  have u : exp (-(2*r*p)) ≤ 1-r*p := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have v := mul_le_mul_of_nonneg_left (add_one_le_exp (2*r*p)) s.le
    linarith [mul_nonneg h (show 0 ≤ 1-2*(r:ℝ)*p by linarith)]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le u j)
  rw [← exp_nat_mul,exp_le_exp]
  have m := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr le) (a.elapsed g)
    (by positivity) (Nat.cast_nonneg _)
  linarith

theorem Clock.terminal (a : Clock b N p L D C τ ξ) : target p 1 N ≤ ξ/2 := by
  have w := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr a.block) a.pos.le).trans a.small
  rw [Nat.cast_one] at w
  unfold target
  rw [Nat.cast_one,one_mul]
  refine le_trans (pow_le_pow_left₀ (by linarith : 0 ≤ 1-p)
    (show 1-p ≤ exp (-p) by linarith [add_one_le_exp (-p)]) N) ?_
  rw [← exp_nat_mul,mul_neg,a.steps]
  exact a.finish

end Graph

end
end Designs.Resolvable.Nibble
