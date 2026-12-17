module

public import ResolvableDesigns.MeanLoss

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {V β : Type} [DecidableEq V] {b : ℕ} {c : ℝ}

namespace Graph
variable {H : Graph V β} {M : Finset β} {A T : Finset V} {v : V}
variable {F : Sets V} {d e p y : ℝ}
variable {t : ℝ}

/-- The proposed loss at a step is p times the rank times the target
value. Sample with probabilities scaled by p/d, where d is the current
target degree. -/
theorem Unit.drift_estimate (a : H.Unit b c) (hc : 0 ≤ c) (he : 0 ≤ e) (he' : e ≤ 1)
    (sub : A ⊆ H.U) (close : ∀ v ∈ A, |H.through A v - d| ≤ e)
    (test : F.Test H.U b c) (near : |F.value A-y| ≤ e) (hy : y ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (hp : 0 ≤ p) (codeg : b*c ≤ e)
    (ht : 0 ≤ t) (cost : t*(b*c) ≤ e) :
    let l := (p/d)*H.decay F A
    |p*y*F.rank-l| + t*(b*c)*l ≤ (p/d)*(7*b*e) := by
  have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have g := (a.mean_estimate hc he sub close test near hd.le hd').trans
    (show b*(2*e+b*c) ≤ 3*b*e by
      linarith [mul_le_mul_of_nonneg_left codeg hb])
  have yb : y*(F.rank*d) ≤ b := (mul_le_of_le_one_left (by positivity) hy).trans
    ((mul_le_of_le_one_right (Nat.cast_nonneg _) hd').trans (Nat.cast_le.mpr test.bound))
  have up : H.decay F A ≤ 4*b := by
    linarith [(abs_le.mp g).2,mul_le_mul_of_nonneg_left he' hb]
  have l : t*(b*c)*H.decay F A ≤ e*(4*b) :=
    (mul_le_mul_of_nonneg_left up (by positivity)).trans
      (mul_le_mul_of_nonneg_right cost (by positivity))
  have eq : p*y*F.rank = (p/d)*(y*(F.rank*d)) := by field_simp
  dsimp only
  rw [eq,← mul_sub,abs_mul,abs_of_nonneg (div_nonneg hp hd.le),
    abs_sub_comm,mul_left_comm (t*_),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

end Graph

end
end Designs.Resolvable.Nibble
