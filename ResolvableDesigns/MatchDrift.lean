module

public import ResolvableDesigns.DegreeClock

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {V β : Type} [DecidableEq V] {b : ℕ} {c : ℝ}

namespace Graph
variable {H : Graph V β} {M : Finset β} {A T : Finset V} {v : V}
variable {p L D C τ ξ t m : ℝ} {N j : ℕ}
variable {F : Sets V}

theorem Clock.increase (a : Clock b N p L D C τ ξ) (g : j ≤ N) :
    (p/target p (b-1) j)*(7*b*radius τ C p j) ≤
      radius τ C p (j+1)-radius τ C p j := by
  have hd := (a.target_range g (Nat.sub_le b 1)).1
  have le := (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 7*b) a.low hd).trans a.fast
  have hp := a.pos
  have hr := a.tiny.trans_le (a.radius_range g).1
  calc
    _ = radius τ C p j * ((7*b/target p (b-1) j)*p) := by ring
    _ ≤ radius τ C p j * (C*p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le hp.le) hr.le
    _ ≤ radius τ C p j * (Real.exp (C*p)-1) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (C*p)]) hr.le
    _ = _ := by
      simp only [radius,Nat.cast_add,Nat.cast_one,add_mul,one_mul,mul_add,Real.exp_add]
      ring

def rates (H : Graph V β) (p d : ℝ) (f : β) := (p/d)*H.w f

theorem Unit.move [DecidableEq β] (a : H.Unit b c)
    (clk : Clock b N p L D C τ ξ) (g : j ≤ N)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (codeg : b*c ≤ τ) (cost : t*(b*c) ≤ τ)
    (close : ∀ v ∈ H.rest M, |H.through (H.rest M) v - target p (b-1) j| ≤ radius τ C p j)
    (sample : Chance (H.edges (H.rest M)) (H.rates p (target p (b-1) j)))
    (test : F.Test H.U b c) (near : |H.deviation p j M F| < radius τ C p j) :
    Drift sample.draw t (b*c) (radius τ C p (j+1) - radius τ C p j)
      (H.deviation p j M F) (fun h => H.deviation p (j+1) (M ∪ sample.draw.value h) F) := by
  let y := F.mass * target p F.rank j
  have up := clk.target_range g test.bound
  have y1 : y ≤ 1 := (mul_le_of_le_one_left (clk.low.le.trans up.1) test.total).trans up.2
  have eq : F.mass * target p F.rank (j+1) = y - p*y*F.rank := by
    simp only [y,target,pow_succ]
    ring
  have ranges := clk.radius_range g
  have bound := clk.target_range g (Nat.sub_le b 1)
  have mean := a.drift_estimate hc (clk.tiny.le.trans ranges.1)
    (ranges.2.trans (by linarith [clk.tol])) sdiff_subset close test near.le y1
    (clk.low.trans_le bound.1) bound.2 clk.pos.le (codeg.trans ranges.1) ht
    (cost.trans ranges.1)
  simp only [deviation,eq]
  apply one_drift sample M (fun R => F.value (H.rest R)) (p*y*F.rank) _ y _
    (mul_nonneg (Nat.cast_nonneg _) hc)
  · simp only [rest_insert,rates,mul_assoc (p / target p (b-1) j),← mul_sum]
    exact le_trans mean (clk.increase g)
  · intro f hf
    rw [rest_insert]
    exact test.loss hc _ (a.size f (mem_filter.mp hf).1).le

end Graph

end
end Designs.Resolvable.Nibble
