module

public import ResolvableDesigns.EdgeLoss

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {V β : Type} [DecidableEq V] {b : ℕ} {c : ℝ}

namespace Graph
variable {H : Graph V β} {M : Finset β} {A T : Finset V} {v : V}
variable {F : Sets V} {d e p y : ℝ}

def decay (H : Graph V β) (F : Sets V) (A : Finset V) :=
  ∑ f ∈ H.edges A, H.w f * (F.value A - F.value (A \ H.pts f))

theorem decay_sum (H : Graph V β) (F : Sets V) (A : Finset V) :
    H.decay F A = ∑ x ∈ F.alive A, F.w x * H.loss A (F.pts x) := by
  simp only [decay,Sets.loss_eq,Sets.lost,loss_sum,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun f _ => by
    simp only [disjoint_comm,mul_comm]

theorem Unit.decay_estimate (a : H.Unit b c) (hc : 0 ≤ c) (he : 0 ≤ e)
    (sub : A ⊆ H.U) (close : ∀ v ∈ A, |H.through A v - d| ≤ e)
    (t : F.Test H.U b c) :
    |H.decay F A - F.value A * (F.rank*d)| ≤ b*(e+b*c) := by
  rw [decay_sum,Sets.value,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have bound (x : F.ι) (hx : x ∈ F.alive A) :
      |F.w x * H.loss A (F.pts x) - F.w x * (F.rank*d)| ≤ F.w x * (b*(e+b*c)) := by
    obtain ⟨m,u⟩ := mem_filter.mp hx
    rw [← mul_sub,abs_mul,abs_of_nonneg (t.pos x m)]
    apply mul_le_mul_of_nonneg_left _ (t.pos x m)
    have g := a.loss_estimate hc sub close u ((t.size x m).le.trans t.bound)
    rw [t.size x m] at g
    exact g.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t.bound) (by positivity))
  apply (sum_le_sum bound).trans
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) (t.value_range A).2

theorem Unit.mean_estimate (a : H.Unit b c) (hc : 0 ≤ c) (he : 0 ≤ e)
    (sub : A ⊆ H.U) (close : ∀ v ∈ A, |H.through A v - d| ≤ e)
    (t : F.Test H.U b c) (near : |F.value A-y| ≤ e) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    |H.decay F A - y*(F.rank*d)| ≤ b*(2*e+b*c) := by
  have r : (F.rank : ℝ)*d ≤ b := (mul_le_of_le_one_right (Nat.cast_nonneg _) hd').trans
    (Nat.cast_le.mpr t.bound)
  have err := mul_le_mul near r (by positivity) he
  rw [← abs_of_nonneg (show 0 ≤ (F.rank : ℝ)*d by positivity),← abs_mul,sub_mul] at err
  apply (abs_sub_le _ (F.value A * (F.rank*d)) _).trans
  apply (add_le_add (a.decay_estimate hc he sub close t) err).trans_eq
  ring

end Graph

end
end Designs.Resolvable.Nibble
