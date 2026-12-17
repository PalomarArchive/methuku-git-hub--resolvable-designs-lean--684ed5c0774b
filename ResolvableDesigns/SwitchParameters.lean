module

public import ResolvableDesigns.CombineSwitch

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy Filter
variable {k l m M : ℕ} {β ρ η : ℝ}

theorem switch_tail (hm : 8*192^2 ≤ m) (hl : 48*l ≤ m) :
    2*((l:ℝ)+1) ≤ exp ((m:ℝ)/192) := by
  have a : (8:ℝ)*192^2 ≤ m := by exact_mod_cast hm
  have b : (l:ℝ)+1 ≤ m := by exact_mod_cast (by omega : l+1 ≤ m)
  have t := Real.pow_div_factorial_le_exp ((m:ℝ)/192) (by positivity) 2
  norm_num [Nat.factorial] at t
  nlinarith only [b,t, mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) m)]

theorem switch_scale (hk : 2 ≤ k) (hβ : 0 < β) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ β ∧ 8*ρ*k ≤ 1 ∧ 8*ρ*k ≤ β := by
  have kp : 0 < (k:ℝ) := by positivity
  let r := min β 1 / (8*k)
  have t : 0 < r := by unfold r;positivity
  have e : 8*r*k = min β 1 := by unfold r;field_simp
  have u := e.le.trans (min_le_left β 1)
  have a : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  exact ⟨r,t,by nlinarith,e.le.trans (min_le_right _ _),u⟩

theorem switch_size (hk : 2 ≤ k) (hr : 0 < ρ)
    (a : 8*ρ*k ≤ 1) (b : 8*ρ*k ≤ β) :
    ∀ᶠ M : ℕ in atTop, ∃ m : ℕ, 8*192^2 ≤ m ∧ 4*m*k ≤ M ∧ ρ*M ≤ m ∧
      ρ*M ≤ ((m*(2*k):ℕ):ℝ) ∧ ((m*(2*k):ℕ):ℝ) ≤ β*M := by
  filter_upwards [Omissions.eventually_constant (8*192^2) hr] with M h
  let m := ⌊ρ*M⌋₊ + 1
  have u : ρ*M ≤ (m:ℝ) := by
    simpa [m] using (Nat.lt_floor_add_one (ρ*M)).le
  have e : (m:ℝ) ≤ 2*(ρ*M) := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ ρ*M by positivity),h]
  have l : (4:ℝ)*m*k ≤ 8*ρ*k*M := by
    linarith only [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) k)]
  have w := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) M)
  have r : (4:ℝ)*m*k ≤ M := by linarith only [w,l]
  refine ⟨m,by exact_mod_cast h.trans u,by exact_mod_cast r,u,u.trans ?_,?_⟩
  · exact_mod_cast Nat.le_mul_of_pos_right m (by omega : 0 < 2*k)
  · push_cast
    linarith only [l,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) M),
      show (0:ℝ) ≤ m*(k:ℝ) by positivity]

end
end Designs.Resolvable.Exchange
