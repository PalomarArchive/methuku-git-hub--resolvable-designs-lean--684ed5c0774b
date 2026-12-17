module

public import ResolvableDesigns.CubeGrid

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open ArrayPlan Sampling Filter Real Rectangles
variable {n r t g j k v : ℕ} {α β δ ε η p : ℝ}

theorem price_upper (u : 1 ≤ j) :
    526855*(price j (density j):ℝ) ≤ (30000000000000/(j:ℝ))*(2^j:ℕ) := by
  have jp : 0 < (j:ℝ) := by positivity
  have b : 0 < density j := by unfold density; positivity
  have z : ((amount (density j) (2^j)):ℝ) ≤ 3*density j*(2^j:ℕ) := by
    unfold amount
    rw [Int.cast_natCast]
    exact Nat.floor_le (by positivity)
  have w : (price j (density j):ℝ) =
      16*(40*((j:ℝ)+1)^3+1048577)*(amount (density j) (2^j):ℝ) := by
    unfold price allowance charge
    push_cast
    ring
  have e : (j:ℝ)+1 ≤ 2*j := by linarith only [show (1:ℝ) ≤ j by exact_mod_cast u]
  have m : 40*((j:ℝ)+1)^3+1048577 ≤ 1048897*(j:ℝ)^3 := by
    linarith only [pow_le_pow_left₀ (by positivity) e 3,
      one_le_pow₀ (show (1:ℝ) ≤ j by exact_mod_cast u) (n := 3)]
  rw [w]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left m (by norm_num)) z
    (by unfold amount;positivity) (by positivity)) (by norm_num))
  unfold density
  field_simp
  norm_num

theorem choose_grid (hk : 2 ≤ k) (d : 0 < δ) (e : 0 < η) :
    ∃ j, 16 ≤ 2^j ∧ 0 < density j ∧ 2*density j < 1 ∧ 4*density j ≤ η ∧
      Grid k (2^j) (density j) ∧
      526855*(price j (density j):ℝ) ≤ δ*(2^j:ℕ) := by
  obtain ⟨j,u,g,m,l⟩ := ((eventually_ge_atTop (4:ℕ)).and ((eventual_grid hk).and
    ((Omissions.eventually_constant 30000000000000 d).and
      (Omissions.eventually_constant 4 e)))).exists
  have w : (4:ℝ) ≤ j := by exact_mod_cast u
  have x : (0:ℝ) < j := by positivity
  have a : (j:ℝ) ≤ (j:ℝ)^4 := by exact_mod_cast Nat.le_self_pow (by decide : 4 ≠ 0) j
  have b : density j ≤ 1/(j:ℝ) :=
    one_div_le_one_div_of_le x a
  refine ⟨j,le_trans (by decide : 16 ≤ 2^4) (Nat.pow_le_pow_right (by decide) u),
    by unfold density; positivity,?_,?_,g,?_⟩
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b zero_le_two)
    rw [← mul_div_assoc,div_lt_iff₀ x];linarith only [w]
  · apply le_trans (mul_le_mul_of_nonneg_left b (by norm_num))
    rw [← mul_div_assoc,mul_one,div_le_iff₀ x]
    exact l
  · exact (price_upper (by omega : 1 ≤ j)).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ x).mpr m) (by positivity))

theorem symbolic : Select.Symbolic := by
  intro k t v hk ht hv
  refine ⟨1028,?_⟩
  intro η d
  obtain ⟨δ,ε,α,β,r⟩ := choose_rates v d
  obtain ⟨j,g,z,a,b,s,w⟩ := choose_grid (ht.trans hk.le) r.four d
  refine ⟨2^j,limit (2^j),density j,z,a,b,s,?_⟩
  filter_upwards [r.eventually hk ht hv g] with n h
  exact finite_plan h w

/-- Paper II, Proposition 2. All choices precede the completion. -/
theorem propositionTwo : PropositionTwo := Select.proposition_of_symbolic symbolic

end
end Designs.Resolvable.Layout
