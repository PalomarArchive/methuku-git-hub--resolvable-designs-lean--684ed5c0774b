module

public import ResolvableDesigns.ProductTails
public import ResolvableDesigns.MaskErrors

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Function
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] {d : ι → Draw α}
  {i : ι} {s : Finset ι} {x y : ι → α} {F : (ι → α) → ℝ} {b t u : ℝ}
variable {m : ℕ} {γ : ℝ}

theorem scaled_tails (d : ι → Draw α) (a : On s F) (e : Change F b)
    (size : s.card ≤ m) (hb : 0 < b) (pos : 0 < γ) (small : γ ≤ 1)
    (hu : 2*γ*m*b ≤ u) :
    (product d).prob (fun x => u ≤ |F x - mean (product d) F|) ≤
      2 * exp (-(γ^2*m)) := by
  have g : γ/b*b = γ := div_mul_cancel₀ _ hb.ne'
  apply (tails d a e (by positivity : 0 ≤ γ/b) (g.le.trans small) u).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [exp_le_exp,g]
  have v : γ/b * (2*γ*m*b) = 2*γ^2*m := by field_simp
  have l := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ γ/b)
  rw [v] at l
  linarith only [l,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size) (sq_nonneg γ)]

omit [DecidableEq ι] in
theorem on_univ (F : (ι → α) → ℝ) : On univ F :=
  fun _ _ v => congrArg F (funext fun i => v i (mem_univ _))

theorem complement (p : Draw α) (P : α → Prop) [DecidablePred P] :
    p.prob (fun x => ¬P x) + p.prob P = 1 := by
  rw [Draw.prob,Draw.prob,sum_filter,sum_filter,← sum_add_distrib,← p.mass]
  apply sum_congr rfl
  intro i _
  by_cases h : P (p.value i) <;> simp [h]

theorem simult (p : Draw α) {I : Type} (A : Finset I)
    (ok : α → Prop) [DecidablePred ok] (Q : I → α → Prop) [∀ i, DecidablePred (Q i)]
    (cover : ∀ x, ¬ok x → ∃ i ∈ A, Q i x)
    (a : ∀ i ∈ A, p.prob (Q i) ≤ 2*exp (-u)) (size : 4*A.card ≤ exp u) :
    1/2 ≤ p.prob ok := by
  have l := (prob_cover p A _ Q cover).trans (sum_le_sum a)
  rw [sum_const,nsmul_eq_mul,exp_neg,← mul_assoc,← div_eq_mul_inv] at l
  have b : p.prob (fun x => ¬ok x) ≤ 1/2 := l.trans
    (by rw [div_le_iff₀ (exp_pos _)]; linarith)
  linarith only [b,complement p ok]

theorem large_cut (a : ℝ) (k : ℕ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in Filter.atTop, a*(n:ℝ)^k ≤ exp (γ*n) := by
  have hp : 0 < γ^(k+1)/(↑(k+1).factorial:ℝ) := by positivity
  filter_upwards [eventually_constant a hp] with n h
  have g := Real.pow_div_factorial_le_exp (γ*n) (by positivity) (k+1)
  rw [mul_pow,pow_succ (n:ℝ)] at g
  apply le_trans _ g
  rw [div_eq_mul_inv]
  have u := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (n:ℝ)^k by positivity)
  rw [div_eq_mul_inv] at u
  linarith only [u]

end
end Designs.Resolvable.Sampling
