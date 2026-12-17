module

public import ResolvableDesigns.HoleBudget

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Greedy Sampling Filter Patch
variable {n k t r v m u w : ℕ} {a p ρ β δ τ ξ : ℝ}
  {F R A : Family n k} {Y Z Q : Board n r} {x : Fin n} {i : Fin r} {T : Face n k}
variable {P : ℝ} {b c z l j : ℕ}

structure Range (t r : ℕ) (P ρ : ℝ) (R : Family n k) : Prop where
  colours : (0:ℝ) < r
  total : ρ*n*r ≤ R.card
  localDegree : ∀ x : Fin n, ρ*r ≤ degree R {x}
  small : (k:ℝ)*delta 1 R ≤ P^2*r/1024
  scale : classFactor k t*n*((n^(t-2):ℕ):ℝ) ≤ r

theorem Regular.bounds (h : Regular t δ R) (hv : 1 ≤ v)
    (lower : classFactor k t * (n:ℝ)^(t-1) ≤ classes n k t v)
    (s : (k:ℝ)*rowFactor k*δ ≤ P^2*classFactor k t/1024) :
    Range t (classes n k t v) P (δ/(2*v)) R := by
  have := h.order
  have := h.pos
  have a := classFactor_pos h.block
  have c : δ/(2*v)*classes n k t v ≤ δ/2*(n:ℝ)^(t-1) := by
    have u : (classes n k t v:ℝ) ≤ v*(n:ℝ)^(t-1) := by
      exact_mod_cast Colour.class_bound n k v t
    have f := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ δ/(2*v))
    exact f.trans_eq (by field_simp)
  refine ⟨by exact lt_of_lt_of_le (by positivity) lower,?_,fun x => c.trans (h.root x),?_,?_⟩
  · exact le_trans (by rw [mul_right_comm]; exact
      mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α := ℝ) n)) h.lower
  · linarith only [mul_le_mul_of_nonneg_left h.point (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ (n:ℝ)^(t-1)),
      mul_le_mul_of_nonneg_left lower (sq_nonneg P)]
  · rw [Nat.cast_pow,mul_assoc,← pow_succ',show t-2+1=t-1 by have := h.strength;omega]
    exact lower

theorem Range.deg (h : Range t r P ρ R) (hk : 1 ≤ k) (hp : 0 < P) (p₁ : P ≤ 1) :
    delta 1 R ≤ r := by
  have l := mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le p₁ (n := 2))
    (Nat.cast_nonneg (α := ℝ) r)
  have m : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply (Nat.cast_le (α := ℝ)).mp
  linarith only [h.small,l,h.colours,
    mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α := ℝ) (delta 1 R))]

theorem Range.quota (h : Range t r (p^k) ρ R) (v : Lists R Y Z Q p τ)
    (u : Correction k (classFactor k t) (p^k) ρ β ξ) (e : (c:ℝ) ≤ β*n)
    (i : Fin r) : 2*c*k ≤ (Q i).card := by
  have f := (abs_le.mp (v.quota.col i)).1
  unfold target at f
  have : (2:ℝ)*c*k*r ≤ ((Q i).card:ℝ)*r := by
    linarith only [f,mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (k:ℝ)*r),
      mul_le_mul_of_nonneg_right u.quota (by positivity : 0 ≤ (n:ℝ)*r),
      mul_le_mul_of_nonneg_right h.total (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right v.slack (by positivity : 0 ≤ (R.card:ℝ)*k),
      (by positivity : 0 ≤ (R.card:ℝ)*k)]
  exact_mod_cast le_of_mul_le_mul_right this h.colours

end
end Designs.Resolvable.ArrayPlan
