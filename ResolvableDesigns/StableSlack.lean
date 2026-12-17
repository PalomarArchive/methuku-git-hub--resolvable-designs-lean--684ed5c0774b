module

public import ResolvableDesigns.SpareArrays
public import ResolvableDesigns.Provision

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Greedy Sampling Filter Patch
variable {n k t r v m u w : ℕ} {a p ρ β δ τ ξ : ℝ}
  {F R A : Family n k} {Y Z Q : Board n r} {x : Fin n} {i : Fin r} {T : Face n k}

theorem loss_fraction {d N m : ℝ} (hd : 0 < d) (s : d ≤ 1) (p : 0 < N)
    (u : m ≤ d^2*N/8192) : m ≤ d*N/8192 ∧ m < N := by
  have a := mul_le_mul_of_nonneg_right (show d^2 ≤ d by
    rw [sq];exact mul_le_of_le_one_right hd.le s) p.le
  have b := mul_le_mul_of_nonneg_right s p.le
  exact ⟨by linarith,by linarith⟩

theorem quota_slack {d N m : ℝ} (hd : 0 < d) (s : d ≤ 1) (p : 0 < N) (v : 0 ≤ m)
    (u : m ≤ d^2*N/8192) :
    (1+d/8192)*N ≤ (1+d/1024)*(N-m) := by
  have a := (loss_fraction hd s p u).1
  have b := mul_le_mul_of_nonneg_right s v
  linarith only [a,b,v]

theorem Lists.one (h : Lists R Y Z Q p τ) : p^k ≤ 1 :=
  pow_le_one₀ h.pos.le (by linarith [h.half])

theorem Lists.slack (h : Lists R Y Z Q p τ) : τ ≤ 1/4 := by linarith only [h.one,h.small]

theorem Lists.robust (h : Lists R Y Z Q p τ)
    (hp : 0 < R.card) (hk : 0 < k) (large : 8 ≤ p^k*r)
    (deg : (k:ℝ)*delta 1 R ≤ (p^k)^2*r/1024)
    (small : (k:ℝ)*u ≤ p^k*r/4)
    (lost : (m:ℝ) + 2*w*delta 1 R ≤ (p^k)^2*R.card/8192) :
    ∃ A, Robust Y Q R A (p^k) m u w := by
  obtain ⟨A,sub,size,col,pair⟩ := h.subset
  have pos := pow_pos h.pos k
  have z := h.one
  have v : (0:ℝ) < R.card := by positivity
  have e : (m:ℝ) ≤ (p^k)^2*R.card/8192 :=
    (le_add_of_nonneg_right (by positivity)).trans lost
  have l := (loss_fraction pos z v e).2
  have g := mul_le_mul_of_nonneg_right h.small (by positivity : 0 ≤ p^k*r)
  refine ⟨A,pos,z,large,hk,by exact_mod_cast l,sub,by simpa using deg,?_,?_,?_,?_,?_⟩
  · intro T _
    push_cast
    refine le_trans ?_ (h.list T)
    linarith only [small,mul_le_mul_of_nonneg_right h.slack (by positivity : 0 ≤ p^k*r)]
  · intro T t
    refine (size T t).trans ?_
    linarith only [g,mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) r),
      mul_nonneg h.close.le (mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) r))]
  · intro i
    have t := (abs_le.mp (h.quota.col i)).2
    unfold target at t
    linarith only [t,mul_le_mul_of_nonneg_right (quota_slack pos z v
      (Nat.cast_nonneg (α := ℝ) m) e) (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right h.small (by positivity : 0 ≤ (R.card:ℝ)*k)]
  · intro i
    push_cast
    refine le_trans ?_ (col i)
    linarith only [lost,mul_le_mul_of_nonneg_right h.small (by positivity : 0 ≤ p^k*R.card),
      (by positivity : 0 ≤ (w:ℝ)*delta 1 R), (by positivity : 0 < (p^k)^2*R.card)]
  · intro i j _
    push_cast
    refine le_trans ?_ (pair i j)
    linarith only [lost,mul_le_mul_of_nonneg_right h.slack (by positivity : 0 ≤ (p^k)^2*R.card),
      (by positivity : 0 < (p^k)^2*R.card)]

end
end Designs.Resolvable.ArrayPlan
