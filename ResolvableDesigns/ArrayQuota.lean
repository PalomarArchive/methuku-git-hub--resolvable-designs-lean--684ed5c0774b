module

public import ResolvableDesigns.SpareLists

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
variable {A : Family n k}
variable {Q : Board n r}

theorem order_cut (t v : ℕ) (pos : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, 4*(classes n k t v:ℝ) ≤ exp (γ^2*n) := by
  filter_upwards [large_cut (4*(v:ℝ)) (t-1) (sq_pos_of_pos pos)] with n h
  have e : (classes n k t v:ℝ) ≤ v*(n:ℝ)^(t-1) := by exact_mod_cast Colour.class_bound n k v t
  linarith only [e,h]

theorem Regular.room_size (h : Regular t δ R) (hv : 1 ≤ v) (hn : 2*k ≤ n)
    (a : Admissible n k t v) (hp : 0 < p) (u : rowFactor k*δ ≤ p/2 * classFactor k t) :
    (delta 1 R:ℝ) ≤ p/2*classes n k t v := by
  refine h.point.trans ((mul_le_mul_of_nonneg_right u (by positivity)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (class_lower h.strength h.block hv hn a) (by positivity)

theorem Regular.small_error (h : Regular t δ R) (ht : 0 < τ) (p : 0 < γ) (l : 8*γ*v ≤ τ*δ) :
    2*γ*n*classes n k t v ≤ τ/2*target R := by
  have z : (classes n k t v:ℝ) ≤ v*(n:ℝ)^(t-1) := by exact_mod_cast Colour.class_bound n k v t
  have b : (R.card:ℝ) ≤ target R :=
    le_mul_of_one_le_right (by positivity) (by
      have t := h.strength.trans h.block
      exact_mod_cast (by omega : 1 ≤ k))
  linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*γ*n),
    mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (n:ℝ)^(t-1)*n),
    mul_le_mul_of_nonneg_left (h.lower.trans b) ht.le]

theorem quotas (t : ℕ) (hv : 1 ≤ v)
    (hd : 0 < δ) (a : Accurate k p σ τ) (u : rowFactor k*δ ≤ p/2*classFactor k t) :
    ∀ᶠ n : ℕ in atTop, Admissible n k t v → ∀ (R : Family n k), Regular t δ R →
      ∀ Z : Board n (classes n k t v), Margins R Z p σ → ∃ Q, Quota R Z Q τ := by
  let γ := min 1 (τ*δ/(8*v))
  have vt := a.close
  have tpos : 0 < γ := by unfold γ;positivity
  have l := (le_div_iff₀ (by positivity : 0 < (8:ℝ)*v)).mp
    (show γ ≤ _ from min_le_right _ _)
  filter_upwards [order_cut (k := k) t v tpos,eventually_ge_atTop (2*k)]
    with n cut hn adm R h Z z
  have b := h.room_size hv hn adm a.pos u
  have e : Room R Z := by
    constructor
    · intro x
      have := h.order
      exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (h.root x))
    · intro x
      apply le_trans (degree_le_delta R (⟨{x},card_singleton x⟩ : Face n 1))
      apply Nat.cast_le (α := ℝ) |>.mp
      linarith only [b,(abs_le.mp (z.row x)).1,
        mul_le_mul_of_nonneg_right a.slack_le (Nat.cast_nonneg (α := ℝ) (classes n k t v))]
  exact choose_quota e z a.pos a.slack.le vt (by linarith [a.small]) a.error tpos (min_le_left _ _)
    cut (h.small_error vt tpos (by linarith only [l]))

end
end Designs.Resolvable.ArrayPlan
