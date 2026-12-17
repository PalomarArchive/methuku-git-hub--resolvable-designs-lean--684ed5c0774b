module

public import ResolvableDesigns.PatternAccuracy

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

structure Schema (k : ℕ) (R : Family n k) (p σ τ : ℝ)
    (H : Fin g → Option Bool) (X : Fin n → Fin g) (I : Fin r → Fin g) : Prop where
  pos : 0 < g
  tol : Accurate k p σ τ
  pat : Pattern k p σ H
  points : Balanced X R σ
  colours : Even I σ

variable (h : Schema k R p σ τ H X I)
namespace Schema
include h

theorem rows (s : Bool) (x : Fin n) :
    |((across (lift H X I s) x).card:ℝ)-r*p| ≤ 2*σ*r := by
  rw [across_lift]
  exact h.colours.estimate (h.pat.single h.pos (by have := h.tol.block;omega) _ _)

theorem cols (s : Bool) (i : Fin r) :
    |((lift H X I s i).card:ℝ)-n*p| ≤ 2*σ*n :=
  h.points.even.estimate (h.pat.single h.pos (by have := h.tol.block;omega) _ _)

theorem margins : Margins R (lift H X I false) p σ := by
  refine ⟨h.rows false,?_⟩
  intro i
  let U := marks H false (I i)
  have v := h.points.sum U
  rw [Nat.cast_mul] at v
  have z := h.pat.single h.pos (by have := h.tol.block;omega) false (I i)
  have l : (R.card:ℝ) ≤ target R := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (by exact_mod_cast (by have := h.tol.block;omega : 1 ≤ k))
  have g := mul_le_mul_of_nonneg_left l h.tol.slack.le
  have u : 0 ≤ target R := by unfold target;positivity
  change |(weight R (pre X U):ℝ)-target R*ratio U| ≤ _ at v
  change |ratio U-p| ≤ _ at z
  change |(weight R (pre X U):ℝ)-target R*p| ≤ _
  have a := mul_le_mul_of_nonneg_left (abs_le.mp z).1 u
  have b := mul_le_mul_of_nonneg_left (abs_le.mp z).2 u
  exact abs_le.mpr ⟨by linarith only [g,a,(abs_le.mp v).1],
    by linarith only [g,b,(abs_le.mp v).2]⟩

theorem list_estimate (T : Face n k) :
    |((palette (lift H X I true) T).card:ℝ)-r*p^(T.val.image X).card| ≤ 2*σ*r := by
  rw [palette_lift]
  exact h.colours.estimate (h.pat.fraction h.pos _ (card_image_le.trans_eq T.property))

theorem list_lower (T : Face n k) :
    (1-τ)*p^k*r ≤ ((palette (lift H X I true) T).card:ℝ) := by
  have v := pow_le_pow_of_le_one h.tol.pos.le h.tol.p_one
    (show (T.val.image X).card ≤ k from card_image_le.trans_eq T.property)
  linarith only [(abs_le.mp (h.list_estimate T)).1,
    mul_le_mul_of_nonneg_right h.tol.loose (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) r)]

theorem list_upper (t : distinct X T) :
    ((palette (lift H X I true) T).card:ℝ) ≤ (1+τ)*p^k*r := by
  have v := (abs_le.mp (h.list_estimate T)).2
  rw [card_image_of_injOn t,T.property] at v
  linarith only [v,mul_le_mul_of_nonneg_right h.tol.loose (Nat.cast_nonneg (α := ℝ) r)]

theorem room (a : Regular t δ R) (b : (delta 1 R:ℝ) ≤ p/2*r) :
    Room R (lift H X I false) := by
  constructor
  · intro x
    have := a.pos
    have := a.order
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (a.root x))
  · intro x
    apply le_trans (degree_le_delta R (⟨{x},card_singleton x⟩ : Face n 1))
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [b,(abs_le.mp (h.rows false x)).1,
      mul_le_mul_of_nonneg_right h.tol.slack_le (Nat.cast_nonneg (α := ℝ) r)]

end Schema

end
end Designs.Resolvable.ArrayPlan
