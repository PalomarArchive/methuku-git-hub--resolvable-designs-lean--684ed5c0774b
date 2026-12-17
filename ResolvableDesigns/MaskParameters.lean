module

public import ResolvableDesigns.MaskCutoff

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}
  {a t : ℝ} {w : X}
open Greedy
variable {B : Family n k} {η ε : ℝ}
  {β ρ : ℝ} {M : ℕ}
open Filter

theorem positive_error (h : Parameters q (loss k) C) : 0 < error q C :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) h.pos.le)

theorem choose_tilt (hq : 1 ≤ q) (hw : 0 < ω) (hr : 0 < ρ) :
    ∃ t : ℝ, 0 < t ∧ q * exp (-t) ≤ ω*ρ/16 := by
  let t := (q:ℝ)/(ω*ρ/16)
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have p : 0 < ω*ρ/16 := by positivity
  have v : t ≤ exp t := by linarith only [add_one_le_exp t]
  refine ⟨t,div_pos qp p,?_⟩
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm]
  exact (div_le_iff₀ p).mp v

theorem tune (hk : 2 ≤ k) (h : Parameters q (loss k) C) (hw : 0 < ω) :
    ∃ β : ℝ, 0 < β ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ β →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ t : ℝ, ∀ᶠ M : ℕ in atTop, Budget k q M C ω β ρ ε η t := by
  have p := h.large.pos
  have l := positive_error h
  let β := min (loss k/4) (ω/(16*error q C))
  have a : 4*β ≤ loss k := by linarith only [show β ≤ loss k/4 from min_le_left _ _]
  have b : 16*error q C*β ≤ ω := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 16*error q C)).mp (min_le_right _ _)
  refine ⟨β,by unfold β;positivity,?_⟩
  intro ρ pr _
  have qn := le_trans (by decide : 1 ≤ 2) h.large.two
  obtain ⟨t,pt,v⟩ := choose_tilt qn hw pr
  refine ⟨min ρ (ω*ρ/16/t),by positivity,?_⟩
  intro ε pe e
  have m := (le_div_iff₀ pt).mp ((le_min_iff.mp e).2)
  have pk : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have pq : 0 < (q:ℝ) := Nat.cast_pos.mpr qn
  have z : 0 < 8*k*q*factor k := by have := factor_pos k;positivity
  refine ⟨ε/(8*k*q*factor k),by positivity,?_⟩
  intro η _ y
  refine ⟨t,eventually_budget hk h hw pr pe pt.le (le_min_iff.mp e).1 a b
    (by linarith only [v,m]) ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ z).mp y

end
end Designs.Resolvable.Omissions
