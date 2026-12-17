module

public import ResolvableDesigns.Application
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type}

/-- A finite random experiment. Distinct histories can have the same value. -/
structure Draw (β : Type) where
  Ω : Type
  [finite : Fintype Ω]
  value : Ω → β
  w : Ω → ℝ
  pos : ∀ i, 0 < w i
  mass : ∑ i, w i = 1

attribute [instance] Draw.finite

def Draw.pure (b : β) : Draw β where
  Ω := Unit
  value _ := b
  w _ := 1
  pos _ := zero_lt_one
  mass := by simp

def Draw.prob (d : Draw β) (P : β → Prop) [DecidablePred P] :=
  ∑ i with P (d.value i), d.w i

/-- Choose the next move uniformly, then run the remaining experiment. -/
def branch (s : Finset α) (ne : s.Nonempty) (d : s → Draw β) (f : α → β → γ) :
    Draw γ where
  Ω := Σ a : s, (d a).Ω
  value i := f i.1.val ((d i.1).value i.2)
  w i := (s.card : ℝ)⁻¹ * (d i.1).w i.2
  pos i := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ne))) ((d i.1).pos _)
  mass := by
    have sn : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ne)).ne'
    rw [Fintype.sum_sigma]
    simp only [← mul_sum,Draw.mass,sum_const,card_univ,Fintype.card_coe,
      nsmul_eq_mul,mul_one,mul_inv_cancel₀ sn]

theorem prob_branch (s : Finset α) (ne : s.Nonempty) (d : s → Draw β) (f : α → β → γ)
    (P : γ → Prop) [DecidablePred P] :
    (branch s ne d f).prob P =
      (s.card : ℝ)⁻¹ * ∑ a : s, (d a).prob (fun b => P (f a.val b)) := by
  rw [Draw.prob,sum_filter]
  change (∑ i : (Σ a : s, (d a).Ω), if P (f i.1.val ((d i.1).value i.2))
    then (s.card : ℝ)⁻¹ * (d i.1).w i.2 else 0) = _
  simp only [Draw.prob,sum_filter,Fintype.sum_sigma,mul_sum,mul_ite,mul_zero]

theorem Draw.prob_le (d : Draw β) (P Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x → Q x) : d.prob P ≤ d.prob Q :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hi => mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp hi).2⟩)
    (fun i _ _ => (d.pos i).le)

end
end Designs.Resolvable.Greedy
