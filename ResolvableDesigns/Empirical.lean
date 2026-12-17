module

public import ResolvableDesigns.PermutationEstimate
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {X Y : Type} {s : Finset X} {f : X → Y} {y : Y}

/-- Empirical law on a specified set of positions. -/
def freq (s : Finset X) (f : X → Y) (y : Y) : ℝ :=
  ((s.filter (fun x => f x = y)).card:ℝ)/s.card

theorem freq_nonneg (s : Finset X) (f : X → Y) (y : Y) : 0 ≤ freq s f y := by
  unfold freq
  positivity

theorem freq_pos {x : X} (hx : x ∈ s) : 0 < freq s f (f x) :=
  div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩))

variable [Fintype Y]

theorem freq_sum (hs : s.Nonempty) (f : X → Y) (g : Y → ℝ) :
    s.card * (∑ y, freq s f y * g y) = ∑ x ∈ s, g (f x) := by
  have p : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have e (y : Y) : s.card * (freq s f y * g y) = ∑ x ∈ s, if f x = y then g y else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc,freq,mul_div_cancel₀ _ p.ne']
  rw [mul_sum,sum_congr rfl (fun y _ => e y),sum_comm]
  simp

theorem freq_mass (hs : s.Nonempty) (f : X → Y) : ∑ y, freq s f y = 1 := by
  apply mul_left_cancel₀ (Nat.cast_pos.mpr (card_pos.mpr hs) : (0:ℝ) < s.card).ne'
  simpa only [mul_one,sum_const,nsmul_eq_mul] using freq_sum hs f (fun _ => 1)

theorem empirical_product [Nonempty Y] (hs : s.Nonempty) (f : X → Y) :
    exp (s.card * kl (freq s f)) =
      ∏ x ∈ s, (Fintype.card Y:ℝ)*freq s f (f x) := by
  have p : (0:ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have g (x : X) (hx : x ∈ s) : 0 < (Fintype.card Y:ℝ)*freq s f (f x) :=
    mul_pos p (freq_pos hx)
  apply log_injOn_pos (exp_pos _) (prod_pos g)
  rw [log_exp,log_prod (fun x hx => (g x hx).ne')]
  rw [sum_congr rfl (fun x hx => log_mul p.ne' (freq_pos (f := f) hx).ne'),
    sum_add_distrib,sum_const,nsmul_eq_mul,kl,mul_add,
    freq_sum hs f (fun y => log (freq s f y)),add_comm]

theorem count_laws (s : Finset X) (G : Finset (X → Y)) :
    (G.image (freq s)).card ≤ (s.card+1)^(Fintype.card Y) := by
  let T := Y → Fin (s.card+1)
  let num (f : X → Y) (y : Y) : Fin (s.card+1) :=
    ⟨(s.filter (fun x => f x = y)).card,Nat.lt_succ_of_le (card_filter_le _ _)⟩
  let a := fun (t : T) (y : Y) => ((t y).val:ℝ)/s.card
  have h : G.image (freq s) ⊆ univ.image a := by
    intro u hu
    obtain ⟨f,_,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨num f,mem_univ _,rfl⟩
  refine ((card_le_card h).trans card_image_le).trans_eq ?_
  simp [T]

end
end Designs.Resolvable.Entropy
