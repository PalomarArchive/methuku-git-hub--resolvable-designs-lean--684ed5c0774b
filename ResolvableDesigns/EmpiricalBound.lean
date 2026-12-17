module

public import ResolvableDesigns.EmpiricalWeight

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
  {Z : X → Type} [∀ x, Fintype (Z x)] {s : Finset X}
  {r : ∀ x, Z x → Y} {u : Y → ℝ}

/-- Simultaneous multinomial estimate on the full positions. Outside s
the choices of local bijections are unrestricted. -/
theorem empirical_bound [DecidableEq X] (hs : s.Nonempty) (bij : ∀ x ∈ s, Function.Bijective (r x)) :
    (∑ f : ∀ x, Z x, exp (s.card * kl (freq s (fun x => r x (f x))))) ≤
      ((s.card:ℝ)+1)^(Fintype.card Y) * (Fintype.card (∀ x, Z x):ℝ) := by
  let T := (univ : Finset (∀ x, Z x)).image (fun f x => r x (f x))
  let L := T.image (freq s)
  have e (f : ∀ x, Z x) :
      exp (s.card * kl (freq s (fun x => r x (f x)))) ≤ ∑ u ∈ L, weight s r u f := by
    rw [weight_eq hs r f]
    apply single_le_sum (f := fun u => weight s r u f) (a := freq s (fun x => r x (f x)))
    · intro u hu
      obtain ⟨w,_,rfl⟩ := mem_image.mp hu
      exact weight_nonneg (freq_nonneg _ _) _
    · exact mem_image.mpr ⟨_,mem_image.mpr ⟨f,mem_univ _,rfl⟩,rfl⟩
  have eq (u : Y → ℝ) (hu : u ∈ L) : ∑ f, weight s r u f = (Fintype.card (∀ x, Z x):ℝ) := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    exact weight_sum bij (freq_mass hs w)
  apply (sum_le_sum (s := univ) fun f _ => e f).trans
  rw [sum_comm,sum_congr rfl eq,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast count_laws s T

end
end Designs.Resolvable.Entropy
