module

public import ResolvableDesigns.ArmChoices

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}
variable {f g : Ω → Sheet n r} {S : Finset I}
variable {h : ℕ}
open Centres
namespace Script
variable [Fintype I] {J : Script I Ω n r} {M : I → Face n k}
  {C : Family n k} {γ δ η : ℝ}

def pattern (J : Script I Ω n r) : Pattern I n r := ⟨J.root,J.pal⟩

theorem main_le (t : Offers L (fun ω => f ω - J.main ω)) (ω : Ω) :
    J.main ω ≤ f ω := by
  obtain ⟨T,inst,R,l,p⟩ := t
  obtain ⟨e,q⟩ := p ω
  dsimp only at q
  apply sub_nonneg.mp
  rw [← q]
  simp only [← mark_reply]
  exact count_nonneg univ _

theorem root_sum (J : Script I Ω n r) (ω : Ω) (x) :
    ∑ y, J.main ω x y = (due J.pattern univ x:ℤ) := by
  simp only [main,Finset.sum_apply]
  rw [sum_comm]
  have f (i) : ∑ y, dot (J.root i) (J.paint i ω) x y =
      if J.root i = x then (1:ℤ) else 0 := by
    by_cases e : J.root i = x <;> simp [dot,e]
  rw [sum_congr rfl (fun i _ => f i),← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem col_sum (J : Script I Ω n r) (ω : Ω) (y) :
    ∑ x, J.main ω x y = ∑ i, if J.paint i ω = y then (1:ℤ) else 0 := by
  simp only [main,Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : J.paint i ω = y <;> simp [dot,e]

theorem Good.load (q : J.Good L h) (ω : Ω) (z : J.main ω ≤ mark K) (y) :
    (atCol J.pattern univ y).card ≤ h * (K y).card := by
  have a := sum_le_sum (s := univ) (fun x _ => z x y)
  rw [col_sum,mark_col] at a
  have b := (q.demand y ω).trans (mul_le_mul_of_nonneg_left a (by positivity))
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at b
  unfold atCol pattern
  exact_mod_cast b

theorem Good.light (q : J.Good L h) (ω : Ω) (z : J.main ω ≤ mark K)
    (d : Thin K t η) (l : η ≤ δ) (p : (h:ℝ)*η ≤ δ) :
    Light J.pattern K univ t h δ := by
  refine ⟨?_,fun i _ => q.size i,?_,fun y => (d.cols y).trans
    (mul_le_mul_of_nonneg_right l (by positivity))⟩
  · intro x
    have a := sum_le_sum (s := univ) (fun y _ => z x y)
    rw [root_sum,mark_row] at a
    exact (Nat.cast_le.mpr (Int.ofNat_le.mp a)).trans
      ((d.rows x).trans (mul_le_mul_of_nonneg_right l (by positivity)))
  · intro y
    apply (Nat.cast_le.mpr (q.load ω z y)).trans
    rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left (d.cols y) (Nat.cast_nonneg (α := ℝ) h)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right p (by positivity)

end Script

end
end Designs.Resolvable.Select
