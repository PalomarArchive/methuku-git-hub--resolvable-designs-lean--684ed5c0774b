module

public import ResolvableDesigns.ExtraCells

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
variable (w : Realization J.pattern K univ C M)
include w

theorem Good.supply (p : J.Good L h) :
    Offers L (fun ω => ∑ i, ∑ x ∈ rest J.pattern M i, J.remainder x i ω) := by
  let E (i) : Fin (k-1) ≃ ↥(rest J.pattern M i) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (rest_size w i))).symm
  let v := fun j i => (E i j).val
  have t (j) : J.room (v j) := by
    intro i l ne y a b e
    have r : (v j i) ∈ rest J.pattern M l := e.symm ▸ (E l j).property
    exact ne (stock_unique w a b (E i j).property r)
  have g := Offers.sum (S := univ) (a := fun j ω => ∑ i, J.remainder (v j i) i ω)
    (fun j _ => p.more _ (t j))
  apply g.eq
  intro ω
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact (Fintype.sum_equiv (E i) _ (fun u => J.remainder u.val i ω)
    (fun _ => rfl)).trans (sum_attach _ (fun x => J.remainder x i ω))

theorem block_sum (ω : Ω) : (∑ i, block (M i) (J.paint i ω)) =
    J.main ω + ∑ i, ∑ x ∈ rest J.pattern M i, dot x (J.paint i ω) := by
  rw [main,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (add_sum_erase _ (fun x => dot x (J.paint i ω))
    (w.root i (mem_univ i))).symm

theorem Good.install (p : J.Good L h) (o : Offers L (fun ω => f ω - J.main ω)) :
    Offers L (fun ω => f ω + mark (J.stock M) - ∑ i, block (M i) (J.paint i ω)) := by
  apply (o.add (p.supply w)).eq
  intro ω
  rw [stock_eq w,block_sum w]
  simp only [remainder,sum_sub_distrib]
  abel

theorem Good.thin (p : J.Good L h) (ω : Ω) (z : J.main ω ≤ mark K)
    (d : Thin K t η) (l : η+(h:ℝ)*δ ≤ γ) (b : η+h*η*k ≤ γ)
    (e : (delta 1 C:ℝ) ≤ δ*(n:ℝ)^(t-1)) :
    Thin (K ⊔ J.stock M) t γ := by
  constructor
  · intro x
    rw [row_add (fun i => (stock_clear w i).symm),Nat.cast_add]
    apply (add_le_add (d.rows x) (Nat.cast_le.mpr (stock_row p w.inj w.image x))).trans
    rw [Nat.cast_mul]
    have a := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) h)
    linarith only [a,mul_le_mul_of_nonneg_right l (show 0 ≤ (n:ℝ)^(t-1) by positivity)]
  · intro i
    rw [Pi.sup_apply,sup_eq_union,card_union_of_disjoint (stock_clear w i).symm,Nat.cast_add]
    have a := (stock_col w i).trans (Nat.mul_le_mul_right _ (p.load ω z i))
    apply (add_le_add (d.cols i) (Nat.cast_le.mpr a)).trans
    rw [Nat.cast_mul,Nat.cast_mul]
    have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (d.cols i)
      (Nat.cast_nonneg (α := ℝ) h)) (Nat.cast_nonneg (α := ℝ) k)
    linarith only [c,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) n)]

end Script

end
end Designs.Resolvable.Select
