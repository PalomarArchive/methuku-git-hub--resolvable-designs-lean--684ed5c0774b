module

public import ResolvableDesigns.PartnerClasses
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network Inputs
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r} {S : Source V Ω n r}
variable {m g w : ℕ} {p : Fin n → Fin m} {D : Frame (Fin n) (Fin r)} {E : Labels U n r}
  {α β δ ε η : ℝ}
variable [Fintype U]

def load (E : Labels U n r) (X : Board n r) (x : Fin n) (i : Fin r) : ℤ :=
  E.load (x,i) + mark X x i

theorem load_le (E : Labels U n r) (X : Board n r) (x i) :
    ((E.load (x,i)):ℤ) ≤ load E X x i :=
  le_add_of_nonneg_right (Select.bit X x i).1

structure Width (E : Labels U n r) (X : Board n r) (p : Fin n → Fin m)
    (q : Fin r → Fin l) (g : ℕ) (δ : ℝ) : Prop where
  rows : Classes g p
  cols : Classes g q
  row : ∀ x j, ((∑ i ∈ fibre q j, load E X x i : ℤ) : ℝ) ≤ δ*g
  col : ∀ y k, ((∑ x ∈ fibre p k, load E X x y : ℤ) : ℝ) ≤ δ*g

omit [Fintype U] in
theorem symbol_bound [Fintype V] {R : Scheme S}
    (e : S.density ≤ fun x y => 2*(D.fee x y + mark X x y)) (x i) :
    load R.labels X x i ≤ 526855 * (D.fee x i + mark X x i) := by
  have a := e x i
  rw [Source.positions] at a
  have b : (R.labels.load (x,i):ℤ) ≤ 263427*(S.atCell x i).card := by
    exact_mod_cast R.count (x,i)
  have := (Select.bit X x i).1
  have := D.nonneg x i
  unfold load
  dsimp only at b a
  omega

omit [Fintype U] in
theorem local_width [Fintype V] {R : Scheme S} {c : ℤ}
    (e : S.density ≤ fun x y => 2*(D.fee x y + mark X x y))
    (r : Classes g p) (s : Classes g q) (a : Listed D (mark X) p q c g)
    (z : 526855 * (c:ℝ) ≤ δ*g) : Width R.labels X p q g δ := by
  refine ⟨r,s,?_,?_⟩
  · intro x j
    apply le_trans _ z
    have l := sum_le_sum (s := fibre q j) fun i _ => symbol_bound (R := R) e x i
    rw [← mul_sum] at l
    exact_mod_cast l.trans (mul_le_mul_of_nonneg_left (a.row _ _) (by decide))
  · intro i k
    apply le_trans _ z
    have l := sum_le_sum (s := fibre p k) fun x _ => symbol_bound (R := R) e x i
    rw [← mul_sum] at l
    exact_mod_cast l.trans (mul_le_mul_of_nonneg_left (a.col _ _) (by decide))

omit [Fintype U] in
theorem combine_width {f : Fin n → ℤ} (s : Classes g p)
    (e : ∀ j, ((∑ x ∈ fibre p j, f x : ℤ):ℝ) ≤ δ*g) (d : 0 ≤ δ) :
    ((∑ x, f x : ℤ):ℝ) ≤ δ*n := by
  rw [← total_fibres p,Int.cast_sum]
  apply (sum_le_sum (s := univ) fun j _ => e j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have l : (m:ℝ)*g ≤ n := by exact_mod_cast s.count
  linarith only [mul_le_mul_of_nonneg_left l d]

end
end Designs.Resolvable.Layout
