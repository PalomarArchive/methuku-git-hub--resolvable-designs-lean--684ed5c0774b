module

public import ResolvableDesigns.LocalWidths

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network Inputs
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r} {S : Source V Ω n r}
variable {m g : ℕ} {p : Fin n → Fin m} {D : Frame (Fin n) (Fin r)} {E : Labels U n r}
  {α β δ ε η : ℝ}
variable [Fintype U]

theorem fibre_count {A B : Type} (f : U → A × B)
    (x : A) (T : Finset B) :
    ∑ y ∈ T, (fibre f (x,y)).card =
      (univ.filter fun i => (f i).1 = x ∧ (f i).2 ∈ T).card := by
  rw [card_filter]
  simp only [fibre,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases c : (f i).1 = x
  · simp [Prod.ext_iff,c]
  · simp [Prod.ext_iff,c]

namespace Labels

def line (E : Labels U n r) (x : Fin n) := fibre E.x x
def column (E : Labels U n r) (i : Fin r) := fibre E.y i
def region (E : Labels U n r) (q : Fin r → Fin l) (x : Fin n) (j : Fin l) :=
  univ.filter fun u => E.x u = x ∧ q (E.y u) = j

theorem region_eq (E : Labels U n r) (q : Fin r → Fin l) (x j) :
    (E.region q x j).card = ∑ i ∈ fibre q j, E.load (x,i) := by
  unfold load
  rw [fibre_count]
  simp [region,Labels.x,y]
  congr 2

theorem line_eq (E : Labels U n r) (x) :
    (E.line x).card = ∑ i, E.load (x,i) := by
  unfold load
  rw [fibre_count]
  simp [line,fibre,Labels.x]
  congr 2

theorem column_eq (E : Labels U n r) (i) :
    (E.column i).card = ∑ x, E.load (x,i) := by
  have z (x) : fibre E.cell (x,i) = fibre (fun u => (E.y u,E.x u)) (i,x) := by
    ext; simp [Labels.x,y,Prod.ext_iff,and_comm]
  simp only [load,z]
  rw [fibre_count]
  simp [column,fibre]
  congr 2

end Labels

namespace Width

variable (w : Width E X p q g δ)
include w

theorem region (x j) : ((E.region q x j).card:ℝ) ≤ δ*g := by
  apply le_trans _ (w.row x j)
  rw [Labels.region_eq]
  exact_mod_cast (sum_le_sum (s := fibre q j) fun i _ => load_le E X x i)

theorem marked (x j) : ((univ.filter (fun i => q i = j ∧ x ∈ X i)).card:ℝ) ≤ δ*g := by
  apply le_trans _ (w.row x j)
  have e : (fibre q j).filter (fun i => x ∈ X i) =
      univ.filter (fun i => q i = j ∧ x ∈ X i) := by ext;simp
  have a := sum_le_sum (s := fibre q j) (fun i _ =>
    show mark X x i ≤ load E X x i from le_add_of_nonneg_left (by positivity))
  simp only [mark,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one] at a
  exact_mod_cast a

theorem horizontal (d : 0 ≤ δ) (x) :
    ((E.line x).card:ℝ) + Resolvable.row X x ≤ δ*r := by
  apply le_trans _ (combine_width (f := load E X x) w.cols (w.row x) d)
  rw [Labels.line_eq]
  simp only [load,sum_add_distrib,mark_row,← Nat.cast_sum]
  norm_cast

theorem vertical (d : 0 ≤ δ) (i) :
    ((E.column i).card:ℝ) + (X i).card ≤ δ*n := by
  apply le_trans _ (combine_width (f := fun x => load E X x i) w.rows (w.col i) d)
  rw [Labels.column_eq]
  simp only [load,sum_add_distrib,mark_col,← Nat.cast_sum]
  norm_cast

end Width

end
end Designs.Resolvable.Layout
