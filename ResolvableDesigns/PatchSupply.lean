module

public import ResolvableDesigns.PatchAdvance

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}

def both (R : Family n k) (x y : Fin n) :=
  R.filter fun T => x ∈ T.val ∧ y ∈ T.val

/-- Here b and c are the two caps, u and v account for the remaining
requests at a row or column, a and s bound the numbers at their caps,
and l is the number of surviving choices required at each step. -/
structure Supply (H Y : Board n r) (R E : Family n k) (b c u v a s d l : ℕ) : Prop where
  dis : Disjoint R E
  away : ∀ i, Disjoint (H i) (Y i)
  row : ∀ x, b + ((demands H E).filter (atRow x)).card ≤ u
  col : ∀ i, c + ((demands H E).filter (atCol i)).card ≤ v
  bp : 0 < b
  cp : 0 < c
  lp : 0 < l
  row_total : (demands H E).card*k ≤ a*b
  col_total : (demands H E).card ≤ s*c
  pair : ∀ x y, x ≠ y → (both R x y).card ≤ d
  holes : ∀ i, ∀ x ∈ H i, l + (u + (v*k+a)*d) ≤ (link R Y x i).card
  lists : ∀ T ∈ E, l + (s + k*u) ≤ (palette Y T).card

theorem Supply.used_rows (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) (x : Fin n) : uses G x ≤ u :=
  (Nat.le_add_right _ _).trans ((h.rows x).trans (p.row x))

theorem Supply.used_cols (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) (i : Fin r) : per G i ≤ v :=
  (Nat.le_add_right _ _).trans ((h.cols i).trans (p.col i))

theorem Supply.full_rows_le (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) : (fullRows b G).card ≤ a :=
  le_of_mul_le_mul_right ((full_rows G b).trans ((Nat.mul_le_mul_right _
    ((Nat.le_add_right _ _).trans h.size)).trans p.row_total)) p.bp

theorem Supply.full_cols_le (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) : (fullCols c G).card ≤ s :=
  le_of_mul_le_mul_right ((full_cols G c).trans
    (((Nat.le_add_right _ _).trans h.size).trans p.col_total)) p.cp

end
end Designs.Resolvable.Patch
