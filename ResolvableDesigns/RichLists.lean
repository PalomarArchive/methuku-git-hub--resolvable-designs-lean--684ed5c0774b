module

public import ResolvableDesigns.ArrayQuota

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
variable {Q : Board n r}

/-- Data about the reserve and its lists used in the correction stage.
Here p is the density of an individual colour class of the spare board,
so the nominal fraction of colours available to a block is p^k. -/
structure Lists (R : Family n k) (Y Z Q : Board n r) (p τ : ℝ) : Prop where
  pos : 0 < p
  half : 2*p < 1
  close : 0 < τ
  small : τ ≤ p^k/8192
  dis : ∀ i, Disjoint (Y i) (Z i)
  rows : ∀ x, (row (Y ⊔ Z) x:ℝ) ≤ 4*p*r
  cols : ∀ i, (((Y ⊔ Z) i).card:ℝ) ≤ 4*p*n
  quota : Quota R Z Q τ
  list : ∀ T : Face n k, (1-τ)*p^k*r ≤ (palette Y T).card
  link : ∀ x i, (1-τ)*p^k*degree R {x} ≤ (Patch.link R Y x i).card
  subset : ∃ A ⊆ R, (∀ T ∈ A, ((palette Y T).card:ℝ) ≤ (1+τ)*p^k*r) ∧
    (∀ i, (1-τ)*p^k*R.card ≤ (Patch.incident A Y i).card) ∧
    ∀ i j, (1-τ)*(p^k)^2*R.card ≤ (Patch.common A Y i j).card

theorem Schema.lists (h : Schema k R p σ τ H X I)
    (tiny : τ ≤ p^k/8192) (z : Quota R (lift H X I false) Q τ) :
    Lists R (lift H X I true) (lift H X I false) Q p τ := by
  refine ⟨h.tol.pos,h.tol.half,h.tol.close,tiny,apart _ _ _,?_,?_,z,h.list_lower,h.link,
    regularPart X R,sdiff_subset,fun _ u => h.list_upper (regular_distinct u),h.col,h.pair⟩
  · intro x
    rw [row_add (apart H X I),Nat.cast_add]
    change ((across (lift H X I true) x).card:ℝ) + ((across (lift H X I false) x).card:ℝ) ≤ _
    linarith only [(abs_le.mp (h.rows true x)).2,(abs_le.mp (h.rows false x)).2,
      mul_le_mul_of_nonneg_right h.tol.slack_le (Nat.cast_nonneg (α := ℝ) r),
      mul_nonneg h.tol.pos.le (Nat.cast_nonneg (α := ℝ) r)]
  · intro i
    rw [Pi.sup_apply,sup_eq_union,card_union_of_disjoint (apart H X I i),Nat.cast_add]
    linarith only [(abs_le.mp (h.cols true i)).2,(abs_le.mp (h.cols false i)).2,
      mul_le_mul_of_nonneg_right h.tol.slack_le (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg h.tol.pos.le (Nat.cast_nonneg (α := ℝ) n)]

def Sized (X : Fin n → Fin g) :=
  ∀ i : Fin g, n ≤ 2*g*(pre X {i}).card ∧ g*(pre X {i}).card ≤ 2*n

theorem sized (hg : 0 < g) (h : Even X (1/(2*(g:ℝ)))) : Sized X := by
  intro i
  have v := h {i}
  rw [ratio,card_singleton,Nat.cast_one] at v
  have gp : (0:ℝ) < g := by positivity
  have a := mul_le_mul_of_nonneg_left (abs_le.mp v).1 gp.le
  have b := mul_le_mul_of_nonneg_left (abs_le.mp v).2 gp.le
  field_simp at a b
  have u : (n:ℝ) ≤ 2*g*(pre X {i}).card := by linarith
  have w : (g:ℝ)*(pre X {i}).card ≤ 2*n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by exact_mod_cast u,by exact_mod_cast w⟩

end
end Designs.Resolvable.ArrayPlan
