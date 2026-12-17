module

public import ResolvableDesigns.IncidenceSample
public import ResolvableDesigns.IndependentExchanges

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Exchange
variable {n k m : ℕ} {p b u a γ η : ℝ} {A V : Finset (Fin n)}
    {B : Family n k} {x y : Fin n} {X : Fin n → Bool}
    {hp : 0 < p} {lt : p < 1}

def coin (hp : 0 < p) (lt : p < 1) : Draw Bool where
  Ω := Bool
  value i := i
  w i := if i then p else 1-p
  pos := by intro i;split;exact hp;exact sub_pos.mpr lt
  mass := by simp

def flips (n : ℕ) (hp : 0 < p) (lt : p < 1) (_ : Fin n) := coin hp lt

def pass (_ : Fin n) (b : Bool) := b = true

instance passDec (i : Fin n) : DecidablePred (pass i) := fun b => decEq b true

theorem pass_rate (hp : 0 < p) (lt : p < 1) (i : Fin n) :
    (flips n hp lt i).prob (pass i) = p := by
  rw [Draw.prob,sum_filter]
  change (∑ b : Bool, if b = true then (if b then p else 1-p) else 0) = _
  simp

def pool (A : Finset (Fin n)) (X : Fin n → Bool) :=
  A.filter (fun i => X i = true)

def liftDraw {α β : Type} (d : Draw α) (f : α → β) : Draw β where
  Ω := d.Ω
  value i := f (d.value i)
  w := d.w
  pos := d.pos
  mass := d.mass

def poolDraw (A : Finset (Fin n)) (hp : 0 < p) (lt : p < 1) :=
  liftDraw (product (flips n hp lt)) (pool A)

attribute [-instance] Nat.decidableForallFin in
theorem pool_spread (A : Finset (Fin n)) (hp : 0 < p) (lt : p < 1) :
    (poolDraw A hp lt).Spread p := by
  intro S
  have e := product_test (flips n hp lt) S (@pass n)
  simp_rw [pass_rate,prod_const] at e
  apply le_trans _ e.le
  change (product (flips n hp lt)).prob (fun X => S ⊆ pool A X) ≤ _
  unfold Draw.prob
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => ((product (flips n hp lt)).pos i).le)
  intro i h
  exact mem_filter.mpr ⟨mem_univ _,fun j z => (mem_filter.mp ((mem_filter.mp h).2 z)).2⟩

theorem pool_count (A : Finset (Fin n)) (X : Fin n → Bool) :
    pool A X = hits A (fun y => {y}) pass X := by
  ext i
  simp [pool,hits,pass]

theorem pool_mean (A : Finset (Fin n)) (hp : 0 < p) (lt : p < 1) :
    mean (product (flips n hp lt)) (fun X => ((pool A X).card : ℝ)) = A.card*p := by
  simp_rw [pool_count]
  conv_rhs => rw [← pow_one p]
  exact count_uniform (A := A) (S := fun y => {y})
    (k := 1) (by simp) (P := pass) (pass_rate hp lt)

theorem pool_change (A : Finset (Fin n)) :
    Change (fun X => ((pool A X).card : ℝ)) 1 := by
  simp_rw [pool_count]
  refine count_change (A := A) (S := fun y => {y}) (P := pass) ?_
  intro i
  have h : A.filter (fun z => i ∈ ({z} : Finset (Fin n))) ⊆ {i} := by
    intro j v
    simpa [eq_comm] using (mem_filter.mp v).2
  simpa using Nat.cast_le (α := ℝ) |>.mpr (card_le_card h)

end
end Designs.Resolvable.Sampling
