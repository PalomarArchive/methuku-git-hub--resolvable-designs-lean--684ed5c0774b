module

public import ResolvableDesigns.BatchPrice

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange
variable {ι : Type} {n k t m q r w L b c : ℕ} {a p η κ C ε : ℝ}
  {S A : Finset ι} {i j : ι} {x : Fin n} {y : Fin r} {V : Finset (Fin n)}
  {D G F : Family n k} {h : Journal ι n k} {K : Board n r} {e : Entry n k}
variable {J : ι → Task n r q}
open Filter
variable {δ : ℝ}

structure Bounds (A : Finset ι) (J : ι → Task n r q) (K : Board n r)
    (G F : Family n k) (t : ℕ) (κ a δ : ℝ) : Prop where
  pairs : ∀ i ∈ A, ((J i).l:ℝ) ≤ κ*⌊a*n⌋₊
  locks : ∀ y, 12*q*(K y).card ≤ n
  names : ∀ y, 12*(q:ℝ)*(atName J A y).card*a ≤ 1
  per : ∀ x, ((atPoint J A x).card:ℝ) ≤ δ*(n:ℝ)^(t-1)
  total : a*A.card ≤ δ*(n:ℝ)^(t-1)
  pack : IsPacking t G
  start : (delta 1 G:ℝ) ≤ δ*(n:ℝ)^(t-1)
  host : (delta 1 F:ℝ) ≤ δ*(n:ℝ)^(k-1)

def visits (t n : ℕ) (δ : ℝ) := ⌊δ*(n:ℝ)^(t-1)⌋₊

theorem enough (ht : 2 ≤ t) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, δ/2*(n:ℝ)^(t-1) ≤ visits t n δ ∧ 0 < visits t n δ := by
  filter_upwards [eventually_ge_atTop 1,Omissions.eventually_constant 2 hδ] with n hn e
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := e.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ p (by omega : t-1 ≠ 0)) hδ.le)
  have b : δ/2*(n:ℝ)^(t-1) ≤ visits t n δ := by
    unfold visits
    linarith only [h,Nat.lt_floor_add_one (δ*(n:ℝ)^(t-1))]
  exact ⟨b,Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) b)⟩

theorem slots_scale (ha : 0 < a) (hδ : 0 < δ) (t n : ℕ) :
    a*visits t n (δ/a) ≤ δ*(n:ℝ)^(t-1) := by
  have e := mul_le_mul_of_nonneg_left (Nat.floor_le
    (show 0 ≤ δ/a*(n:ℝ)^(t-1) by positivity)) ha.le
  rw [← mul_assoc,mul_div_cancel₀ _ ha.ne'] at e
  exact e

theorem Bounds.to_capacity (h : Bounds A J K G F t κ a δ) (hκ : 12*κ ≤ 1)
    (ha : 0 < a) (sa : 8*a ≤ 1)
    (v : δ/2*(n:ℝ)^(t-1) ≤ visits t n δ) (pos : 0 < visits t n δ) :
    Capacity A J K ⌊a*n⌋₊ (12*visits t n δ) (visits t n (δ/a)) (visits t n δ) := by
  have m := Nat.floor_le (show 0 ≤ a*n by positivity)
  have mn : (⌊a*n⌋₊:ℝ) ≤ n :=
    m.trans (by linarith only [mul_le_mul_of_nonneg_right sa (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n])
  refine ⟨by positivity,?_,?_,?_,fun x => Nat.le_floor (h.per x),Nat.le_floor ?_⟩
  · intro i g
    have e : (12:ℝ)*(J i).l ≤ n := by
      linarith only [h.pairs i g,mn,mul_le_mul_of_nonneg_right hκ
        (Nat.cast_nonneg (α := ℝ) ⌊a*n⌋₊)]
    exact_mod_cast e
  · intro y
    have z : (12:ℝ)*q*(atName J A y).card*⌊a*n⌋₊ ≤ n := by
      linarith only [mul_le_mul_of_nonneg_right (h.names y) (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (12:ℝ)*q*(atName J A y).card)]
    have e : 12*q*(atName J A y).card*⌊a*n⌋₊ ≤ n := by exact_mod_cast z
    linarith only [e,h.locks y]
  · have u : (6:ℝ)*A.card*⌊a*n⌋₊ ≤ n*(12*visits t n δ) := by
      linarith only [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) A.card),
        mul_le_mul_of_nonneg_right h.total (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast u
  · rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
    exact h.total

end
end Designs.Resolvable.Batches
