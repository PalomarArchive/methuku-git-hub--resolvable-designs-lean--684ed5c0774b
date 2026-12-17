module

public import ResolvableDesigns.RequestScale

@[expose] public section
namespace Designs.Resolvable.Requests
open Finset
open scoped Classical
noncomputable section

open Batches Greedy Exchange
variable {ι : Type} {n k t q m r h H d : ℕ} {x : Fin n} {y : Fin r}
  {s S : Finset ι} {u v : ι} {K : Board n r} {F G D : Family n k}
  {a κ δ ε γ : ℝ}
variable {R : ι → Request n r} {c : Key r} {b : Bin r} {f : ι → ℕ} {j : ℕ}
variable {hr : q ≤ r} {J : Bin r → Task n r q}
open ArrayPlan Filter Real
open scoped Topology
variable {τ : ℝ} {v : ℕ}

theorem Sparse.price (g : Sparse S R K t H d γ) (e : Allowance v q κ ε δ τ γ)
    (a₀ : 0 < a) (p : (H:ℝ)*(2*d+1)*a ≤ τ/2) (z : 0 < h)
    (l : κ*a*n/4 ≤ h) (b : Split S S R h d f) (y : Fin r) :
    ((primary S R f y).card:ℝ)*a ≤ τ := by
  have c : ((primary S R f y).card:ℝ)*h ≤
      H*(2*d+1:ℝ)*h + (colour S R y).card := by
    have w := Nat.mul_le_mul_right h (Nat.mul_le_mul_right (2*d+1) (g.partners y))
    exact_mod_cast (b.primary_load y).trans (Nat.add_le_add_right w _)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < h by positivity)
  linarith only [mul_le_mul_of_nonneg_right c a₀.le,
    mul_le_mul_of_nonneg_right (g.colours y) a₀.le,
    mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α := ℝ) h),
    mul_le_mul_of_nonneg_left l e.pos.le,
    mul_le_mul_of_nonneg_right e.load (by positivity : 0 ≤ a*n)]

theorem union_price {α β : Type} [DecidableEq α] {U : Finset α} {L : Finset β} {B : β → Finset α}
    (sub : U ⊆ L.biUnion B) (ha : 0 < a) (p : ∀ y, ((B y).card:ℝ)*a ≤ τ) :
    (U.card:ℝ)*a ≤ L.card*τ := by
  have e := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)) ha.le
  rw [Nat.cast_sum,sum_mul] at e
  exact e.trans ((sum_le_sum fun i _ => p i).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem Encode.price (g : Encode S R f hr J) (ha : 0 < a) (hp : 0 < τ)
    (cost : ∀ y, ((primary S R f y).card:ℝ)*a ≤ τ) (y : Fin r) :
    ((atName J (active S R f) y).card:ℝ)*a ≤ (q+1:ℝ)*τ := by
  have p : ((origins hr y).card:ℝ) ≤ q+1 := by exact_mod_cast origins_size hr y
  exact (union_price (g.name_load y) ha cost).trans (mul_le_mul_of_nonneg_right p hp.le)

theorem total_price (ha : 0 < a) (cost : ∀ y, ((primary S R f y).card:ℝ)*a ≤ τ)
    (e : Allowance v q κ ε δ τ γ) (l : r ≤ v*n^(t-1)) :
    a*(active S R f).card ≤ δ*(n:ℝ)^(t-1) := by
  have z := union_price (U := active S R f) (B := primary S R f) (L := univ) active_load ha cost
  rw [card_univ,Fintype.card_fin] at z
  have c : (r:ℝ) ≤ v*(n:ℝ)^(t-1) := by exact_mod_cast l
  linarith only [z,mul_le_mul_of_nonneg_right c e.pos.le,mul_le_mul_of_nonneg_right
    e.cost (by positivity : 0 ≤ (n:ℝ)^(t-1))]

end
end Designs.Resolvable.Requests
