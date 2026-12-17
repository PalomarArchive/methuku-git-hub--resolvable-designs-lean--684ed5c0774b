module

public import ResolvableDesigns.RequestLoad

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

theorem Sparse.schedule (g : Sparse S R K t H d γ) (e : Allowance v q κ ε δ τ γ)
    (a₀ : 0 < a) (p : (H:ℝ)*(2*d+1)*a ≤ τ/2) (z : 0 < loadCap κ a n)
    (l : κ*a*n/4 ≤ loadCap κ a n) (s : Split S S R (loadCap κ a n) d f)
    (w : Encode S R f hr J) (r₁ : r ≤ v*n^(t-1))
    (pack : IsPacking t G) (initial : (delta 1 G:ℝ) ≤ γ*(n:ℝ)^(t-1))
    (host : (delta 1 F:ℝ) ≤ γ*(n:ℝ)^(k-1)) :
    Bounds (active S R f) J K G F t κ a δ ∧
    ∀ y, ((atName J (active S R f) y).card:ℝ)*a ≤ ε := by
  have u := g.price e a₀ p z l s
  have c := w.price a₀ e.pos u
  have v₁ := mul_le_mul_of_nonneg_right e.init (by positivity : 0 ≤ (n:ℝ)^(t-1))
  refine ⟨⟨?_,?_,?_,?_,total_price a₀ u e r₁,pack,initial.trans v₁,
    host.trans (mul_le_mul_of_nonneg_right e.init (by positivity))⟩,
    fun y => (c y).trans e.cols⟩
  · intro i _
    rw [w.size]
    have kp : 0 ≤ κ := by
      have h := mul_pos (show (0:ℝ)<8 by norm_num) e.tiny
      exact (pos_of_mul_pos_right (h.trans_le e.load) e.pos.le).le
    exact (Nat.cast_le.mpr (s.short i)).trans (Nat.floor_le (by positivity))
  · intro y
    have h : 12*(q:ℝ)*(K y).card ≤ n := by
      linarith only [mul_le_mul_of_nonneg_left (g.locked y) (by positivity : 0 ≤ 12*(q:ℝ)),
        mul_le_mul_of_nonneg_right e.locks (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast h
  · intro y
    linarith only [mul_le_mul_of_nonneg_left (c y) (by positivity : 0 ≤ 12*(q:ℝ)),e.use]
  · intro x
    exact (Nat.cast_le.mpr (w.point x)).trans ((g.points x).trans v₁)

def Implements (S : Finset ι) (R : ι → Request n r) (K : Board n r) (ε : ℝ)
    (D : Family n k) :=
  ∃ W : Board n r, (∀ y, Disjoint (W y) (K y)) ∧
    (∀ y, ((W y).card:ℝ) ≤ ε*n) ∧
    ∀ e, Valid S R K e → Exact D (W ⊔ result S R e)

theorem Encode.implements (w : Encode S R f hr J) (ha : 0 < a)
    (b : Realises J K (active S R f) ⌊a*n⌋₊ D)
    (c : ∀ y, ((atName J (active S R f) y).card:ℝ)*a ≤ ε) :
    Implements S R K ε D := by
  obtain ⟨W,l⟩ := b.answers
  refine ⟨W,l.free,?_,w.play l⟩
  intro y
  apply (Nat.cast_le.mpr (l.cap y)).trans
  rw [Nat.cast_mul]
  have m := Nat.floor_le (by positivity : 0 ≤ a*n)
  linarith only [mul_le_mul_of_nonneg_left m
    (Nat.cast_nonneg (α := ℝ) (atName J (active S R f) y).card),
    mul_le_mul_of_nonneg_right (c y) (Nat.cast_nonneg (α := ℝ) n)]

end
end Designs.Resolvable.Requests
