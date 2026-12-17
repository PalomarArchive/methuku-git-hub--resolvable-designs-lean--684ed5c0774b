module

public import ResolvableDesigns.ScheduleBudget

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
variable {δ ρ : ℝ}

def load (q : ℕ) := 2+12*(q:ℝ)

theorem load_pos (q : ℕ) : 0 < load q := by unfold load;positivity

structure Allowance (k q : ℕ) (η C ε δ : ℝ) : Prop where
  pos : 0 < δ
  host : δ+2*(load q*δ)*2^k ≤ auxiliaryTolerance k η
  point : load q*δ ≤ ε
  prob : price k C*δ ≤ ε

theorem allowance (k q : ℕ) (he : 0 < η) (hc : 0 < C) (hp : 0 < ε) :
    ∃ δ, Allowance k q η C ε δ := by
  let d := 1+2*load q*2^k
  have pd : 0 < d := by have := load_pos q; unfold d; positivity
  have a : 0 < auxiliaryTolerance k η := by unfold auxiliaryTolerance;positivity
  have u := price_pos k hc
  let δ := min (auxiliaryTolerance k η/d) (min (ε/load q) (ε/price k C))
  have b := load_pos q
  have h : δ ≤ auxiliaryTolerance k η/d := min_le_left _ _
  have g : δ ≤ min (ε/load q) (ε/price k C) := min_le_right _ _
  refine ⟨δ,by unfold δ;positivity,?_,?_,?_⟩
  · have l := (le_div_iff₀ pd).mp h
    unfold d at l
    linarith only [l]
  · rw [mul_comm]
    exact (le_div_iff₀ b).mp (g.trans (min_le_left _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ u).mp (g.trans (min_le_right _ _))

theorem Bounds.fits (h : Bounds A J K G F t κ a δ) (less : κ ≤ ρ)
    (hκ : 12*κ ≤ 1) (ha : 0 < a) (sa : 8*a ≤ 1)
    (v : δ/2*(n:ℝ)^(t-1) ≤ visits t n δ) (pos : 0 < visits t n δ)
    (good : Allowance k q η C ε δ) :
    Fits A J K G F t ⌊a*n⌋₊ (12*visits t n δ) (visits t n (δ/a)) (visits t n δ) ρ η := by
  refine ⟨h.to_capacity hκ ha sa v pos,
    fun i z => (h.pairs i z).trans (mul_le_mul_of_nonneg_right less (by positivity)),
    h.pack,δ,load q*δ,h.host,?_,good.host⟩
  have := good.pos
  have m : (visits t n δ:ℝ) ≤ δ*(n:ℝ)^(t-1) := Nat.floor_le (by positivity)
  push_cast
  unfold load
  linarith only [h.start,m,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) q)]

structure Embedded (A : Finset ι) (J : ι → Task n r q) (K : Board n r)
    (G F : Family n k) (t m : ℕ) (ε : ℝ) (D : Family n k) : Prop where
  pack : IsPacking t (G ∪ D)
  prev : Disjoint G D
  safe : Disjoint D F
  degree : (delta 1 D:ℝ) ≤ ε*(n:ℝ)^(t-1)
  plays : Realises J K A m D

theorem finish_install (good : Allowance k q η C ε δ)
    (h : Installed J K A G F t m (12*visits t n δ) (visits t n δ) D) :
    Embedded A J K G F t m ε D := by
  refine ⟨h.pack,h.prev,h.safe,?_,h.plays⟩
  have := good.pos
  have z := mul_le_mul_of_nonneg_right good.point (show 0 ≤ (n:ℝ)^(t-1) by positivity)
  have m : (visits t n δ:ℝ) ≤ δ*(n:ℝ)^(t-1) := Nat.floor_le (by positivity)
  have e := Nat.cast_le (α := ℝ) |>.mpr h.degree
  push_cast at e
  unfold load at z
  linarith only [z,e,m,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) q),
    Nat.cast_nonneg (α := ℝ) (visits t n δ)]

end
end Designs.Resolvable.Batches
