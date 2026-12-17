module

public import ResolvableDesigns.PointGroups
public import ResolvableDesigns.PriorPacking
public import ResolvableDesigns.AfterReserve
public import ResolvableDesigns.ColourSize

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

def rowFactor (k : ℕ) := (auxCap k:ℝ)+1

structure Regular (t : ℕ) (δ : ℝ) (R : Family n k) : Prop where
  order : 0 < n
  strength : 2 ≤ t
  block : t ≤ k
  pos : 0 < δ
  pack : IsPacking t R
  lower : δ/2*(n:ℝ)^(t-1)*n ≤ R.card
  upper : (R.card:ℝ) ≤ δ*(n:ℝ)^(t-1)*n
  root : ∀ x : Fin n, δ/2*(n:ℝ)^(t-1) ≤ degree R {x}
  point : (delta 1 R:ℝ) ≤ rowFactor k*δ*(n:ℝ)^(t-1)

theorem regular (h : Base t ν δ F R) (hk : t ≤ k) (ht : 2 ≤ t) (hn : 0 < n)
    (hp : 0 < δ) (big : 2 ≤ δ*(n:ℝ)^(t-1)) : Regular t δ R := by
  obtain ⟨a,_,s,_,x⟩ := h
  obtain ⟨_,lo,hi⟩ := round_half big
  refine ⟨hn,ht,hk,hp,a,?_,?_,fun y => (x y).1,?_⟩
  · rw [s,Nat.cast_mul,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [lo]) (by positivity)
  · rw [s,Nat.cast_mul,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  · have f : delta 1 R ≤ ⌊rowFactor k*δ*(n:ℝ)^(t-1)⌋₊ :=
      Batches.delta_one fun y => Nat.le_floor (x y).2
    exact (Nat.cast_le.mpr f).trans (Nat.floor_le (by unfold rowFactor; positivity))

theorem Regular.nonempty (h : Regular t δ R) : 0 < R.card := by
  have := h.pos
  have := h.order
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h.lower)

theorem Regular.active (h : Regular t δ R) : 0 < delta 1 R := by
  have := h.pos
  have := h.order
  let x : Fin n := ⟨0,h.order⟩
  exact lt_of_lt_of_le (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (h.root x)))
    (degree_le_delta R (⟨{x},card_singleton x⟩ : Face n 1))

def classFactor (k t : ℕ) : ℝ := ((scale t:ℝ) * (k-1).choose (t-1))⁻¹

theorem classFactor_pos (hk : t ≤ k) : 0 < classFactor k t := by
  have := scale_pos t
  have := Nat.choose_pos (Nat.sub_le_sub_right hk 1)
  unfold classFactor
  positivity

theorem class_lower (ht : 2 ≤ t) (hk : t ≤ k) (hv : 1 ≤ v)
    (hn : 2*k ≤ n) (h : Admissible n k t v) :
    classFactor k t * (n:ℝ)^(t-1) ≤ classes n k t v := by
  have u := scale_pos t
  have z := Nat.choose_pos (Nat.sub_le_sub_right hk 1)
  have e : classes n k t v * (k-1).choose (t-1) = v * (n-1).choose (t-1) :=
    Nat.div_mul_cancel (h 1 ht)
  let x : Fin n := ⟨0,by omega⟩
  have b := Greedy.star_size (k := t) x (by omega) (by omega)
  have l : (Greedy.star t x).card = (n-1).choose (t-1) :=
    full_degree (k := t) (⟨{x},card_singleton _⟩ : Face n 1) (by omega)
  rw [l] at b
  rw [classFactor,inv_mul_le_iff₀ (by positivity)]
  have w : n^(t-1) ≤ scale t * (k-1).choose (t-1) * classes n k t v := by
    rw [mul_assoc,mul_comm ((k-1).choose _),e]
    exact b.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hv))
  exact_mod_cast w

end
end Designs.Resolvable.ArrayPlan
