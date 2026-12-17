module

public import ResolvableDesigns.VisitTests
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}

/-- The entry at (i,j) is the symbol at position i+j. -/
def marks (H : Fin g → Option Bool) (s : Bool) (i : Fin g) : Finset (Fin g) :=
  univ.filter fun j => H (i+j) = some s

def joint (H : Fin g → Option Bool) (s : Bool) (U : Finset (Fin g)) : Finset (Fin g) :=
  univ.filter fun j => ∀ i ∈ U, H (i+j) = some s

structure Pattern (k : ℕ) (p σ : ℝ) (H : Fin g → Option Bool) : Prop where
  good : ∀ s, ∀ U : Finset (Fin g), U.card ≤ k →
    |((joint H s U).card:ℝ)-g*p^U.card| ≤ σ*g

def symbol (hp : 0 < p) (small : 2*p < 1) : Draw (Option Bool) where
  Ω := Option Bool
  value i := i
  w z := if z = none then 1-2*p else p
  pos := by intro i; split;exact sub_pos.mpr small;exact hp
  mass := by simp [Fintype.sum_option]

def draws (g : ℕ) (hp : 0 < p) (small : 2*p < 1) (_ : Fin g) := symbol hp small

def matchAt (s : Bool) (_ : Fin g) (z : Option Bool) := z = some s

instance matchDec (s : Bool) (i : Fin g) : DecidablePred (matchAt s i) := fun z => decEq z (some s)

theorem match_prob (hp : 0 < p) (small : 2*p < 1) (i : Fin g) (s : Bool) :
    (draws g hp small i).prob (matchAt s i) = p := by
  rw [Draw.prob,sum_filter]
  change (∑ z : Option Bool, if z = some s then (if z = none then 1-2*p else p) else 0) = _
  simp

def window (U : Finset (Fin g)) (y : Fin g) := U.image (fun i => i+y)

attribute [-instance] Nat.decidableForallFin in
theorem joint_hits (H : Fin g → Option Bool) (s : Bool) (U : Finset (Fin g)) :
    joint H s U = hits univ (window U) (matchAt s) H := by
  ext j
  simp [joint,hits,window,matchAt]

variable [NeZero g]

omit [NeZero g] in
theorem window_size (U : Finset (Fin g)) (y : Fin g) : (window U y).card = U.card :=
  card_image_of_injective _ (fun _ _ h => add_right_cancel h)

theorem window_degree (U : Finset (Fin g)) (z : Fin g) :
    (univ.filter fun j => z ∈ window U j).card ≤ U.card := by
  have v : univ.filter (fun j => z ∈ window U j) ⊆ U.image (fun i => z-i) := by
    intro j h
    obtain ⟨i,m,rfl⟩ := mem_image.mp (mem_filter.mp h).2
    exact mem_image.mpr ⟨i,m,by simp⟩
  exact (card_le_card v).trans card_image_le

omit [NeZero g] in
theorem joint_mean (hp : 0 < p) (small : 2*p < 1) (s : Bool) (U : Finset (Fin g)) :
    Omissions.mean (product (draws g hp small)) (fun H => ((joint H s U).card:ℝ)) =
      g*p^U.card := by
  simp_rw [joint_hits]
  have e := count_uniform (A := univ) (S := window U)
    (fun j _ => window_size U j) (P := matchAt s) (fun i => match_prob hp small i s)
  rw [card_univ,Fintype.card_fin] at e
  exact e

theorem joint_change (s : Bool) (h : U.card ≤ k) :
    Change (fun H => ((joint H s U).card:ℝ)) k := by
  simp_rw [joint_hits]
  exact count_change (A := univ) (S := window U) (P := matchAt s)
    (fun i => Nat.cast_le.mpr ((window_degree U i).trans h))

end
end Designs.Resolvable.ArrayPlan
