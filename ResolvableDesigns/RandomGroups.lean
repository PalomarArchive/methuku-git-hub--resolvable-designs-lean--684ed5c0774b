module

public import ResolvableDesigns.ArrayLift

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}
open Omissions
variable [NeZero g]

def label (g : ℕ) [NeZero g] := uniformOn (univ : Finset (Fin g)) univ_nonempty

def labels (g n : ℕ) [NeZero g] := product (fun _ : Fin n => label g)

def belongs (U : Finset (Fin g)) (_ : Fin n) (j : Fin g) := j ∈ U

instance belongsDec (U : Finset (Fin g)) (x : Fin n) : DecidablePred (belongs U x) :=
  fun j => decidableMem j U

theorem belongs_prob (U : Finset (Fin g)) (i : Fin n) :
    (label g).prob (belongs U i) = ratio U := by
  rw [label,uniform_prob]
  have e : univ.filter (belongs U i) = U := by ext;simp [belongs]
  rw [e,card_univ,Fintype.card_fin,ratio]

variable {β : Type} {A : Finset β} {S : β → Finset (Fin n)} {m : ℕ}

omit [NeZero g] in
theorem single_hit (X : Fin n → Fin g) (U : Finset (Fin g)) :
    pre X U = hits univ (fun i => {i}) (belongs U) X := by
  ext y
  simp [hits,belongs]

theorem hit_tail (h : ∀ z ∈ A, (S z).card = k) (U : Finset (Fin g))
    (deg : ∀ x, (A.filter fun z => x ∈ S z).card ≤ m) (pos : 0 < m)
    (hγ : 0 < γ) (small : γ ≤ 1) (le : 2*γ*n*m ≤ σ) :
    (labels g n).prob (fun X =>
      σ ≤ |((hits A S (belongs U) X).card:ℝ) - A.card*(ratio U)^k|) ≤ 2*exp (-(γ^2*n)) := by
  let d := fun _ : Fin n => label g
  have r : ∀ i : Fin n, (d i).prob (belongs U i) = ratio U := belongs_prob U
  have e := scaled_tails d (on_univ _)
    (count_change (A := A) (S := S) (P := belongs U) (fun i => Nat.cast_le.mpr (deg i)))
    (show (univ : Finset (Fin n)).card ≤ n by simp) (by positivity) hγ small le
  rw [count_uniform h r] at e
  exact e

theorem pre_tail (U : Finset (Fin g)) (hγ : 0 < γ) (small : γ ≤ 1)
    (le : 2*γ ≤ σ) (n : ℕ) :
    (labels g n).prob (fun X => σ*n ≤ |((pre X U).card:ℝ)-n*ratio U|) ≤ 2*exp (-(γ^2*n)) := by
  have d (x : Fin n) : (univ.filter fun z => x ∈ ({z} : Finset (Fin n))).card ≤ 1 := by
    have a : (univ.filter fun z => x ∈ ({z} : Finset (Fin n))) = {x} := by ext; simp [eq_comm]
    rw [a,card_singleton]
  have e := hit_tail (A := univ) (S := fun x => {x}) (k := 1) (by simp) U d
    (by decide) hγ small (by simpa using mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) n) : 2*γ*n*((1:ℕ):ℝ) ≤ σ*n)
  rw [card_univ,Fintype.card_fin,pow_one] at e
  simp_rw [single_hit]
  exact e

end
end Designs.Resolvable.ArrayPlan
