module

public import ResolvableDesigns.PairCost

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {σ C : ℝ}

/-- Total number of cells in use. -/
def total (U : Fin n → Finset (Fin q)) := ∑ x, (U x).card

def Inside (U : Fin n → Finset (Fin q)) (V : Finset (Fin n)) : Prop :=
  ∀ x, (U x).Nonempty → x ∈ V

theorem Inside.total_eq (g : Inside U V) :
    total U = ∑ x ∈ V, (U x).card := by
  symm
  exact sum_subset (subset_univ V) (fun x _ e => card_eq_zero.mpr
    (not_nonempty_iff_eq_empty.mp (fun h => e (g x h))))

theorem Inside.bound (g : Inside U V) : total U ≤ q*V.card := by
  rw [g.total_eq,mul_comm]
  simpa using sum_le_sum (s := V) fun x _ => (card_le_univ (U x)).trans_eq (Fintype.card_fin q)

def missing (U : Fin n → Finset (Fin q)) (V : Finset (Fin n)) :=
  q*V.card - total U

theorem Inside.add_missing (g : Inside U V) : total U + missing U V = q*V.card :=
  Nat.add_sub_of_le g.bound

end
end Designs.Resolvable.Omissions
