module

public import ResolvableDesigns.PathChoices
public import ResolvableDesigns.Paint
import Mathlib.Tactic.FinCases

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ}

/-- Four parts, in order of sizes k-1, k-1, 1, 1. The first two
can be extended to blocks by adjoining the requested roots. -/
structure Tile (n k : ℕ) where
  part : Fin 4 → Finset (Fin n)
  dis : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  size : ∀ i, (part i).card = if i.val < 2 then k-1 else 1

def tone (w : Fin 5) (i : Fin 4) : Fin 3 :=
  ![![0,1,0,1],![2,1,2,1],![2,2,2,2],![1,2,2,1],![1,0,0,1]] w i

def first (j : Fin 4) : Fin 4 := ![0,1,0,1] j
def last (j : Fin 4) : Fin 4 := ![2,3,3,2] j

abbrev changes (j i : Fin 4) := i = first j ∨ i = last j

theorem first_lt (j : Fin 4) : (first j).val < 2 := by fin_cases j <;> decide
theorem last_le (j : Fin 4) : 2 ≤ (last j).val := by fin_cases j <;> decide

theorem path {w : Fin 5} (j i : Fin 4) (h : w = j.castSucc ∨ w = j.succ) :
    if changes j i then tone w i = tone w (first j)
    else tone w i = tone j.castSucc i := by
  rcases h with rfl|rfl <;> fin_cases j <;> fin_cases i <;> decide

def leftTone (b : Bool) : Fin 3 := if b then 1 else 0
def rightTone (b : Bool) : Fin 3 := if b then 0 else 1

theorem active_tone (b : Bool) (i : Fin 4) :
    tone (endState b) i = if i = 0 then leftTone b else
      if i = 1 then rightTone b else tone 0 i := by
  cases b <;> fin_cases i <;> decide

namespace Tile
variable (A : Tile n k)

def ground := univ.biUnion A.part

def fill (j : Fin 4) := A.part (first j) ∪ A.part (last j)

theorem fill_size (hk : 1 ≤ k) (j : Fin 4) : (A.fill j).card = k := by
  have ne : first j ≠ last j := by
    intro e
    have g := first_lt j
    rw [e] at g
    exact (Nat.not_lt.mpr (last_le j)) g
  rw [fill,card_union_of_disjoint (A.dis _ _ ne),A.size,A.size,
    ite_eq_left (first_lt j),ite_eq_right (Nat.not_lt.mpr (last_le j))]
  omega

theorem mem_fill {i : Fin 4} {x : Fin n} (m : x ∈ A.part i) (j : Fin 4) :
    x ∈ A.fill j ↔ changes j i := by
  rw [fill,mem_union]
  have check (a : Fin 4) : x ∈ A.part a ↔ i = a := by
    refine ⟨fun ha => ?_,fun e => e ▸ m⟩
    by_contra ne
    exact disjoint_left.mp (A.dis i a ne) m ha
  rw [check,check,changes]

end Tile

end
end Designs.Resolvable.Exchange
