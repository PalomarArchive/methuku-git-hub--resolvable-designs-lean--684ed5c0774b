module

public import ResolvableDesigns.ReserveState

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k t m L j : ℕ} {F G : Family n k}
  {r : Fin n → ℕ} {x : Fin n} {T : Face n k}

theorem State.advance (s : State t m L F (j+1) r G) (hk : t ≤ k) (hx : 0 < r x)
    (g : Good t m L G F x T) : State t m L F j (useOne r x) (insert T G) := by
  have new := g.new_block hk
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have a := sum_use_eq hx univ
    rw [ite_eq_left (mem_univ _),s.todo] at a
    exact Nat.succ.inj a
  · intro y
    have h := s.few y
    have e := use_eq hx y
    omega
  · rw [card_insert_of_notMem new,add_right_comm]
    exact s.size
  · exact disjoint_insert_left.mpr ⟨g.host,s.away⟩
  · intro U
    rw [degree_insert new]
    split
    next h => rw [g.rows U h]
    next => simpa using s.rows U
  · intro U
    rw [degree_insert new]
    split
    next h => exact g.links U h
    next => simpa using s.links U
  · intro y
    have b := s.paid y
    rw [degree_insert new]
    have e := use_eq hx y
    by_cases h : x = y
    · subst y
      rw [ite_eq_left (singleton_subset_iff.mpr g.root)]
      rw [ite_eq_left (rfl : x = x)] at e
      omega
    · rw [ite_eq_right h] at e
      omega
  · intro y
    have b := s.room y
    rw [degree_insert new]
    have e := use_eq hx y
    by_cases h : x = y
    · subst y
      rw [ite_eq_left (rfl : x = x)] at e
      split <;> omega
    · rw [ite_eq_right h] at e
      split
      next sub =>
        have a := g.extra y (singleton_subset_iff.mp sub) (Ne.symm h)
        have c := s.few y
        rw [add_mul,one_mul]
        omega
      next => omega

end
end Designs.Resolvable.Greedy
