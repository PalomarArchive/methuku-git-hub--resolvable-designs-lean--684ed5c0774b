module

public import ResolvableDesigns.RootChoice

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k t m L j : ℕ} {F G : Family n k}
  {r : Fin n → ℕ} {x : Fin n} {T : Face n k}

/-- r x counts the remaining turns rooted at x. The point budget
includes those future turns. -/
structure State (t m L : ℕ) (F : Family n k) (j : ℕ) (r : Fin n → ℕ) (G : Family n k) : Prop where
  todo : ∑ y, r y = j
  few : ∀ y, r y ≤ m
  size : G.card + j = n*m
  away : Disjoint G F
  rows : ∀ U : Face n t, degree G U.val ≤ 1
  links : ∀ U : Face n (t-1), degree G U.val ≤ L
  paid : ∀ y, r y + degree G {y} ≥ m
  room : ∀ y, r y + degree G {y} ≤ (auxCap k+1)*m

theorem start (t m L : ℕ) (F : Family n k) :
    State t m L F (n*m) (fun _ => m) ∅ := by
  refine ⟨by simp,fun _ => le_rfl,by simp,disjoint_empty_left F,?_,?_,?_,?_⟩
  · simp [degree]
  · simp [degree]
  · simp [degree]
  · intro y
    simp [degree,add_mul]

def useOne (r : Fin n → ℕ) (x y : Fin n) := if x = y then r y - 1 else r y

theorem use_eq (h : 0 < r x) (y : Fin n) :
    useOne r x y + (if x = y then 1 else 0) = r y := by
  by_cases e : x = y
  · subst y
    simp [useOne,Nat.sub_add_cancel h]
  · simp [useOne,e]

theorem sum_use_eq (h : 0 < r x) (S : Finset (Fin n)) :
    (∑ y ∈ S, useOne r x y) + (if x ∈ S then 1 else 0) = ∑ y ∈ S, r y := by
  have a := sum_congr (s₁ := S) rfl fun y _ => use_eq h y
  simpa only [sum_add_distrib,sum_ite_eq] using a

theorem Good.new_block (g : Good t m L G F x T) (h : t ≤ k) : T ∉ G := by
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq (h.trans_eq T.property.symm)
  intro ht
  have pos : 0 < degree G U := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,sub⟩⟩
  exact pos.ne' (g.rows ⟨U,size⟩ sub)

theorem degree_insert (h : T ∉ G) (U : Finset (Fin n)) :
    degree (insert T G) U = degree G U + if U ⊆ T.val then 1 else 0 := by
  unfold degree
  rw [card_filter,card_filter,sum_insert h,add_comm]

theorem State.pick (s : State t m L F (j+1) r G) : ∃ y, 0 < r y := by
  by_contra! no
  have h : ∑ y, r y = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (no i)
  exact Nat.succ_ne_zero j (s.todo.symm.trans h)

end
end Designs.Resolvable.Greedy
