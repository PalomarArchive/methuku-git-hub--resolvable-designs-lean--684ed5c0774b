module

public import ResolvableDesigns.Application

@[expose] public section
namespace Designs.Resolvable.Quota
open Finset
open scoped Classical
noncomputable section

variable {β ι : Type} [Fintype ι] [DecidableEq β]
  {L : β → Finset ι} {N : β → Finset β} {q : ι → ℕ} {c : ι → Finset β}

/-- A partial list colouring subject to upper quotas and pair conflicts. -/
structure Valid (L : β → Finset ι) (N : β → Finset β) (q : ι → ℕ)
    (c : ι → Finset β) : Prop where
  cap : ∀ i, (c i).card ≤ q i
  allowed : ∀ i, ∀ x ∈ c i, i ∈ L x
  proper : ∀ i, ∀ x ∈ c i, ∀ y ∈ c i, x ≠ y → y ∉ N x
  unique : ∀ i j, ∀ x ∈ c i, x ∈ c j → i = j

def occupied (c : ι → Finset β) := univ.biUnion c

theorem used {x : β} : x ∈ occupied c ↔ ∃ i, x ∈ c i := by simp [occupied]

omit [Fintype ι] in
theorem Valid.size (h : Valid L N q c) (S : Finset ι) :
    (S.biUnion c).card = ∑ i ∈ S, (c i).card := by
  apply card_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun x hx hy => ne (h.unique _ _ x hx hy)

variable [DecidableEq ι]

def move (x : β) (a : ι) (c : ι → Finset β) (i : ι) :=
  if i = a then insert x (c i) else (c i).erase x

omit [Fintype ι] in
theorem move_self (x : β) (a i : ι) : x ∈ move x a c i ↔ i = a := by
  by_cases e : i = a <;> simp [move,e]

omit [Fintype ι] in
theorem move_other {x z : β} (a i : ι) (ne : z ≠ x) : z ∈ move x a c i ↔ z ∈ c i := by
  by_cases e : i = a <;> simp [move,e,ne]

theorem occupied_move (x : β) (a : ι) :
    occupied (move x a c) = insert x (occupied c) := by
  ext y
  rw [mem_insert,used,used]
  by_cases e : y = x
  · subst y
    exact iff_of_true ⟨a,(move_self _ _ _).mpr rfl⟩ (Or.inl rfl)
  · simp only [move_other _ _ e,e,false_or]

omit [Fintype ι] in
theorem Valid.move (h : Valid L N q c) (sym : ∀ x y, y ∈ N x → x ∈ N y)
    {x : β} {a : ι} (room : (c a).card < q a) (hx : a ∈ L x)
    (free : ∀ y ∈ c a, y ∉ N x) : Valid L N q (Quota.move x a c) := by
  constructor
  · intro i
    by_cases e : i = a
    · subst i
      simpa only [Quota.move,ite_true] using (card_insert_le x (c a)).trans room
    · rw [Quota.move,ite_eq_right e]
      exact (card_le_card (erase_subset _ _)).trans (h.cap _)
  · intro i y hy
    by_cases e : y = x
    · subst y
      exact (move_self _ _ _).mp hy ▸ hx
    · exact h.allowed _ _ ((move_other _ _ e).mp hy)
  · intro i y hy z hz ne
    by_cases ey : y = x
    · subst y
      have e := (move_self _ _ _).mp hy
      subst i
      exact free z ((move_other _ _ ne.symm).mp hz)
    by_cases ez : z = x
    · subst z
      have e := (move_self _ _ _).mp hz
      subst i
      exact fun bad => free y ((move_other _ _ ne).mp hy) (sym _ _ bad)
    exact h.proper i y ((move_other _ _ ey).mp hy) z ((move_other _ _ ez).mp hz) ne
  · intro i j y hi hj
    by_cases e : y = x
    · subst y
      exact ((move_self _ _ _).mp hi).trans ((move_self _ _ _).mp hj).symm
    · exact h.unique i j y ((move_other _ _ e).mp hi) ((move_other _ _ e).mp hj)

end
end Designs.Resolvable.Quota
