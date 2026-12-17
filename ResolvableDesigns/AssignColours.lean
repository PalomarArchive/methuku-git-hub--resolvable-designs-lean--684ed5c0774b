module

public import ResolvableDesigns.ColourChoice

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network Inputs
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r} {S : Source V Ω n r}
variable {m g : ℕ} {p : Fin n → Fin m} {D : Frame (Fin n) (Fin r)} {E : Labels U n r}
  {α β δ ε η : ℝ}
variable [Fintype U]
variable {s : Finset U} {A : U → Fin r} {u v : U} {y : Fin r}

omit [Fintype U] in
theorem Colours.extend (b : Colours E X q α s A) (l : Legal E X q α s A u y) (m : u ∉ s) :
    Colours E X q α (insert u s) (Function.update A u y) := by
  have a (v) (h : v ∈ s) : Function.update A u y v = A v :=
    Function.update_of_ne (ne_of_mem_of_not_mem h m) _ _
  constructor
  · intro v hv
    rcases mem_insert.mp hv with rfl|p
    · rw [Function.update_self]; exact l.num
    · rw [a _ p]; exact b.num _ p
  · intro v hv
    rcases mem_insert.mp hv with rfl|p
    · rw [Function.update_self]; exact l.outside
    · rw [a _ p]; exact b.outside _ p
  · intro v hv
    rcases mem_insert.mp hv with rfl|p
    · rw [Function.update_self]; exact l.free
    · rw [a _ p]; exact b.free _ p
  · intro j hj k hk e ne
    rcases mem_insert.mp hj with rfl|p <;> rcases mem_insert.mp hk with rfl|w
    · contradiction
    · rw [Function.update_self,a _ w];exact l.separate _ w e
    · rw [a _ p,Function.update_self]
      exact Ne.symm (l.separate _ p (e.imp Eq.symm (E.symm _ _)))
    · rw [a _ p,a _ w];exact b.separate _ p _ w e ne
  · intro i
    have eq : (s.filter fun v => Function.update A u y v = i) = s.filter fun v => A v = i :=
      filter_congr fun v h => by rw [a _ h]
    unfold uses
    rw [filter_insert,Function.update_self,eq]
    split
    · next t =>
      subst i
      have g : u ∉ s.filter fun v => A v = y := fun z => m (mem_filter.mp z).1
      rw [card_insert_of_notMem g,Nat.cast_add,Nat.cast_one]
      exact l.cap
    · exact b.cap i

theorem colour_assignment (w : Width E X p q g δ) (d : 0 ≤ δ) (l : 32*δ ≤ α)
    (b : δ ≤ 1/16) (z : 2 ≤ α*n) (t : 16 ≤ g) (r₀ : 0 < r) :
    ∃ A, E.Private q A ∧ (∀ u, E.x u ∉ X (A u)) ∧ ∀ i, (uses univ A i:ℝ) ≤ α*n := by
  have e (s) : ∃ A, Colours E X q α s A := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ⟨0,r₀⟩,⟨by simp,by simp,by simp,by simp,?_⟩⟩
      intro i
      simp only [uses,filter_empty,card_empty,Nat.cast_zero]
      linarith only [z]
    | @insert u s m ih =>
      obtain ⟨A,h⟩ := ih
      obtain ⟨y,c⟩ := h.available u w d l b z t
      exact ⟨_,h.extend c m⟩
  obtain ⟨A,h⟩ := e univ
  exact ⟨A,⟨fun u => h.num _ (mem_univ u),fun u => h.outside _ (mem_univ u),
    fun u v p => h.separate _ (mem_univ u) _ (mem_univ v) (Or.inl p),
    fun u v p => h.separate _ (mem_univ u) _ (mem_univ v) (Or.inr p)⟩,
    fun u => h.free _ (mem_univ u),h.cap⟩

end
end Designs.Resolvable.Layout
