module

public import ResolvableDesigns.DeterministicPlan

@[expose] public section
namespace Designs.Resolvable.Requests
open Finset
open scoped Classical
noncomputable section

open Batches Greedy Exchange
variable {ι : Type} {n k t q m r h H d : ℕ} {x : Fin n} {y : Fin r}
  {s S : Finset ι} {u v : ι} {K : Board n r} {F G D : Family n k}
  {a κ δ ε γ : ℝ}
variable {R : ι → Request n r} {e : ι → Bool} {L : Fin r → Finset (Fin r)}

/-- The allowed partners of a colour include the colour itself. -/
def LocalPair (L : Fin r → Finset (Fin r)) (u v : Fin r) :=
  ∀ y, (y = u ∨ y = v) → u ∈ L y ∧ v ∈ L y

def Local (S : Finset ι) (R : ι → Request n r) (L : Fin r → Finset (Fin r)) :=
  ∀ i ∈ S, LocalPair L (R i).i (R i).j

def Request.received (u : Request n r) (e : Bool) (x : Fin n) :=
  if x = u.x then (if e then u.j else u.i) else (if e then u.i else u.j)

theorem Request.takes (u : Request n r) (e : Bool) (h : x ∈ u.ends) :
    x ∈ u.cells e (u.received e x) ∧
      (u.received e x = u.i ∨ u.received e x = u.j) := by
  rw [Request.ends,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> cases e <;>
    simp [Request.received,u.ne.symm,Request.plain,Request.flip]

theorem Valid.receives (v : Valid S R K e) (x : Fin n) :
    Set.InjOn (fun i => (R i).received (e i) x) (point S R x) := by
  intro i s j t a
  obtain ⟨b,c⟩ := mem_filter.mp s
  obtain ⟨d,f⟩ := mem_filter.mp t
  by_contra diff
  have g := ((R i).takes (e i) c).1
  rw [show (R i).received (e i) x = (R j).received (e j) x from a] at g
  exact disjoint_left.mp (v.2 i b j d diff _) g ((R j).takes (e j) f).1

theorem Local.few (a : Local S R L) (z : ∀ y, (L y).card ≤ H)
    (y : Fin r) : (neighbours S R y).card ≤ H*H := by
  have s : neighbours S R y ⊆ L y ×ˢ L y := by
    intro p h
    obtain ⟨i,k,rfl⟩ := mem_image.mp h
    obtain ⟨u,w⟩ := mem_filter.mp k
    exact mem_product.mpr (a i u y w)
  exact (card_le_card s).trans (by rw [card_product]; exact Nat.mul_le_mul (z y) (z y))

/-- A single valid reply bounds multiplicities for the whole fixed
request list. Each request through the point must use a different
cell, and that cell is in the prescribed neighbourhood. -/
theorem Local.mult (a : Local S R L) (z : ∀ y, (L y).card ≤ H) (v : Valid S R K e) :
    multiplicity S R H := by
  intro x y
  apply le_trans _ (z y)
  apply card_le_card_of_injOn (fun i => (R i).received (e i) x)
  · intro i m
    obtain ⟨u,t⟩ := mem_filter.mp m
    obtain ⟨p,w⟩ := mem_filter.mp u
    change (R i).received (e i) x ∈ L y
    rcases ((R i).takes (e i) t).2 with g|g
    · rw [g]; exact (a i p y w).1
    · rw [g]; exact (a i p y w).2
  · exact (v.receives x).mono (fun i h => by
      obtain ⟨u,t⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp u).1,t⟩)

end
end Designs.Resolvable.Requests
