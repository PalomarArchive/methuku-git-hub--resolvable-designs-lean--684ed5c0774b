module

public import ResolvableDesigns.OneReply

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

theorem Valid.rows (v : Valid S R K e) (x : Fin n) :
    (point S R x).card ≤ row K x := by
  apply card_le_card_of_injOn _ _ (v.receives x)
  intro i h
  obtain ⟨u,q⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _,v.1 i u _ ((R i).takes _ q).1⟩

def Request.given (u : Request n r) (e : Bool) (y : Fin r) :=
  if y = u.i then (if e then u.z else u.x) else (if e then u.x else u.z)

theorem Request.gives (u : Request n r) (e : Bool) (h : has u.key y) :
    u.given e y ∈ u.cells e y := by
  change y = u.i ∨ y = u.j at h
  rcases h with rfl|rfl <;> cases e <;>
    simp [Request.given,u.diff.symm,Request.plain,Request.flip]

theorem Valid.cols (v : Valid S R K e) (y : Fin r) :
    (colour S R y).card ≤ (K y).card := by
  apply card_le_card_of_injOn (fun i => (R i).given (e i) y)
  · intro i h
    obtain ⟨u,q⟩ := mem_filter.mp h
    exact v.1 i u y ((R i).gives _ q)
  · intro i h j p eq
    obtain ⟨u,q⟩ := mem_filter.mp h
    obtain ⟨b,g⟩ := mem_filter.mp p
    by_contra diff
    have a := (R i).gives (e i) q
    rw [show (R i).given (e i) y = (R j).given (e j) y from eq] at a
    exact disjoint_left.mp (v.2 i u j b diff y) a ((R j).gives (e j) g)

structure Thin (K : Board n r) (t : ℕ) (γ : ℝ) : Prop where
  rows : ∀ x, (row K x:ℝ) ≤ γ*(n:ℝ)^(t-1)
  cols : ∀ y, ((K y).card:ℝ) ≤ γ*n

theorem Thin.sparse (b : Thin K t γ) (a : Local S R L) (z : ∀ y, (L y).card ≤ H)
    (v : Valid S R K e) : Sparse S R K t (H*H) H γ :=
  ⟨a.mult z v,a.few z,fun y => (Nat.cast_le.mpr (v.cols y)).trans (b.cols y),
    fun x => (Nat.cast_le.mpr (v.rows x)).trans (b.rows x),b.cols⟩

end
end Designs.Resolvable.Requests
