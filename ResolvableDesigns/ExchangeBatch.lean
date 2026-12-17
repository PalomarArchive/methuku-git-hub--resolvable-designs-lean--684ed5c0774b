module

public import ResolvableDesigns.TileColour

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ} {x y z : Fin n} {a i : Fin 4} {w : Fin 5}
  {b : Bool} {j : Fin r}

/-- The disjoint pairs of roots have been assigned to different
active tiles. Each remaining tile is either idle or has a single
closure block. -/
structure Batch (n k m : ℕ) where
  tile : Fin m → Tile n k
  job : Fin m → Job n
  legal : ∀ h, (tile h).legal (job h)
  apart : ∀ h l, h ≠ l → Disjoint ((tile h).ground ∪ (job h).roots)
      ((tile l).ground ∪ (job l).roots)

namespace Batch

variable (A : Batch n k m) (f : Fin 3 → Fin r) (hk : 1 ≤ k)
  {u v : Fin m} {word : Word m} {bits : Fin m → Bool}

def localBlocks (i : Fin m) := (A.tile i).blocks hk (A.job i) (A.legal i)
def extra := univ.biUnion (A.localBlocks hk)
def plan := fun i => (A.job i).plan
def footprint (i : Fin m) := (A.tile i).ground ∪ (A.job i).roots

def localCells (w : Word m) (b : Fin m → Bool) (i : Fin m) :=
  (A.tile i).used f (A.job i) (w i) ⊔ (A.job i).onRoots f (b i)

def filled (w : Word m) (b : Fin m → Bool) := unionBoard univ (A.localCells f w b)

def omitted (w : Word m) := unionBoard univ (fun i => (A.tile i).omissions f (w i))

def fixed := unionBoard univ (fun i => (A.tile i).fixed f (A.job i))

def external (b : Fin m → Bool) := unionBoard univ (fun i => (A.job i).onRoots f (b i))

def Valid (w : Word m) (b : Fin m → Bool) :=
  ∀ i, allows (A.job i).plan ((A.job i).run (b i)) (w i)

theorem blocks_disjoint (ne : u ≠ v) :
    Disjoint (A.localBlocks hk u) (A.localBlocks hk v) := by
  apply disjoint_left.mpr
  intro T ht gt
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.val.card by rw [T.property]; omega)
  exact disjoint_left.mp (A.apart u v ne)
    ((A.tile u).located hk _ (A.legal u) T ht hx)
    ((A.tile v).located hk _ (A.legal v) T gt hx)

theorem cells_sub (i : Fin m) (j : Fin r) :
    A.localCells f word bits i j ⊆ A.footprint i := by
  exact union_subset_union ((A.tile i).marked_sub f _ _ j) ((A.job i).roots_sub f _ _)

theorem exact_extra (g : A.Valid word bits) : Exact (A.extra hk) (A.filled f word bits) := by
  apply exact_union
  · exact fun i _ => (A.tile i).colour f hk _ (A.legal i) (g i)
  · exact fun _ _ _ _ ne => A.blocks_disjoint hk ne
  · exact fun u _ v _ ne j =>
      (A.apart u v ne).mono (A.cells_sub f _ _) (A.cells_sub f _ _)

theorem fixed_disjoint (w : Word m) (b : Fin m → Bool) (g : A.Valid w b) (j : Fin r) :
    Disjoint (A.fixed f j) (A.filled f w b j) := by
  apply disjoint_left.mpr
  intro x m₁ m₂
  obtain ⟨u,_,h⟩ := mem_biUnion.mp m₁
  obtain ⟨v,_,t⟩ := mem_biUnion.mp m₂
  have a := (A.tile u).marked_sub f _ _ _ h
  by_cases e : u = v
  · subst v
    rcases mem_union.mp t with t|t
    · exact disjoint_left.mp ((A.tile u).split f _ (g u) j).2 h t
    · exact disjoint_left.mp (A.legal u).1 a ((A.job u).roots_sub f _ _ t)
  · exact disjoint_left.mp (A.apart u v e) (mem_union.mpr (Or.inl a))
      (A.cells_sub f v j t)

end Batch

end
end Designs.Resolvable.Exchange
