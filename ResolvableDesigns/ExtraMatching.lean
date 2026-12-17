module

public import ResolvableDesigns.CoreLaw

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}
  {a : Plan m} {L : Fin l → Finset (Fin m)} {H : Finset (Fin l × Fin m)}
  {f : Fin 3 → Fin q} {U : Face n k} {C : Board n q}
  {Y : Tiles k m V} {hk : 1 ≤ k} {i j : Fin m}

theorem Tile.matching (A : Tile n k) (hk : 1 ≤ k) (p : Job n) (g : A.legal p) :
    Omissions.Matching (A.blocks hk p g) := by
  cases p with
  | idle => simp [Omissions.Matching,blocks]
  | close a => simp [Omissions.Matching,blocks]
  | attach x y =>
    intro T t U u ne
    simp only [blocks,mem_insert,mem_singleton] at t u
    rcases t with rfl|rfl <;> rcases u with rfl|rfl
    · exact (ne rfl).elim
    · exact A.separate g
    · exact (A.separate g).symm
    · exact (ne rfl).elim

theorem Batch.matching (A : Batch n k m) (hk : 1 ≤ k) :
    Omissions.Matching (A.extra hk) := by
  intro T t U u ne
  obtain ⟨i,_,h⟩ := mem_biUnion.mp t
  obtain ⟨j,_,g⟩ := mem_biUnion.mp u
  by_cases e : i = j
  · subst j
    exact (A.tile i).matching hk _ (A.legal i) T h U g ne
  exact (A.apart _ _ e).mono ((A.tile i).located hk _ (A.legal i) T h)
    ((A.tile j).located hk _ (A.legal j) U g)

theorem Tiles.Core.cross (h : Y.Core f D C) (A : Batch n k m)
    (tile : A.tile = Y.tile) (outside : ∀ i, Disjoint V (A.job i).roots)
    (t : T ∈ D) (u : U ∈ A.extra hk) : (T.val ∩ U.val).card ≤ 1 := by
  obtain ⟨i,_,m⟩ := mem_biUnion.mp u
  have e := (A.tile i).located hk _ (A.legal i) U m
  rw [tile] at e
  refine (card_le_card ?_).trans (h.separate T t i)
  intro x hx
  obtain ⟨v,l⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨v,(mem_union.mp (e l)).resolve_right
    (disjoint_left.mp (outside i) (h.internal T t v))⟩

end
end Designs.Resolvable.Exchange
