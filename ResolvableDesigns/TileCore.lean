module

public import ResolvableDesigns.AssignTiles

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ}
  {l : ℕ} {V : Finset (Fin n)}
  {L : Fin l → Finset (Fin m)} {G : Finset (Fin l × Fin m)}
  {D : Family n k} {C : Board n r} {f : Fin 3 → Fin r}
  {T : Tiles k m V} {a : Plan m} {P : Word m → Prop}

namespace Tiles

def holes (T : Tiles k m V) (f : Fin 3 → Fin r) (w : Word m) : Board n r :=
  unionBoard univ fun i => (T.tile i).omissions f (w i)

/-- The list of realisable words concerns the same D and C. -/
def possible (T : Tiles k m V) (f : Fin 3 → Fin r) (D : Family n k) (C : Board n r)
    (w : Word m) := Exact D (C \ T.holes f w) ∧ ∀ j, T.holes f w j ⊆ C j

structure Core (T : Tiles k m V) (f : Fin 3 → Fin r) (D : Family n k)
    (C : Board n r) : Prop where
  cells : ∀ j, C j ⊆ V
  many : (24/5 : ℝ)^m ≤ count (T.possible f D C)
  internal : ∀ U ∈ D, U.val ⊆ V
  separate : ∀ U ∈ D, ∀ i, (U.val ∩ (T.tile i).ground).card ≤ 1

theorem Core.away (h : T.Core f D C) (A : Batch n k m)
    (outside : ∀ i, Disjoint V (A.job i).roots) (j : Fin r) (b : Fin m → Bool) :
    Disjoint (C j) (A.external f b j) := by
  apply disjoint_left.mpr
  intro x hx u
  obtain ⟨i,_,m⟩ := mem_biUnion.mp u
  exact disjoint_left.mp (outside i) (h.cells j hx) ((A.job i).roots_sub _ _ _ m)

theorem Core.blocks_disjoint (h : T.Core f D C) (A : Batch n k m)
    (tile : A.tile = T.tile) (outside : ∀ i, Disjoint V (A.job i).roots)
    (hk : 1 ≤ k) (hk' : 2 ≤ k) : Disjoint D (A.extra hk) := by
  apply disjoint_left.mpr
  intro U hu m
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp m
  have e := (A.tile i).located hk _ (A.legal i) U hi
  rw [tile] at e
  have sub : U.val ⊆ (T.tile i).ground := fun x hx =>
    (mem_union.mp (e hx)).resolve_right (disjoint_left.mp (outside i) (h.internal U hu hx))
  have bound := h.separate U hu i
  rw [inter_eq_left.mpr sub,U.property] at bound
  omega

theorem Core.resolve (h : T.Core f D C) (R : Roots n l) (out : R.inside V)
    (hk : 1 ≤ k) (hk' : 2 ≤ k) (g : Placement L G ∅)
    (allowed : ∀ u, L u ⊆ active a) (ok : supports a (T.possible f D C)) :
    let A := g.batch R a T out
    R.switches f (D ∪ A.extra hk) (C \ A.fixed f) := by
  let A := g.batch R a T out
  have e : A.plan = a := funext (g.plan_eq R allowed)
  have u := A.exchange f hk (T.possible f D C) (e.symm ▸ ok)
    (fun _ m => m) (fun b j => h.away A (g.outside R a out) j b)
    (h.blocks_disjoint A rfl (g.outside R a out) hk hk')
  dsimp only
  intro b
  have s := u (g.lift b)
  rw [show A.external f (g.lift b) = R.choice f b from g.outside_eq R a T out f b] at s
  exact s

end Tiles

end
end Designs.Resolvable.Exchange
