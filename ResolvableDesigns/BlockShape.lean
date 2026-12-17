module

public import ResolvableDesigns.RootTags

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

def anchored (T : Face n k) (x : Fin n) (S : Finset (Fin n)) :=
  x ∈ T.val ∧ T.val.erase x ⊆ S

theorem Tile.anchored_block (A : Tile n k) (h : x ∉ A.ground)
    (i : Fin 4) (l : i.val < 2) : anchored (A.rootBlock hk x h i l) x A.ground := by
  refine ⟨mem_insert_self _ _,?_⟩
  intro y hy
  obtain ⟨e,v⟩ := mem_erase.mp hy
  exact A.part_sub i ((mem_insert.mp v).resolve_left e)

theorem Tile.attached_block (A : Tile n k) {x y : Fin n}
    (g : A.legal (.attach x y)) (h : T ∈ A.blocks hk (.attach x y) g) :
    anchored T x A.ground ∨ anchored T y A.ground := by
  simp only [blocks,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact Or.inl (A.anchored_block _ _ _)
  · exact Or.inr (A.anchored_block _ _ _)

namespace Placement
variable (g : Placement L H ∅) (R : Roots n l) (a : Plan m)
  (Y : Tiles k m V) (out : R.inside V)

theorem shape (h : T ∈ (g.batch R a Y out).localBlocks hk i) :
    (∃ j, g.job R a i = .close j ∧ T = (Y.tile i).closure hk j) ∨
    ∃ u, g.loc u = i ∧ ∃ x ∈ R.ends u, anchored T x (Y.tile i).ground := by
  change T ∈ (Y.tile i).blocks hk (g.job R a i) (g.legal R a Y out i) at h
  have z : ∃ p : (Y.tile i).legal (g.job R a i),
      T ∈ (Y.tile i).blocks hk (g.job R a i) p := ⟨_,h⟩
  clear h
  rcases g.job_cases R a i with ⟨u,e,b⟩|b|⟨j,b⟩
  · rw [b] at z
    obtain ⟨_,h⟩ := z
    refine Or.inr ⟨u,e,?_⟩
    rcases (Y.tile i).attached_block _ h with m|m
    · exact ⟨R.x u,by simp [Roots.ends],m⟩
    · exact ⟨R.y u,by simp [Roots.ends],m⟩
  · rw [b] at z
    obtain ⟨_,h⟩ := z
    exact (notMem_empty _ h).elim
  · rw [b] at z
    obtain ⟨_,h⟩ := z
    exact Or.inl ⟨j,b,mem_singleton.mp h⟩

end Placement

end
end Designs.Resolvable.Exchange
