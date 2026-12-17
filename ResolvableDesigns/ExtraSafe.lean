module

public import ResolvableDesigns.BlockShape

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
namespace Placement
variable (g : Placement L H ∅) (R : Roots n l) (a : Plan m)
  (Y : Tiles k m V) (out : R.inside V)

theorem safe (s : Y.Selected hk G B) (legal : ∀ u, L u ⊆ univ \ Y.blocked hk R B u) :
    Disjoint ((g.batch R a Y out).extra hk) B := by
  apply disjoint_left.mpr
  intro T t b
  obtain ⟨i,_,h⟩ := mem_biUnion.mp t
  rcases g.shape R a Y out h with ⟨j,_,rfl⟩|⟨u,rfl,x,m,v,l⟩
  · exact s.close_safe ((Y.tile i).fill_sub j) b
  · have e := (mem_sdiff.mp (legal u (g.used u _ (g.mem u)).2)).2
    have z := root_bad (A := Y.face hk (g.loc u)) b v l (Y.valid _)
    apply e
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Roots.ends,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact mem_union.mpr (Or.inl z)
    · exact mem_union.mpr (Or.inr z)

theorem tag_of_block (h : T ∈ (g.batch R a Y out).localBlocks hk i) :
    (∃ j, g.job R a i = .close j ∧ T = (Y.tile i).closure hk j ∧
      tag R T = Sum.inl T ∧ T.val ⊆ V) ∨
    ∃ u, g.loc u = i ∧ tag R T = Sum.inr u ∧ rooted V R T u := by
  rcases g.shape R a Y out h with ⟨j,z,rfl⟩|⟨u,p,x,v,t,e⟩
  · have u := ((Y.tile i).fill_sub j).trans (Y.valid i)
    exact Or.inl ⟨j,z,rfl,tag_pure out u,u⟩
  · have l : rooted V R T u := ⟨x,v,t,e.trans (Y.valid i)⟩
    exact Or.inr ⟨u,p,tag_root out l,l⟩

theorem inner (h : T ∈ (g.batch R a Y out).localBlocks hk i) :
    T.val ∩ V ⊆ (Y.tile i).ground := by
  have t := (Y.tile i).located hk _ (g.legal R a Y out i) T h
  intro x hx
  obtain ⟨u,v⟩ := mem_inter.mp hx
  exact (mem_union.mp (t u)).resolve_right (disjoint_left.mp (g.outside R a out i) v)

theorem loc_of_tag (h : T ∈ (g.batch R a Y out).localBlocks hk i)
    (e : tag R T = Sum.inr u) : g.loc u = i := by
  rcases g.tag_of_block R a Y out h with ⟨_,_,_,v,_⟩|⟨z,t,w,_⟩
  · rw [e] at v;contradiction
  · rw [show u = z from Sum.inr.inj (e.symm.trans w),t]

end Placement

end
end Designs.Resolvable.Exchange
