module

public import ResolvableDesigns.ExtraSafe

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

theorem tag_same (h : T ∈ (g.batch R a Y out).localBlocks hk i)
    (v : U ∈ (g.batch R a Y out).localBlocks hk i) :
    tag R T = tag R U := by
  rcases g.tag_of_block R a Y out h with ⟨z,b,t,_,_⟩|⟨u,d,e,_⟩ <;>
    rcases g.tag_of_block R a Y out v with ⟨y,c,r,_,_⟩|⟨w,f,l,_⟩
  · rw [t,r,Job.close.inj (b.symm.trans c)]
  · rw [← f,g.at_loc] at b
    contradiction
  · rw [← d,g.at_loc] at c
    contradiction
  · rw [e,l,g.inj (d.trans f.symm)]

theorem loc_same (h : T ∈ (g.batch R a Y out).localBlocks hk i)
    (v : U ∈ (g.batch R a Y out).localBlocks hk j) (e : tag R T = tag R U) :
    i = j := by
  cases z : tag R T with
  | inl A =>
    have l : T = U := (tag_left z).trans (tag_left (e.symm.trans z)).symm
    subst U
    by_contra ne
    exact disjoint_left.mp ((g.batch R a Y out).blocks_disjoint hk ne) h v
  | inr u =>
    exact (g.loc_of_tag R a Y out h z).symm.trans
      (g.loc_of_tag R a Y out v (e.symm.trans z))

theorem kind (h : T ∈ (g.batch R a Y out).extra hk) :
    T.val ⊆ V ∨ ∃ u, rooted V R T u := by
  obtain ⟨i,_,v⟩ := mem_biUnion.mp h
  rcases g.tag_of_block R a Y out v with ⟨_,_,_,_,t⟩|⟨u,_,_,t⟩
  · exact Or.inl t
  · exact Or.inr ⟨u,t⟩

theorem assignment_forced (h : T ∈ (g.batch R a Y out).extra hk) (e : tag R T = Sum.inr u) :
    T.val ∩ V ⊆ (Y.tile (g.loc u)).ground := by
  obtain ⟨i,_,v⟩ := mem_biUnion.mp h
  rw [g.loc_of_tag R a Y out v e]
  exact g.inner R a Y out v

end Placement

end
end Designs.Resolvable.Exchange
