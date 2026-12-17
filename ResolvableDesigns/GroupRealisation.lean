module

public import ResolvableDesigns.GroupBound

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

/-- Necessary event for a test on the extra blocks. It depends only
on the uncoloured sets of size 2k sampled first. -/
def realised (R : Roots n l) (V : Finset (Fin n)) (D : Family n k)
    (G : Family n (2*k)) : Prop :=
  ProperTest R V D ∧ ∃ b : (groups R D) ↪ Face n (2*k),
    ∀ z, b z ∈ G ∧ needs R V D z.val ⊆ (b z).val ∧ (b z).val ⊆ V

namespace Placement
variable (g : Placement L H ∅) (R : Roots n l) (a : Plan m)
  (Y : Tiles k m V) (out : R.inside V)

theorem test_proper (sub : D ⊆ (g.batch R a Y out).extra hk) :
    ProperTest R V D :=
  ⟨((g.batch R a Y out).matching hk).sub sub,fun _ h => g.kind R a Y out (sub h)⟩

theorem group_exists (sub : D ⊆ (g.batch R a Y out).extra hk) (z : groups R D) :
    ∃ i, ∃ T ∈ D, tag R T = z.val ∧ T ∈ (g.batch R a Y out).localBlocks hk i := by
  obtain ⟨T,t,e⟩ := mem_image.mp z.property
  obtain ⟨i,_,v⟩ := mem_biUnion.mp (sub t)
  exact ⟨i,T,t,e,v⟩

theorem realise (s : Y.Selected hk G B) (sub : D ⊆ (g.batch R a Y out).extra hk) :
    realised R V D G := by
  choose p h using g.group_exists R a Y out sub
  have inj : Function.Injective p := by
    intro x y e
    obtain ⟨T,_,b,t⟩ := h x
    obtain ⟨U,_,c,u⟩ := h y
    rw [e] at t
    exact Subtype.ext (b.symm.trans ((g.tag_same R a Y out t u).trans c))
  refine ⟨g.test_proper R a Y out sub,
    ⟨fun z => Y.face hk (p z),(Y.face_injective hk).comp inj⟩,?_⟩
  intro z
  refine ⟨s.use _,?_,Y.valid _⟩
  intro x hx
  obtain ⟨T,t,v⟩ := mem_biUnion.mp hx
  obtain ⟨d,b⟩ := mem_filter.mp t
  obtain ⟨i,_,l⟩ := mem_biUnion.mp (sub d)
  obtain ⟨U,_,c,u⟩ := h z
  have e := g.loc_same R a Y out l u (b.trans c.symm)
  rw [e] at l
  exact g.inner R a Y out l v

end Placement

end
end Designs.Resolvable.Exchange
