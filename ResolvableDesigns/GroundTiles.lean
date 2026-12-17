module

public import ResolvableDesigns.SplitGround
public import ResolvableDesigns.TileMask

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}
variable {L : Tiles k m V}

namespace Tiles

def face (L : Tiles k m V) (hk : 1 ≤ k) (i : Fin m) : Face n (2*k) :=
  ⟨(L.tile i).ground,(L.tile i).ground_card hk⟩

theorem face_injective (L : Tiles k m V) (hk : 1 ≤ k) :
    Function.Injective (L.face hk) := by
  intro i j e
  have eq : (L.tile i).ground = (L.tile j).ground := congrArg Subtype.val e
  by_contra ne
  have h := L.sep i j ne
  rw [eq,disjoint_self] at h
  have u := (L.tile j).ground_card hk
  rw [show (L.tile j).ground = ∅ from h,card_empty] at u
  omega

structure Selected (L : Tiles k m V) (hk : 1 ≤ k) (G : Family n (2*k))
    (B : Family n k) : Prop where
  use : ∀ i, L.face hk i ∈ G
  safe : ∀ i, L.face hk i ∉ banned B V

def blocked (L : Tiles k m V) (hk : 1 ≤ k) (R : Roots n l) (B : Family n k) (u : Fin l) :=
  univ.filter fun i => L.face hk i ∈ excluded R B V (some u)

theorem Selected.bound {hk : 1 ≤ k} (h : L.Selected hk G B) (g : GoodGround m R B V G)
    (u : Fin l) : 48*(L.blocked hk R B u).card ≤ m := by
  have sub : (L.blocked hk R B u).image (L.face hk) ⊆ excluded R B V (some u) ∩ G := by
    intro A t
    obtain ⟨i,a,rfl⟩ := mem_image.mp t
    exact mem_inter.mpr ⟨(mem_filter.mp a).2,h.use i⟩
  have b := card_le_card sub
  rw [card_image_of_injective _ (L.face_injective hk)] at b
  exact (Nat.mul_le_mul_left _ b).trans (g.few (some u))

end Tiles

theorem GoodGround.tiles (g : GoodGround m R B V G) (hk : 1 ≤ k) :
    ∃ L : Tiles k m V, L.Selected hk G B := by
  obtain ⟨e,h⟩ := g.enumerate
  choose t u using fun i => split_ground hk (e i)
  let L : Tiles k m V := ⟨t,fun i => (u i).le.trans (g.inside _ (h i).1),
    fun i j ne => by
      rw [u,u]
      exact g.sep _ (h i).1 _ (h j).1 (e.injective.ne ne)⟩
  have z (i : Fin m) : L.face hk i = e i := Subtype.ext (u i)
  exact ⟨L,⟨fun i => (z i).symm ▸ (h i).1,fun i => (z i).symm ▸ (h i).2⟩⟩

end
end Designs.Resolvable.Exchange
