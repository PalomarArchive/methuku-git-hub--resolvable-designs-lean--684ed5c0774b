module

public import ResolvableDesigns.JoinFrames
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {X Y A B U V I : Type} {x : X} {y z : Y} {D E : Frame X Y}
  {M N : X → Y → ℤ} {r : Rect X Y} {c : ℤ}
variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {G : Graph X U} {H : Graph Y V}

abbrev full (G : Graph X U) (H : Graph Y V) : Frame X Y :=
  ⟨V × U,fun e => ⟨G.start e.2,G.stop e.2,H.start e.1,H.stop e.1⟩,
    fun _ => 8,fun _ => by decide⟩

omit [Fintype X] [Fintype Y] in
theorem full_uses {e : V × U} :
    ((full G H).rect e).uses x y ↔ e ∈ H.atVertex y ×ˢ G.atVertex x := by
  rw [mem_product,Graph.mem_vertex,Graph.mem_vertex]
  exact and_comm

omit [Fintype X] [Fintype Y] in
theorem full_fee (G : Graph X U) (H : Graph Y V) (x y) :
    (full G H).fee x y = ((H.atVertex y).card:ℤ)*(G.atVertex x).card*8 := by
  have e : (univ.filter fun i => ((full G H).rect i).uses x y) =
      H.atVertex y ×ˢ G.atVertex x := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact full_uses
  rw [Frame.fee,← sum_filter,e]
  change ∑ _i ∈ H.atVertex y ×ˢ G.atVertex x, (8:ℤ) = _
  rw [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]

theorem full_render (g : G.Expands) (h : H.Expands) (z : Balanced M) (b : Bounded 4 M) :
    Renders (full G H) M := by
  obtain ⟨w,v,s⟩ := z.full_product b (by decide) g h
  refine ⟨fun e => w e.2 e.1,fun e => abs_le.mpr (v e.2 e.1),?_⟩
  intro x y
  dsimp only [full]
  rw [Fintype.sum_prod_type,s x y]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

def touching (G : Graph X U) (x : X) : Finset X :=
  (G.atVertex x).image G.start ∪ (G.atVertex x).image G.stop

theorem touching_bound (h : G.Sparse) (x : X) : (touching G x).card ≤ 512 :=
  (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (h.deg x))
    (card_image_le.trans (h.deg x)))

omit [Fintype X] [Fintype Y] in
theorem full_pair (j : (full G H).joint y z) : z ∈ touching H y := by
  obtain ⟨e,a,h,_⟩ := j
  have v : e.1 ∈ H.atVertex y := Graph.mem_vertex.mpr a
  rcases h with h|h
  · exact mem_union_left _ (mem_image.mpr ⟨_,v,h⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,v,h⟩)

end
end Designs.Resolvable.Rectangles
