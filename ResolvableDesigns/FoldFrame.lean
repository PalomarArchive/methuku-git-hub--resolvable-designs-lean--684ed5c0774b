module

public import ResolvableDesigns.PushMatrix

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {X Y A B Z T : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {f : X → A} {g : Y → B} {D : Frame X Y} {M : X → Y → ℤ}

omit [Fintype A] in
theorem sum_unit (f : X → A) (v : X) (a : A) :
    ∑ x ∈ fibre f a, unit v x = unit (f v) a := by
  simp [unit,eq_comm]

omit [Fintype A] [Fintype B] in
theorem push_sign (r : Rect X Y) (f : X → A) (g : Y → B) (a b) :
    push f g r.sign a b = (r.map f g).sign a b := by
  simp only [push,Rect.sign,← mul_sum,← sum_mul,sum_sub_distrib,sum_unit,Rect.map]

omit [Fintype A] [Fintype B] in
theorem Renders.map (h : Renders D M) (f : X → A) (g : Y → B) :
    Renders (D.map f g) (push f g M) := by
  obtain ⟨w,l,t⟩ := h
  refine ⟨w,l,?_⟩
  intro a b
  dsimp only [Frame.map]
  simp only [← push_sign,push,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => (sum_comm.trans (sum_congr rfl fun y _ => t x y))

omit [Fintype A] [Fintype B] in
theorem map_budget (D : Frame X Y) (f : X → A) (g : Y → B) (a b) :
    (D.map f g).fee a b ≤ push f g D.fee a b := by
  unfold push Frame.fee
  rw [sum_comm (s := fibre f a)]
  conv_rhs => arg 2;ext y;rw [sum_comm]
  rw [sum_comm (s := fibre g b)]
  refine sum_le_sum fun i _ => ?_
  have p (x : X) (y : Y) : 0 ≤ if (D.rect i).uses x y then D.cost i else 0 := by
    split;apply D.ok;exact le_rfl
  have q (y : Y) : 0 ≤ ∑ x ∈ fibre f a, if (D.rect i).uses x y then D.cost i else 0 :=
    sum_nonneg fun x _ => p x y
  split
  · next v =>
    obtain ⟨x,h,j⟩ := map_row (r := D.rect i) (f := f) (g := g) v.1
    obtain ⟨y,k,u⟩ := map_col (r := D.rect i) (f := f) (g := g) v.2
    apply le_trans _ (single_le_sum (fun y _ => q y) (in_fibre.mpr k))
    apply le_trans _ (single_le_sum (fun x _ => p x y) (in_fibre.mpr h))
    rw [ite_eq_left (show (D.rect i).uses x y from ⟨j,u⟩)]
  · exact sum_nonneg (fun y _ => q y)

omit [Fintype X] [Fintype A] in
theorem map_few (D : Frame X Y) (f : X → A) (g : Y → B) (b : B) {m : ℕ}
    (h : ∀ y, (partners D y).card ≤ m) :
    (partners (D.map f g) b).card ≤ (fibre g b).card*m := by
  have s : partners (D.map f g) b ⊆
      (fibre g b).biUnion fun y => (partners D y).image g := by
    intro c v
    obtain ⟨y,z,i,j,k⟩ := map_joint (mem_filter.mp v).2
    exact mem_biUnion.mpr ⟨y,in_fibre.mpr i,mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,k⟩,j⟩⟩
  apply (card_le_card s).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum fun y _ => card_image_le.trans (h y)).trans_eq (by simp)

end
end Designs.Resolvable.Rectangles
