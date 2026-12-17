module

public import ResolvableDesigns.AllProducts

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {X Y A B U V I : Type} {x : X} {y z : Y} {D E : Frame X Y}
  {M N : X → Y → ℤ} {r : Rect X Y} {c : ℤ}
variable [Fintype X] [Fintype Y] {R : Finset X} {C : Finset Y}

def partners (D : Frame X Y) (y : Y) := univ.filter (D.joint y)

def Supported (R : Finset X) (C : Finset Y) (M : X → Y → ℤ) :=
  ∀ x y, M x y ≠ 0 → x ∈ R ∧ y ∈ C

theorem reduce_sum (f : X → ℤ) (h : ∀ x, f x ≠ 0 → x ∈ R) :
    ∑ x : R, f x.val = ∑ x, f x := by
  apply (sum_attach R f).trans
  exact sum_subset (subset_univ _) fun x _ v => not_ne_iff.mp (mt (h x) v)

theorem Supported.restrict (h : Supported R C M) (b : Balanced M) :
    Balanced (fun (x : R) (y : C) => M x y) := by
  constructor
  · intro x
    exact (reduce_sum (R := C) (M x) (fun y w => (h _ y w).2)).trans (b.1 _)
  · intro y
    exact (reduce_sum (R := R) (fun x => M x y) (fun x w => (h x _ w).1)).trans (b.2 _)

structure Product (D : Frame X Y) (R : Finset X) (C : Finset Y) : Prop where
  hit : ∀ x y, D.fee x y ≤ 524288
  zero : ∀ x y, ¬(x ∈ R ∧ y ∈ C) → D.fee x y = 0
  close : ∀ y z, D.joint y z → y ∈ C ∧ z ∈ C
  few : ∀ y, (partners D y).card ≤ 512
  works : ∀ M, Balanced M → Bounded 4 M → Supported R C M → Renders D M

theorem product_exists (R : Finset X) (C : Finset Y) :
    ∃ D, Product D R C := by
  obtain ⟨G,l⟩ := Expansion.sparse_graph ↥R
  obtain ⟨H,u⟩ := Expansion.sparse_graph ↥C
  let D := (full G H).map Subtype.val Subtype.val
  have z (x y) (m : ¬(x ∈ R ∧ y ∈ C)) : D.fee x y = 0 := by
    apply map_fee_off
    simpa using not_and_or.mp m
  have p {y z} (a : D.joint y z) :
      ∃ i : C, i.val = y ∧ z ∈ (touching H i).image Subtype.val := by
    obtain ⟨i,j,w,k,h⟩ := map_joint a
    exact ⟨i,w,mem_image.mpr ⟨j,full_pair h,k⟩⟩
  refine ⟨D,?_,z,?_,?_,?_⟩
  · intro x y
    by_cases v : x ∈ R ∧ y ∈ C
    · let a : R := ⟨x,v.1⟩
      let b : C := ⟨y,v.2⟩
      have e := map_fee (full G H) Subtype.val_injective Subtype.val_injective a b
      apply e.le.trans
      rw [full_fee]
      exact_mod_cast Nat.mul_le_mul_right 8 (Nat.mul_le_mul (u.deg b) (l.deg a))
    · rw [z _ _ v];decide
  · intro y z h
    obtain ⟨i,rfl,w⟩ := p h
    obtain ⟨j,_,rfl⟩ := mem_image.mp w
    exact ⟨i.property,j.property⟩
  · intro y
    by_cases a : y ∈ C
    · let i : C := ⟨y,a⟩
      have sub : partners D y ⊆ (touching H i).image Subtype.val := by
        intro z m
        obtain ⟨j,e,w⟩ := p (mem_filter.mp m).2
        rwa [show i = j from Subtype.ext e.symm]
      exact (card_le_card sub).trans (card_image_le.trans (touching_bound u _))
    · have e : partners D y = ∅ := eq_empty_of_forall_notMem fun z m => by
        obtain ⟨i,rfl,_⟩ := p (mem_filter.mp m).2
        exact a i.property
      simp [e]
  · intro M b s w
    have g := full_render l.exp u.exp (w.restrict b) (fun _ _ => s _ _)
    exact g.inject Subtype.val_injective Subtype.val_injective (fun _ _ => rfl) (by
      intro x y t
      exact ⟨⟨⟨x,(w x y t).1⟩,rfl⟩,⟨⟨y,(w x y t).2⟩,rfl⟩⟩)

end
end Designs.Resolvable.Rectangles
