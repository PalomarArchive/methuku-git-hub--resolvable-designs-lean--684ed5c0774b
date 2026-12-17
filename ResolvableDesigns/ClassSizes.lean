module

public import ResolvableDesigns.FoldFrame

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {V U W A B : Type}
  {X : A → V} {Y : B → V} {F : Numbering X U} {H : Numbering Y W}
  {D : Frame (V × Slot U) (V × Slot W)} {w : V × V → ℤ} {c : ℤ}

namespace Numbering

theorem slot (F : Numbering X U) (x : A) :
    (F.put x).1 = X x ∧ (F.put x).2.2 = F.num x := by
  exact ⟨(F.group _).symm.trans (congrArg X (F.back x)),
    (F.number _).symm.trans (congrArg F.num (F.back x))⟩

variable [Fintype V] [Fintype U] [Fintype A]

omit [Fintype A] in
theorem four (F : Numbering X U) (a : A) : (fibre F.get a).card ≤ 4 := by
  have s : fibre F.get a ⊆ univ.image (fun j : Fin 4 => (X a,j,F.num a)) := by
    intro i h
    have z := in_fibre.mp h
    subst a
    exact mem_image.mpr ⟨i.2.1,mem_univ _,by rw [F.group,F.number]⟩
  exact (card_le_card s).trans (card_image_le.trans_eq (by simp))

omit [Fintype U] in
theorem class_size (F : Numbering X U) (i : U) :
    Fintype.card V ≤ (fibre F.num i).card ∧
      (fibre F.num i).card ≤ 4*Fintype.card V := by
  have u : Function.Injective (fun v => F.get (v,0,i)) :=
    Function.LeftInverse.injective (g := X) (fun v => F.group (v,0,i))
  constructor
  · have s : univ.image (fun v => F.get (v,0,i)) ⊆ fibre F.num i := fun _ h => by
      obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact in_fibre.mpr (F.number _)
    simpa [card_image_of_injective _ u] using card_le_card s
  · have s : fibre F.num i ⊆
        (univ : Finset (Fin 4 × V)).image fun j => F.get (j.2,j.1,i) := by
      intro a h
      refine mem_image.mpr ⟨((F.put a).2.1,(F.put a).1),mem_univ _,?_⟩
      rw [← in_fibre.mp h,← (F.slot a).2]
      exact F.back a
    exact (card_le_card s).trans (card_image_le.trans_eq (by simp))

theorem width (F : Numbering X U) : Fintype.card U * Fintype.card V ≤ Fintype.card A := by
  have u : Function.Injective (fun z : U × V => F.get (z.2,0,z.1)) :=
    Function.LeftInverse.injective (g := fun a => (F.num a,X a))
      (fun z => Prod.ext (F.number _) (F.group _))
  simpa using Fintype.card_le_of_injective _ u

theorem sum_class (F : Numbering X U) (i : U) (q : V × Slot U → ℤ) :
    ∑ a ∈ fibre F.num i, ∑ x ∈ fibre F.get a, q x =
      ∑ j : Fin 4, ∑ v, q (v,j,i) := by
  have e (a) (x) (h : F.get x = a) : F.num a = x.2.2 := h ▸ F.number x
  calc
    _ = ∑ a, ∑ x ∈ fibre F.get a, if x.2.2 = i then q x else 0 := by
      rw [fibre,sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases t : F.num a = i
      · rw [ite_eq_left t]
        refine sum_congr rfl fun x u => ?_
        rw [ite_eq_left ((e _ _ (in_fibre.mp u)).symm.trans t)]
      · rw [ite_eq_right t]
        symm
        exact sum_eq_zero fun x u =>
          ite_eq_right (fun h => t ((e _ _ (in_fibre.mp u)).trans h))
    _ = _ := by
      rw [total_fibres,Fintype.sum_prod_type,sum_comm (s := (univ : Finset (Fin 4)))]
      simp [Fintype.sum_prod_type]

end Numbering

end
end Designs.Resolvable.Rectangles
