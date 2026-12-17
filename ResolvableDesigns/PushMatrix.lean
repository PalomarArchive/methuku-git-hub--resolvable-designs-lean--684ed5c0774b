module

public import ResolvableDesigns.NumberClasses

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {X Y A B Z T : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {f : X → A} {g : Y → B} {D : Frame X Y} {M : X → Y → ℤ}

def fibre (f : X → A) (a : A) := univ.filter fun x => f x = a

omit [Fintype A] in
@[simp] theorem in_fibre {x : X} {a : A} : x ∈ fibre f a ↔ f x = a := by
  simp [fibre]

def push (f : X → A) (g : Y → B) (M : X → Y → ℤ) (a b) :=
  ∑ x ∈ fibre f a, ∑ y ∈ fibre g b, M x y

theorem total_fibres (f : X → A) (q : X → ℤ) :
    ∑ a, ∑ x ∈ fibre f a, q x = ∑ x, q x :=
  sum_fiberwise_of_maps_to (g := f) (fun _ _ => mem_univ _ ) _

theorem push_balanced (f : X → A) (g : Y → B) (h : Balanced M) :
    Balanced (push f g M) := by
  constructor
  · intro a
    unfold push
    rw [sum_comm]
    exact sum_eq_zero fun x _ => (total_fibres g (M x)).trans (h.1 x)
  · intro b
    unfold push
    rw [total_fibres,sum_comm]
    exact sum_eq_zero fun y _ => h.2 y

omit [Fintype A] [Fintype B] in
theorem push_apply (h : Function.Injective f) (k : Function.Injective g)
    (M : X → Y → ℤ) (x y) : push f g M (f x) (g y) = M x y := by
  simp [push,fibre,h.eq_iff,k.eq_iff,sum_filter]

omit [Fintype A] [Fintype B] in
theorem push_support {a : A} {b : B} (n : push f g M a b ≠ 0) :
    (∃ x, f x = a) ∧ (∃ y, g y = b) := by
  obtain ⟨x,i,v⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨y,j,_⟩ := exists_ne_zero_of_sum_ne_zero v
  exact ⟨⟨x,in_fibre.mp i⟩,⟨y,in_fibre.mp j⟩⟩

omit [Fintype A] [Fintype B] in
theorem push_bound (h : Function.Injective f) (k : Function.Injective g) (a : Bounded 1 M) :
    Bounded 1 (push f g M) := by
  intro u v
  by_cases e : push f g M u v = 0
  · rw [e];decide
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := push_support e
  rw [push_apply h k]
  exact a _ _

theorem push_back {u : A → X} {v : B → Y} (h : Function.LeftInverse u f)
    (k : Function.LeftInverse v g) (M : X → Y → ℤ) :
    push u v (push f g M) = M := by
  funext x y
  unfold push
  rw [sum_eq_single_of_mem (f x) (in_fibre.mpr (h x))]
  · rw [sum_eq_single_of_mem (g y) (in_fibre.mpr (k y))]
    · exact push_apply h.injective k.injective M _ _
    · intro b m e
      by_contra n
      obtain ⟨z,rfl⟩ := (push_support n).2
      exact e (congrArg g ((k z).symm.trans (in_fibre.mp m)))
  · intro a m e
    apply sum_eq_zero
    intro b _
    by_contra n
    obtain ⟨z,rfl⟩ := (push_support n).1
    exact e (congrArg f ((h z).symm.trans (in_fibre.mp m)))

end
end Designs.Resolvable.Rectangles
