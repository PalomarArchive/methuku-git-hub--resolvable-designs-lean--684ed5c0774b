module

public import ResolvableDesigns.PaddedFrame
import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

variable {A B V U W : Type} {m l : ℕ}

abbrev Slot (U : Type) := Fin 4 × U

/-- Each real item occupies its own position. A dummy in the same
number class points back to a real item in that class. -/
structure Numbering (X : A → V) (U : Type) where
  num : A → U
  get : V × Slot U → A
  put : A → V × Slot U
  group : ∀ i, X (get i) = i.1
  number : ∀ i, num (get i) = i.2.2
  back : ∀ a, get (put a) = a

theorem pad_fin (a : l ≤ m) (b : m ≤ 4*l) :
    ∃ (f : Slot (Fin l) → Fin m) (g : Fin m → Slot (Fin l)),
      (∀ v, f (g v) = v) ∧ ∀ j, (g (f j)).2 = j.2 := by
  let g (v : Fin m) := (finProdFinEquiv (m := 4) (n := l)).symm (Fin.castLE b v)
  let f (i : Slot (Fin l)) : Fin m :=
    if h : (finProdFinEquiv i).val < m then ⟨_,h⟩ else Fin.castLE a i.2
  have e (i : Slot (Fin l)) (z : (finProdFinEquiv i).val < m) :
      g (⟨_,z⟩ : Fin m) = i := by
    apply finProdFinEquiv.injective
    simp only [g,Equiv.apply_symm_apply]
    rfl
  refine ⟨f,g,?_,?_⟩
  · intro v
    have h : finProdFinEquiv (g v) = Fin.castLE b v := Equiv.apply_symm_apply _ _
    have z : (finProdFinEquiv (g v)).val < m := h.symm ▸ v.isLt
    apply Fin.ext
    simp only [f,dite_eq_left z,h,Fin.val_castLE]
  · intro j
    unfold f
    split
    · rw [e]
    · have q : finProdFinEquiv ((0 : Fin 4),j.2) = Fin.castLE b (Fin.castLE a j.2) := by
        apply Fin.ext
        simp
      have s : g (Fin.castLE a j.2) = (0,j.2) := by
        apply finProdFinEquiv.injective
        exact (Equiv.apply_symm_apply _ _).trans q.symm
      rw [s]

variable {X : A → V}

/-- Construct the numbering fibre by fibre. -/
theorem number [Fintype A] (X : A → V)
    (h : ∀ v, l ≤ (univ.filter fun a => X a = v).card ∧
      (univ.filter fun a => X a = v).card ≤ 4*l) :
    Nonempty (Numbering X (Fin l)) := by
  let S := fun v => univ.filter fun a => X a = v
  let e (v) : ↥(S v) ≃ Fin (S v).card := Fintype.equivFinOfCardEq (by simp)
  choose f g r t using fun v => pad_fin (h v).1 (h v).2
  let fetch (v : V) (i : Slot (Fin l)) : ↥(S v) := (e v).symm (f v i)
  let send (v : V) (a : ↥(S v)) := g v (e v a)
  let take (a : A) : ↥(S (X a)) := ⟨a,by simp [S]⟩
  let get := fun i : V × Slot (Fin l) => (fetch i.1 i.2).val
  let put := fun a => (X a,send (X a) (take a))
  have c (v) (a : ↥(S v)) : put a.val = (v,send v a) := by
    obtain ⟨a,z⟩ := a
    have w : X a = v := (mem_filter.mp z).2
    subst v
    rfl
  refine ⟨⟨fun a => (put a).2.2,get,put,fun i => (mem_filter.mp (fetch i.1 i.2).property).2,?_,?_⟩⟩
  · rintro ⟨v,i⟩
    dsimp only [get]
    rw [c]
    simp only [send,fetch,Equiv.apply_symm_apply,t]
  · intro a
    dsimp only [put,get,send,fetch]
    rw [r,Equiv.symm_apply_apply]

end
end Designs.Resolvable.Rectangles
