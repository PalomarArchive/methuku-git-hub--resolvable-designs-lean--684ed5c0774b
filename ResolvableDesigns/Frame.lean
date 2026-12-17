module

public import ResolvableDesigns.GroupRectangles
public import ResolvableDesigns.BlockProducts
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing

structure Rect (X Y : Type) where
  a : X
  b : X
  i : Y
  j : Y

/-- Multiplicities are fixed before the matrix to be represented.
The two signs are both available up to this multiplicity. -/
structure Frame (X Y : Type) where
  Id : Type
  [finite : Fintype Id]
  rect : Id → Rect X Y
  cost : Id → ℤ
  ok : ∀ i, 0 ≤ cost i

attribute [instance] Frame.finite

variable {X Y A B U V I : Type} {x : X} {y z : Y} {D E : Frame X Y}
  {M N : X → Y → ℤ} {r : Rect X Y} {c : ℤ}

def Rect.row (r : Rect X Y) (x : X) := r.a = x ∨ r.b = x
def Rect.col (r : Rect X Y) (y : Y) := r.i = y ∨ r.j = y
def Rect.uses (r : Rect X Y) (x : X) (y : Y) := r.row x ∧ r.col y
def Rect.sign (r : Rect X Y) (x : X) (y : Y) :=
  (unit r.a x-unit r.b x)*(unit r.i y-unit r.j y)
def Rect.map (r : Rect X Y) (f : X → A) (g : Y → B) : Rect A B :=
  ⟨f r.a,f r.b,g r.i,g r.j⟩

def Renders (D : Frame X Y) (M : X → Y → ℤ) :=
  ∃ w : D.Id → ℤ, (∀ i, |w i| ≤ D.cost i) ∧
    ∀ x y, ∑ i, w i * (D.rect i).sign x y = M x y

def Frame.fee (D : Frame X Y) (x : X) (y : Y) :=
  ∑ i, if (D.rect i).uses x y then D.cost i else 0

def Frame.joint (D : Frame X Y) (y z : Y) :=
  ∃ i, (D.rect i).col y ∧ (D.rect i).col z ∧ 0 < D.cost i

theorem Frame.nonneg (D : Frame X Y) (x : X) (y : Y) : 0 ≤ D.fee x y :=
  sum_nonneg fun i _ => by split;apply D.ok;exact le_rfl

theorem Frame.none (D : Frame X Y) (h : ∀ i, ¬(D.rect i).uses x y) : D.fee x y = 0 := by
  simp [fee,h]

abbrev append (D E : Frame X Y) : Frame X Y :=
  ⟨D.Id ⊕ E.Id,Sum.elim D.rect E.rect,Sum.elim D.cost E.cost,by
    rintro (i|i)
    · apply D.ok
    · apply E.ok⟩

theorem Renders.append (a : Renders D M) (b : Renders E N) :
    Renders (Rectangles.append D E) (fun x y => M x y + N x y) := by
  obtain ⟨u,w,h⟩ := a
  obtain ⟨v,f,g⟩ := b
  refine ⟨Sum.elim u v,?_,?_⟩
  · rintro (i|i)
    · exact w _
    · exact f _
  · intro x y
    dsimp only [Rectangles.append]
    rw [Fintype.sum_sum_type];exact congrArg₂ (·+·) (h x y) (g x y)

theorem append_fee (D E : Frame X Y) (x y) :
    (append D E).fee x y = D.fee x y + E.fee x y := by
  simp only [Frame.fee,append,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem append_joint (h : (append D E).joint y z) : D.joint y z ∨ E.joint y z := by
  obtain ⟨i,a⟩ := h
  rcases i with i|i
  · exact Or.inl ⟨i,a⟩
  · exact Or.inr ⟨i,a⟩

end
end Designs.Resolvable.Rectangles
