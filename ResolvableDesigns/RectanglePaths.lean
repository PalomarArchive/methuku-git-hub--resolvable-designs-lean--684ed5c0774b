module

public import ResolvableDesigns.MarkedInputs

@[expose] public section
namespace Designs.Resolvable.Inputs
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network
variable {n r h l : ℕ} {Ω V A B : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r}
variable {X Y : Board n r} {D : Frame (Fin n) (Fin r)} {C : Rect (Fin n) (Fin r)}
variable {P : (Bool × Bool) → Wire n r} {s : Ω → Bool}

def row (C : Rect (Fin n) (Fin r)) (b : Bool) := if b then C.b else C.a
def col (C : Rect (Fin n) (Fin r)) (b : Bool) := if b then C.j else C.i
def plus (s : Bool) (v : Bool × Bool) := if v.1 = v.2 then s else !s

def rect (C : Rect (Fin n) (Fin r)) (s : Ω → Bool) : Source (Bool × Bool) Ω n r where
  x := fun v => row C v.1
  i := fun v => col C v.2
  bit := fun ω => plus (s ω)
  group := fun _ => univ
  symm := fun _ _ _ => mem_univ _
  small := by simp

def diagonal (C : Rect (Fin n) (Fin r)) (s : Bool) :=
  if s then dot C.a C.i + dot C.b C.j else dot C.a C.j + dot C.b C.i

theorem rect_active (C : Rect (Fin n) (Fin r)) (s : Ω → Bool) (ω : Ω) :
    (rect C s).active ω = diagonal C (s ω) := by
  cases t : s ω <;>
    simp [Source.active,rect,plus,row,col,t,diagonal,Fintype.sum_prod_type,
      add_comm]

theorem diagonal_diff (C : Rect (Fin n) (Fin r)) :
    diagonal C true - diagonal C false = C.sign := by
  funext x y
  change (dot C.a C.i x y + dot C.b C.j x y) -
    (dot C.a C.j x y + dot C.b C.i x y) = _
  simp only [Rect.sign,Routing.unit,dot]
  simp only [eq_comm (a := x),eq_comm (a := y)]
  by_cases e : C.a = x <;> by_cases f : C.b = x <;> by_cases u : C.i = y <;>
    by_cases v : C.j = y <;> simp_all

def Proper (C : Rect (Fin n) (Fin r)) := C.a ≠ C.b ∧ C.i ≠ C.j

theorem rect_density (s : Ω → Bool) (p : Proper C) (x y) :
    (rect C s).density x y = if C.uses x y then (1:ℤ) else 0 := by
  simp only [Source.density,rect,Fintype.sum_prod_type,Fintype.sum_bool,
    Finset.sum_apply,Rect.uses,Rect.row,Rect.col,dot,row,col]
  obtain ⟨g,h⟩ := p
  by_cases a : C.a = x <;> by_cases b : C.b = x <;> by_cases i : C.i = y <;>
    by_cases j : C.j = y <;> simp_all

def wheel (C : Rect (Fin n) (Fin r)) (P : (Bool × Bool) → Wire n r) :=
  insert C.i (insert C.j (univ.image (colours P)))

theorem wheel_ok (p : Proper C) (z : (rect C s).Placed q K P) :
    Function.Injective (colours P) ∧ C.i ∉ insert C.j (univ.image (colours P)) ∧
      C.j ∉ univ.image (colours P) := by
  have a (v) : colours P v ≠ C.i := z.free v (v.1,false) rfl
  have b (v) : colours P v ≠ C.j := z.free v (v.1,true) rfl
  exact ⟨fun v w e => by_contra fun ne => z.inj v w (mem_univ _) ne e,
    by simp [a,p.2],by simp [b]⟩

theorem wheel_width (C : Rect (Fin n) (Fin r)) (P : (Bool × Bool) → Wire n r) :
    (wheel C P).card ≤ 6 := by
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add_right (card_insert_le _ _) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right card_image_le _) _).trans
  simp

end
end Designs.Resolvable.Inputs
