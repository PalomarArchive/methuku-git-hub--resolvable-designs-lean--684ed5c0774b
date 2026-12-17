module

public import ResolvableDesigns.RectanglePaths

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

def turn (C : Rect (Fin n) (Fin r)) (P : (Bool × Bool) → Wire n r) (z : Fin n)
    (w : Bool) :=
  (∑ b : Bool,
    Select.diag (row C b) z (P (b,false)).a (P (b,true)).a (!(plus w (b,false)))) +
  ∑ j, Select.diag (P j).b z (P j).a (col C j.2) (plus w j)

theorem turn_sum (p : Proper C) (g : (rect C s).Placed q K P) (z : Fin n) (ω : Ω) :
    turn C P z (s ω) = (rect C s).paint P ω + spreadRow z (wheel C P) := by
  obtain ⟨e,u,v⟩ := wheel_ok p g
  rw [spreadRow,wheel,sum_insert u,sum_insert v,sum_image e.injOn]
  cases t : s ω <;>
    simp [turn,Source.paint,rect,row,col,plus,t,Select.diag,state,colours,
      Fintype.sum_prod_type] <;> abel

theorem wheel_cost (p : Proper C) (g : (rect C s).Placed q K P) :
    tab (wheel C P) ≤ (rect C s).charge P := by
  obtain ⟨e,u,v⟩ := wheel_ok p g
  rw [tab,wheel,sum_insert u,sum_insert v,sum_image e.injOn,Source.charge,sum_add_distrib]
  refine (add_assoc _ _ _).symm.le.trans (add_le_add_left ?_ _)
  have a := Diagram.tick_nonneg C.i
  have b := Diagram.tick_nonneg C.j
  simp [Fintype.sum_prod_type,rect,col]
  rw [← mul_add,two_mul]
  exact (add_comm _ _).le.trans (le_add_of_nonneg_right (add_nonneg b a))

theorem rectify (g : (rect C s).Placed q K P) (t : Near L q C.i C.j)
    (u : ∀ i, Near L q i i) (z : Fin n) (v : ∀ y ∈ wheel C P, z ∉ K y) :
    Offers L (fun ω => turn C P z (s ω)) := by
  have a (j) : (P j).a ∈ wheel C P := mem_insert_of_mem
    (mem_insert_of_mem (mem_image_of_mem (colours P) (mem_univ j)))
  have r (b) : Offers L (fun ω =>
      Select.diag (row C b) z (P (b,false)).a (P (b,true)).a (!(plus (s ω) (b,false)))) := by
    have e : row C b ≠ z := fun m => v _ (a (b,false))
      (m ▸ (show row C b ∈ K (P (b,false)).a from g.high (b,false)))
    exact Offers.one e (g.inj (b,false) (b,true) (mem_univ _) (by simp))
      (t _ _ (g.num _) (g.num _)) _
  have l (j : Bool × Bool) : Offers L (fun ω =>
      Select.diag (P j).b z (P j).a (col C j.2) (plus (s ω) j)) := by
    have e : (P j).b ≠ z := fun m => v _ (a j) (m ▸ g.mid j)
    exact Offers.one e (g.free j j rfl) (u (col C j.2) _ _ (g.num j) rfl) _
  exact (Offers.sum (S := univ) (fun b _ => r b)).add
    (Offers.sum (S := univ) (fun j _ => l j))

theorem rect_supply (p : Proper C) (s : Ω → Bool)
    (t : Near L q C.i C.j) (u : ∀ i, Near L q i i) (w : 6 ≤ h) :
    Supply q L h (fun _ => 0) (fun ω => diagonal C (s ω))
      (fun x y => if C.uses x y then 1 else 0) := by
  refine ⟨_,inferInstance,rect C s,fun x y => (rect_density s p x y).le,
    by intro ω θ;rw [rect_active,rect_active],?_⟩
  intro K P g
  refine Fresh.defer (R := fun _ : Unit => wheel C P)
    (fun _ => (wheel_width C P).trans w) ?_ ?_
  · simpa using wheel_cost p g
  · intro z b
    apply ((rectify g t u (z ()) (b ())).makes h).eq
    intro ω
    simp [turn_sum p g]

end
end Designs.Resolvable.Inputs
