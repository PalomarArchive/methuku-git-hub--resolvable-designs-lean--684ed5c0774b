module

public import ResolvableDesigns.Frame

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {X Y A B U V I : Type} {x : X} {y z : Y} {D E : Frame X Y}
  {M N : X → Y → ℤ} {r : Rect X Y} {c : ℤ}
variable {f : X → A} {g : Y → B} {a : A} {b : B}

abbrev Frame.map (D : Frame X Y) (f : X → A) (g : Y → B) : Frame A B :=
  ⟨D.Id,fun i => (D.rect i).map f g,D.cost,D.ok⟩

theorem map_row (w : (r.map f g).row a) : ∃ x, f x = a ∧ r.row x := by
  rcases w with w|w
  · exact ⟨r.a,w,Or.inl rfl⟩
  · exact ⟨r.b,w,Or.inr rfl⟩

theorem map_col (w : (r.map f g).col b) : ∃ y, g y = b ∧ r.col y := by
  rcases w with w|w
  · exact ⟨r.i,w,Or.inl rfl⟩
  · exact ⟨r.j,w,Or.inr rfl⟩

theorem off (p : ¬(r.map f g).uses a b) : (r.map f g).sign a b = 0 := by
  unfold Rect.uses Rect.row Rect.col at p
  simp only [Rect.sign,unit]
  split_ifs <;> first | decide | (exfalso;apply p;constructor <;> tauto)

theorem map_fee_off (t : ¬(∃ x, f x = a) ∨ ¬(∃ y, g y = b)) : (D.map f g).fee a b = 0 := by
  apply Frame.none
  intro i w
  obtain ⟨x,u,_⟩ := map_row (r := D.rect i) (f := f) (g := g) w.1
  obtain ⟨y,v,_⟩ := map_col (r := D.rect i) (f := f) (g := g) w.2
  exact t.elim (fun h => h ⟨_,u⟩) (fun h => h ⟨_,v⟩)

theorem map_fee (D : Frame X Y) (u : Function.Injective f) (v : Function.Injective g) (x y) :
    (D.map f g).fee (f x) (g y) = D.fee x y := by
  apply sum_congr rfl
  intro i _
  have a : ((D.map f g).rect i).uses (f x) (g y) ↔ (D.rect i).uses x y := by
    simp [Rect.uses,Rect.row,Rect.col,Rect.map,u.eq_iff,v.eq_iff]
  by_cases p : (D.rect i).uses x y
  · rw [ite_eq_left (a.mpr p),ite_eq_left p]
  · rw [ite_eq_right (mt a.mp p),ite_eq_right p]

theorem map_joint {b' : B} (t : (D.map f g).joint b b') :
    ∃ y z, g y = b ∧ g z = b' ∧ D.joint y z := by
  obtain ⟨i,l,h,w⟩ := t
  obtain ⟨y,c,k⟩ := map_col (r := D.rect i) (f := f) (g := g) l
  obtain ⟨z,d,p⟩ := map_col (r := D.rect i) (f := f) (g := g) h
  exact ⟨y,z,c,d,i,k,p,w⟩

theorem Renders.inject (h : Renders D M) (u : Function.Injective f) (v : Function.Injective g)
    {L : A → B → ℤ} (onGrid : ∀ x y, L (f x) (g y) = M x y)
    (outside : ∀ a b, L a b ≠ 0 → (∃ x, f x = a) ∧ (∃ y, g y = b)) :
    Renders (D.map f g) L := by
  obtain ⟨w,l,q⟩ := h
  refine ⟨w,l,?_⟩
  intro a b
  by_cases t : (∃ x, f x = a) ∧ (∃ y, g y = b)
  · obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := t
    rw [onGrid,← q]
    apply sum_congr rfl
    intro i _
    simp [Rect.sign,unit,Rect.map,u.eq_iff,v.eq_iff]
  · rw [not_ne_iff.mp (mt (outside a b) t)]
    apply sum_eq_zero
    intro i _
    apply mul_eq_zero_of_right
    apply off
    intro q
    obtain ⟨x,m,_⟩ := map_row q.1
    obtain ⟨y,n,_⟩ := map_col q.2
    exact t ⟨⟨x,m⟩,⟨y,n⟩⟩

end
end Designs.Resolvable.Rectangles
