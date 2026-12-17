module

public import ResolvableDesigns.GroupPositions

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing ArrayPlan
variable {n r g m : ℕ} {p : ℝ} {V E : Type} [Fintype V] [Fintype E]
  {X : Fin n → Fin g} {K : Board n r} {G : Graph V E}

def mark (K : Board n r) (x : Fin n) (y : Fin r) : ℤ :=
  if x ∈ K y then 1 else 0

def price (m : ℕ) (p : ℝ) : ℤ := 16*allowance m (amount p (2^m))

theorem price_nonneg (m : ℕ) (p : ℝ) : 0 ≤ price m p := by
  unfold price allowance charge amount; positivity

structure Classes (g : ℕ) {l : ℕ} (f : Fin n → Fin l) : Prop where
  size : ∀ i, g ≤ (fibre f i).card ∧ (fibre f i).card ≤ 4*g
  count : l*g ≤ n

theorem number_classes {U : ℕ} {X : Fin n → V} (e : Fintype.card V = g)
    (F : Numbering X (Fin U)) : Classes g F.num := by
  refine ⟨fun i => by simpa only [e] using F.class_size i,?_⟩
  simpa only [e,Fintype.card_fin] using F.width

/-- Section 8. The price includes the individual marked cells, which
will need one extra path per cell. Both signs of a rectangle are
available for each unit of its fixed cost. -/
theorem rectangle_list (a : Grouped (2^m) p K) :
    ∃ (l j : ℕ) (i : Fin n → Fin l) (q : Fin r → Fin j) (D : Frame (Fin n) (Fin r)),
      Classes (2^m) i ∧ Classes (2^m) q ∧ Listed D (mark K) i q (price m p) (2^m) := by
  obtain ⟨V,E,z,h,G,s⟩ := cube m
  let e := Fintype.equivFinOfCardEq s.vertices
  obtain ⟨X,I,J,x,y,u,c,b⟩ := a.witness
  obtain ⟨l,⟨F⟩⟩ := number_groups e x (by positivity)
  obtain ⟨j,⟨H⟩⟩ := number_groups e y (by positivity)
  have t := mask_load e J c b
  obtain ⟨D,d⟩ := padded_frame (Slot (Fin l)) (Slot (Fin j)) s t
    (by unfold amount;positivity)
  have v := d.fold F H t.1 (by unfold allowance charge amount;positivity)
  have eq : (fun a b => mask e J (e.symm (X a),e.symm (I b))) = mark K := by
    funext i j
    simp [mask,mark,u]
  rw [eq,s.vertices] at v
  exact ⟨l,j,F.num,H.num,_,number_classes s.vertices F,number_classes s.vertices H,v⟩

end
end Designs.Resolvable.Rectangles
