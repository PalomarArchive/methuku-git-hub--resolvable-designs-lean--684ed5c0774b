module

public import ResolvableDesigns.MatrixRoutes
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}
variable {M : V → V → ℤ} {P : V × V → E → ℤ} {w : V × V → ℤ}
  {x y : V} {d : ℤ} {j : E}

theorem Graph.Low.before (l : G.Low m) (x : V) :
    (univ.filter fun y => Near G y x).card ≤ m+1 := by
  have sub : (univ.filter fun y => Near G y x) ⊆ insert x ((G.atVertex x).image G.start) := by
    intro y a
    rcases (mem_filter.mp a).2 with rfl|⟨i,h,t⟩
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image.mpr ⟨i,Graph.mem_vertex.mpr (Or.inr t),h⟩)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (l x)) _))

theorem Graph.Low.after (l : G.Low m) (x : V) :
    (univ.filter fun y => Near G x y).card ≤ m+1 := by
  have sub : (univ.filter fun y => Near G x y) ⊆ insert x ((G.atVertex x).image G.stop) := by
    intro y a
    rcases (mem_filter.mp a).2 with rfl|⟨i,h,t⟩
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image.mpr ⟨i,Graph.mem_vertex.mpr (Or.inl h),t⟩)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (l x)) _))

theorem Graph.Low.after_edges (l : G.Low m) (x : V) :
    (univ.filter fun i => Near G x (G.start i)).card ≤ (m+1)*m := by
  let A := univ.filter fun y => Near G x y
  have sub : (univ.filter fun i => Near G x (G.start i)) ⊆ A.biUnion G.atVertex := by
    intro i a
    exact mem_biUnion.mpr ⟨G.start i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩,
      Graph.mem_vertex.mpr (Or.inl rfl)⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum fun i _ => l i).trans (by
    rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ (l.after x))

def budget (G : Graph V E) (P : V × V → E → ℤ) (m : ℕ) (d : ℤ) (y : V) (j : E) :=
  cap P y j + if Near G y (G.start j) then 2*m*(4*d) else 0

theorem Cube.edge_budget (a : Cube G m) (r : Routes G m Prod.fst Prod.snd w d P) (p : 0 ≤ d)
    (j : E) : ∑ y, budget G P m d y j ≤ 4*d+(m+1:ℤ)*(2*m*(4*d)) := by
  unfold budget
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  have q : ((univ.filter fun y => Near G y (G.start j)).card:ℤ) ≤ m+1 := by
    exact_mod_cast a.degree.before (G.start j)
  exact add_le_add (r.edge_cap _) (mul_le_mul_of_nonneg_right q (by positivity))

theorem Cube.col_budget (a : Cube G m) (r : Routes G m Prod.fst Prod.snd w d P) (p : 0 ≤ d)
    (t : Traffic Prod.fst Prod.snd w d) (y : V) :
    ∑ j, budget G P m d y j ≤ 2*m*d+(m+1:ℤ)*m*(2*m*(4*d)) := by
  unfold budget
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  have q : ((univ.filter fun i => Near G y (G.start i)).card:ℤ) ≤ (m+1:ℤ)*m := by
    exact_mod_cast a.degree.after_edges y
  exact add_le_add (r.col_cap t y) (mul_le_mul_of_nonneg_right q (by positivity))

end
end Designs.Resolvable.Routing
