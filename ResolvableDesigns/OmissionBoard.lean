module

public import ResolvableDesigns.MaskCount
public import ResolvableDesigns.FewExponential
public import ResolvableDesigns.Assignment

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}

def area (A : Board n q) := ∑ i, (A i).card

def colours (A : Board n q) (x : Fin n) := univ.filter fun i => x ∈ A i

@[simp] theorem mem_colours {x : Fin n} {i : Fin q} : i ∈ colours A x ↔ x ∈ A i := by
  simp [colours]

@[simp] theorem board_colours (A : Board n q) : board (colours A) = A := by
  ext; simp

theorem area_total (A : Board n q) : total (colours A) = area A := by
  have h (x : Fin n) : (colours A x).card = ∑ i, if x ∈ A i then 1 else 0 := by
    rw [show (colours A x).card = ∑ _ ∈ colours A x, (1:ℕ) by simp,colours,sum_filter]
  unfold total
  rw [sum_congr rfl (fun x _ => h x),sum_comm]
  simp [area]

/-- Each word prescribes one omission at each point of F. -/
structure Prescribes (F : Finset (Fin n)) (A : Board n q) : Prop where
  rows : ∀ x, (colours A x).card = if x ∈ F then 1 else 0

theorem Prescribes.area_eq (h : Prescribes F A) : area A = F.card := by
  rw [← area_total,total,sum_congr rfl (fun x _ => h.rows x)]
  simp

theorem Prescribes.inside (h : Prescribes F A) (i : Fin q) : A i ⊆ F := by
  intro x hx
  have e : 0 < (colours A x).card := card_pos.mpr ⟨i,mem_colours.mpr hx⟩
  rw [h.rows] at e
  split at e
  · assumption
  · exact (lt_irrefl _ e).elim

def available (V : Finset (Fin n)) (Z A : Board n q) :=
  colours (fun i => (V \ Z i) \ A i)

theorem available_inside (V : Finset (Fin n)) (Z A : Board n q) :
    Inside (available V Z A) V := by
  rintro x ⟨i,hi⟩
  exact (mem_sdiff.mp (mem_sdiff.mp (mem_colours.mp hi)).1).1

def Fits (V : Finset (Fin n)) (Z A : Board n q) : Prop := ∀ i, A i ⊆ V \ Z i

theorem available_total (a : Prescribes F A) (z : ∀ i, Z i ⊆ V) (fit : Fits V Z A) :
    total (available V Z A) + F.card + area Z = q*V.card := by
  rw [available,area_total,← a.area_eq,area,area,area,← sum_add_distrib,← sum_add_distrib]
  have h (i : Fin q) : ((V \ Z i) \ A i).card + (A i).card + (Z i).card = V.card := by
    rw [card_sdiff_add_card_eq_card (fit i),card_sdiff_add_card_eq_card (z i)]
  rw [sum_congr rfl (fun i _ => h i),sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end
end Designs.Resolvable.Omissions
